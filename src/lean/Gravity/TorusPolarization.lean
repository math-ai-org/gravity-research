module
public import Gravity.TorusCharacters

/-! Polarization and the product rule for periodic scalar tests. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPolarization
open TorusProfiles TorusScalarEnergy TorusParseval TorusADM TorusGenerator MeasureTheory
open TorusWave (Axis)
open scoped Matrix ContDiff

variable {p q f g : Profile}

theorem testZero : Test 0 := by
  have e : translate 0 = fun _ => (0 : Profile) := rfl
  rw [Test,e]
  exact contDiffAt_const

theorem testOne : Test 1 := by
  have e : translate 1 = fun _ => (1 : Profile) := rfl
  rw [Test,e]
  exact contDiffAt_const

theorem plus (h : Test f) (k : Test g) : Test (f+g) := h.add k

theorem times (h : Test f) (k : Test g) : Test (f*g) := h.mul k

theorem gradZero (z : Torus) : grad 0 z = 0 := by
  funext i
  exact (atPoint testZero z i).unique (hasDerivAt_const _ (0:ℝ))

theorem gradPlus (h : Test f) (k : Test g) (z : Torus) :
    grad (f+g) z = grad f z + grad g z := by
  funext i
  exact (atPoint (plus h k) z i).unique ((atPoint h z i).add (atPoint k z i))

theorem gradTimes (h : Test f) (k : Test g) (z : Torus) :
    grad (f*g) z = g z • grad f z + f z • grad g z := by
  funext i
  have e := (atPoint (times h k) z i).unique ((atPoint h z i).mul (atPoint k z i))
  simp only [zero_smul,show TorusShift.displacement 0 = 0 from rfl,add_zero] at e
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using e

def cross (D : Spatial) (k l : Shift) := ∑ i, ∑ j, D i j * k i * l j

theorem swap {D : Spatial} (h : ∀ i j, D i j = D j i) (k l : Shift) :
    cross D k l = cross D l k := by
  unfold cross
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

theorem left (D : Spatial) (p q : ℝ) (k l m : Shift) :
    cross D (p • k + q • l) m = p * cross D k m + q * cross D l m := by
  simp only [cross,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem expand {D : Spatial} (h : ∀ i j, D i j = D j i) (k l : Shift) :
    cross D (k+l) (k+l) = cross D k k + cross D l l + 2*cross D k l := by
  have a (x : Shift) : cross D (k+l) x = cross D k x + cross D l x := by
    simpa using left D 1 1 k l x
  rw [a,swap h k (k+l),swap h l (k+l),a,a,swap h l k]
  ring

def polar (c : Coeff) (p q : ℝ) (k l : Shift) :=
  c.A*p*q + p*(c.shift ⬝ᵥ l) + q*(c.shift ⬝ᵥ k) + cross c.D k l

theorem identity (c : Coeff) (h : ∀ i j, c.D i j = c.D j i) (b d : ℝ) (k l : Shift) :
    response c (b+d) (k+l) = response c b k + response c d l + 2*polar c b d k l := by
  change c.A*(b+d)^2 + 2*(b+d)*(c.shift ⬝ᵥ (k+l)) + cross c.D (k+l) (k+l) = _
  rw [expand h,dotProduct_add]
  unfold polar response ScalarLocalization.quadratic cross
  ring


abbrev Data := Torus → Coeff

structure Regular (c : Data) : Prop where
  time : Continuous (fun z => (c z).A)
  mixed : ∀ i, Continuous (fun z => (c z).shift i)
  space : ∀ i j, Continuous (fun z => (c z).D i j)
  sym : ∀ z i j, (c z).D i j = (c z).D j i

variable {c d : Data}

def form (c : Data) (p f q g : Profile) :=
  ∫ z, polar (c z) (p z) (q z) (grad f z) (grad g z) ∂volume48

def energy (c : Data) (p f : Profile) := TorusHamiltonian.reading c p (grad f)

theorem gradient (f : Profile) (i : Axis) : Continuous (fun z => grad f z i) :=
  (fderiv ℝ (translate f) 0 (axis i)).continuous

theorem continuous (r : Regular c) (p f q g : Profile) :
    Continuous fun z => polar (c z) (p z) (q z) (grad f z) (grad g z) := by
  have a := r.time
  have b := r.mixed
  have e := r.space
  have g₀ := gradient f
  have g₁ := gradient g
  unfold polar cross dotProduct
  fun_prop

theorem diagonal (c : Coeff) (b : ℝ) (k : Shift) : response c b k = polar c b b k k := by
  unfold response polar cross ScalarLocalization.quadratic
  ring

theorem energyEq (c : Data) (p f : Profile) : energy c p f = form c p f p f := by
  simp only [energy,form,TorusHamiltonian.reading,diagonal]

theorem integrable {u : Torus → ℝ} (h : Continuous u) : Integrable u volume48 :=
  TorusCoefficients.integrable ⟨u,h⟩

theorem polarized (r : Regular c) (p q : Profile) (hf : Test f) (hg : Test g) :
    energy c (p+q) (f+g) = energy c p f + energy c q g + 2 * form c p f q g := by
  have a := integrable (continuous r p f p f)
  have b := integrable (continuous r q g q g)
  have e := integrable (continuous r p f q g)
  rw [energyEq c p f,energyEq c q g,form,form,form,← integral_add a b,← integral_const_mul]
  have u : Integrable (fun z => polar (c z) (p z) (p z) (grad f z) (grad f z) +
      polar (c z) (q z) (q z) (grad g z) (grad g z)) volume48 := a.add b
  rw [← integral_add u (e.const_mul 2),energy,TorusHamiltonian.reading]
  apply integral_congr_ae
  filter_upwards with z
  rw [add_apply,gradPlus hf hg,identity _ (r.sym z),diagonal,diagonal]

def Same (c d : Data) := ∀ p f, Test p → Test f → energy c p f = energy d p f

theorem bilinear (r : Regular c) (s : Regular d) (eq : Same c d)
    (hp : Test p) (hf : Test f) (hq : Test q) (hg : Test g) :
    form c p f q g = form d p f q g := by
  have a := polarized r p q hf hg
  rw [eq _ _ (plus hp hq) (plus hf hg),eq _ _ hp hf,eq _ _ hq hg,polarized s p q hf hg] at a
  exact (mul_left_cancel₀ two_ne_zero (add_left_cancel a)).symm
end Gravity.TorusPolarization
