module
public import Gravity.TorusPolarization

/-! Scalar energy differences determine all ten coefficients on the
torus. Polarization of products localizes the spatial block without
cutting a periodic field into coordinate patches. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusIdentification
open TorusPolarization TorusProfiles TorusParseval TorusCharacters MeasureTheory
open TorusWave (Axis)
open scoped Matrix Real

variable {c d : Data} {p f g : Profile}

theorem unique {u v : Torus → ℝ} (a : Continuous u) (b : Continuous v)
    (h : ∀ w, Test w → ∫ z, w z * u z ∂volume48 = ∫ z, w z * v z ∂volume48) :
    ∀ z, u z = v z := by
  have e := separate (a.sub b) (by
    intro w hw
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (integrable (u := fun z => w z * u z) (w.continuous.mul a))
      (integrable (u := fun z => w z * v z) (w.continuous.mul b)),
      h w hw,sub_self])
  exact fun z => sub_eq_zero.mp (e z)

theorem time (r : Regular c) (s : Regular d) (eq : Same c d) :
    ∀ z, (c z).A = (d z).A := by
  refine unique r.time s.time ?_
  intro w hw
  simpa [form,polar,gradZero,cross,mul_comm] using
    bilinear r s eq hw testZero testOne testZero

theorem mixed (r : Regular c) (s : Regular d) (eq : Same c d) (hf : Test f) :
    ∀ z, (c z).shift ⬝ᵥ grad f z = (d z).shift ⬝ᵥ grad f z := by
  have a {u : Data} (k : Regular u) :
      Continuous fun z => (u z).shift ⬝ᵥ grad f z := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => (k.mixed i).mul (gradient f i)
  apply unique (a r) (a s)
  intro w hw
  simpa [form,polar,gradZero,cross] using bilinear r s eq hw testZero testZero hf

theorem shifts (r : Regular c) (s : Regular d) (eq : Same c d) (z : Torus) :
    (c z).shift = (d z).shift := by
  funext i
  have e := mixed r s eq (test i z) z
  simp only [dotProduct,coordinate,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true] at e
  exact mul_right_cancel₀ (by positivity : 2*π/48 ≠ 0) e

def spatial (c : Data) (f g : Profile) (z : Torus) :=
  cross (c z).D (grad f z) (grad g z)

theorem continuousSpatial (r : Regular c) (f g : Profile) :
    Continuous (spatial c f g) := by
  unfold spatial
  simpa [polar] using TorusPolarization.continuous r 0 f 0 g

theorem spatialForm (c : Data) (f g : Profile) :
    form c 0 f 0 g = ∫ z, spatial c f g z ∂volume48 := by
  simp [form,polar,spatial]

theorem product (r : Regular c) (hp : Test p) (hf : Test f) (hg : Test g) (z : Torus) :
    spatial c (p*f) g z + spatial c (p*g) f z - spatial c (f*g) p z =
      2 * (p z * spatial c f g z) := by
  simp only [spatial,gradTimes hp hf,gradTimes hp hg,gradTimes hf hg,left]
  rw [swap (r.sym z) (grad g z) (grad f z),swap (r.sym z) (grad f z) (grad p z),
    swap (r.sym z) (grad g z) (grad p z)]
  ring

theorem localize (r : Regular c) (hp : Test p) (hf : Test f) (hg : Test g) :
    form c 0 (p*f) 0 g + form c 0 (p*g) 0 f - form c 0 (f*g) 0 p =
      2 * ∫ z, p z * spatial c f g z ∂volume48 := by
  have a := integrable (continuousSpatial r (p*f) g)
  have b := integrable (continuousSpatial r (p*g) f)
  have e := integrable (continuousSpatial r (f*g) p)
  have u : Integrable (fun z => spatial c (p*f) g z + spatial c (p*g) f z) volume48 := a.add b
  rw [spatialForm,spatialForm,spatialForm,← integral_add a b,← integral_sub u e,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (product r hp hf hg))


theorem entries (r : Regular c) (s : Regular d) (eq : Same c d) (hf : Test f) (hg : Test g) :
    ∀ z, spatial c f g z = spatial d f g z := by
  apply unique (continuousSpatial r f g) (continuousSpatial s f g)
  intro w hw
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [← localize r hw hf hg,← localize s hw hf hg,
    bilinear r s eq testZero (times hw hf) testZero hg,
    bilinear r s eq testZero (times hw hg) testZero hf,
    bilinear r s eq testZero (times hf hg) testZero hw]

theorem matrix (r : Regular c) (s : Regular d) (eq : Same c d) (z : Torus) :
    (c z).D = (d z).D := by
  ext i j
  have a := entries r s eq (test i z) (test j z) z
  simp [spatial,cross,coordinate,mul_ite,ite_mul] at a
  exact a

theorem coefficients (r : Regular c) (s : Regular d) (eq : Same c d) : c = d := by
  funext z
  have a := time r s eq z
  have b := shifts r s eq z
  have e := matrix r s eq z
  generalize c z = C at *
  generalize d z = D at *
  cases C
  cases D
  simp_all
end Gravity.TorusIdentification
