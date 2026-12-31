module
public import Gravity.ScalarProbe
public import Gravity.SpinSymbol
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Local recovery from scalar probes in a spatial coordinate patch. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarLocalization
open ScalarProbe MeasureTheory Set
open scoped ContDiff

abbrev Patch := SpinFourier.Space (Fin 3)
abbrev Vec := Fin 3 → ℝ

/-- The scalar momentum is r (φ̇ - β·∇φ) / N. The Legendre transform
holds without imposing the Einstein constraints on displaced data. -/
theorem legendre (N r b shift spatial : ℝ) (hn : 0 < N) (hr : 0 < r) :
    let v := N/r*b + shift
    let L := (r/N*(v-shift)^2 - N*r*spatial)/2
    b*v - L = (N/r*b^2 + 2*b*shift + N*r*spatial)/2 := by
  dsimp
  field_simp
  ring

def quadratic (D : Mat) (k : Vec) := ∑ i, ∑ j, D i j * k i * k j

/-- Both gradients include the derivative of the amplitude ζ.
No limit in the carrier frequency is required. -/
theorem carrier (D : Mat) (d k : Vec) (ζ θ l : ℝ) :
    quadratic D (fun i => Real.cos θ * d i - Real.sin θ * ζ * l * k i) +
    quadratic D (fun i => Real.sin θ * d i + Real.cos θ * ζ * l * k i) -
    quadratic D d = l^2 * (ζ^2 * quadratic D k) := by
  unfold quadratic
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination D i j * (d i*d j + ζ^2*l^2*k i*k j) * Real.sin_sq_add_cos_sq θ

variable {μ : Measure Patch} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem localize {F : Patch → ℝ} (reg : Continuous F)
    (tests : ∀ ζ : Patch → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      ∫ x, (ζ x)^2 * F x ∂μ = 0) : ∀ x, F x = 0 := by
  have weak (φ : Patch → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      ∫ x, φ x • F x ∂μ = 0 := by
    obtain ⟨b, hb, bc, one, _⟩ := SpinSymbol.cutoff (K := tsupport φ) hc isOpen_univ (subset_univ _)
    have int (ζ : Patch → ℝ) (h : ContDiff ℝ ∞ ζ) (k : HasCompactSupport ζ) :
        Integrable (fun x => (ζ x)^2 * F x) μ := by
      simp only [sq]
      exact ((h.continuous.mul h.continuous).mul reg).integrable_of_hasCompactSupport
        (k.mul_right.mul_right)
    have e (x : Patch) : ((b+φ) x)^2 * F x - ((b-φ) x)^2 * F x = 4 * (φ x • F x) := by
      by_cases hx : φ x = 0
      · simp [hx]
      have h : b x = 1 := (one x (subset_tsupport φ hx)).self_of_nhds
      simp only [Pi.add_apply, Pi.sub_apply, h, smul_eq_mul]
      ring
    have r : (∫ x, 4 * (φ x • F x) ∂μ) = 0 := by
      rw [← show (fun x => ((b+φ) x)^2 * F x - ((b-φ) x)^2 * F x) =
        (fun x => 4 * (φ x • F x)) from funext e,
        integral_sub (int (b+φ) (hb.add hφ) (bc.add hc)) (int (b-φ) (hb.sub hφ) (bc.sub hc)),
        tests (b+φ) (hb.add hφ) (bc.add hc), tests (b-φ) (hb.sub hφ) (bc.sub hc), sub_zero]
    rw [integral_const_mul] at r
    linarith
  have ae : F =ᵐ[μ] (fun _ => 0) :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero reg.locallyIntegrable weak
  exact congrFun (Measure.eq_of_ae_eq ae reg continuous_const)

def axis (i : Fin 3) : Vec := fun j => if j = i then 1 else 0

/-- Only the coordinate frequencies and their pairwise sums are used. -/
theorem spatial {D : Patch → Mat} (sym : ∀ x i j, D x i j = D x j i)
    (reg : ∀ i j, Continuous (fun x => D x i j))
    (tests : ∀ k : Vec, ((∃ i, k = axis i) ∨ (∃ i j, k = axis i + axis j)) →
      ∀ ζ : Patch → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      ∫ x, (ζ x)^2 * quadratic (D x) k ∂μ = 0) :
    ∀ x i j, D x i j = 0 := by
  have h (k : Vec) (hk : (∃ i, k = axis i) ∨ (∃ i j, k = axis i + axis j)) :=
    localize (F := fun x => quadratic (D x) k)
      (by unfold quadratic; fun_prop) (tests k hk)
  intro x i j
  have e := polarize (D x) i j (sym x i j)
  change (quadratic (D x) (axis i + axis j) - quadratic (D x) (axis i) -
    quadratic (D x) (axis j))/2 = D x i j at e
  rw [h _ (.inr ⟨i,j,rfl⟩) x, h _ (.inl ⟨i,rfl⟩) x, h _ (.inl ⟨j,rfl⟩) x] at e
  linarith


/-- Localizing the mixed momentum/gradient experiment determines the
shift. Each test function agrees with one coordinate on the support
of the momentum pulse. -/
theorem shift {β : Patch → Vec} (reg : ∀ i, Continuous (fun x => β x i))
    (mixed : ∀ p f : Patch → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, p x * ∑ j, β x j * fderiv ℝ f x (EuclideanSpace.single j 1) ∂μ = 0) :
    ∀ x i, β x i = 0 := by
  intro x i
  have weak (p : Patch → ℝ) (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
      ∫ y, p y • β y i ∂μ = 0 := by
    obtain ⟨b, hb, bc, one, _⟩ := SpinSymbol.cutoff (K := tsupport p) hc isOpen_univ (subset_univ _)
    let l := EuclideanSpace.proj (𝕜 := ℝ) i
    let f := b * (l : Patch → ℝ)
    refine Eq.trans ?_ (mixed p f hp hc (hb.mul l.contDiff) bc.mul_right)
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : p y = 0
    · simp [hy]
    have df : HasFDerivAt f l y := by
      apply l.hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [one y (subset_tsupport p hy)] with z hz
      simp [f,hz]
    rw [df.fderiv]
    simp [l, EuclideanSpace.single, PiLp.single_apply, mul_ite]
  have ae : (fun y => β y i) =ᵐ[μ] (fun _ => 0) :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero (reg i).locallyIntegrable weak
  exact congrFun (Measure.eq_of_ae_eq ae (reg i) continuous_const) x

end Gravity.ScalarLocalization
