module
public import Gravity.GraphRank
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Interference uses only entries of the output density. The
phase of the reference label and all padded rows vanishes. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphInterference
open GraphLog GraphState GraphRank GraphCoordinates
open scoped Matrix.Norms.Operator
open scoped ComplexConjugate Matrix ContDiff

abbrev Slot (ι : Type) := ι × Label ι
abbrev Output (ι : Type) := Slot ι → Slot ι → ℂ

variable {ι : Type} [Fintype ι] [LinearOrder ι]

def density (C : Mat ι) (θ : Label ι → ℝ) : Output ι :=
  fun i j => state C θ i.1 i.2 * conj (state C θ j.1 j.2)

def trace (ρ : Output ι) : Mat ι :=
  Matrix.of fun i j => (∑ l, ρ (i,l) (j,l)).re

def angles (r : ι) (ρ : Output ι) (l : Label ι) :=
  if independent r l then -Complex.arg (ρ (l.1,l) (r,r,r)) else 0

variable {C : Mat ι}

theorem partialTrace (c : Valid C) (θ : Label ι → ℝ) : trace (density C θ) = C := by
  ext i j
  simp only [trace,density,Matrix.of_apply,reduction c,Complex.ofReal_re]

theorem argument {t : ℝ} (h : |t| < Real.pi) : Complex.arg (wave t) = -t := by
  have a : -t ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_lt] at h; constructor <;> linarith
  rw [wave,← Complex.ofReal_neg,Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I a

theorem interference (r : ι) (c : Valid C) {θ : Label ι → ℝ}
    (h : ∀ l, |θ l| < Real.pi) (z : ∀ l, ¬independent r l → θ l = 0) :
    angles r (density C θ) = θ := by
  have zero : θ (r,r) = 0 := z _ (by simp [independent])
  funext l
  by_cases a : independent r l
  · have e : density C θ (l.1,l) (r,r,r) =
        (Real.sqrt (mass C l) : ℂ) * ((Real.sqrt (mass C (r,r)) : ℂ) * wave (θ l)) := by
      have u : wave 0 = 1 := by simp [wave]
      simp [density,state,zero,u]
      ring
    rw [angles,ite_eq_left a,e,Complex.arg_ofReal_mul (Real.sqrt_pos.mpr (pos c a.1)),
      Complex.arg_ofReal_mul (Real.sqrt_pos.mpr (pos c le_rfl)),argument (h l),neg_neg]
  · simp [angles,a,z l a]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def chart (r : ι) (S : (κ → ℝ) → Mat ι) : Chart κ (Label ι) := fun q => coords r (S q)

theorem inactive (r : ι) (S : (κ → ℝ) → Mat ι) (q π : κ → ℝ) (b : ℝ)
    (h : DifferentiableAt ℝ (chart r S) q) (l : Label ι) (a : ¬independent r l) :
    phase b (chart r S) q π l = 0 := by
  have e : (ContinuousLinearMap.proj l : (Label ι → ℝ) →L[ℝ] ℝ) ∘ chart r S =
      fun _ => (0:ℝ) := by
    funext x; change coords r (S x) l = _; simp [coords,a]
  have g := ((ContinuousLinearMap.proj l : (Label ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp q
    h.hasFDerivAt).fderiv
  rw [e,(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) q).fderiv] at g
  let v := (gram (chart r S) q)⁻¹ *ᵥ π
  have d : fderiv ℝ (chart r S) q v l = 0 := (DFunLike.congr_fun g v).symm
  rw [phase,applyJac,Pi.smul_apply,d,smul_zero]

def inspect (r : ι) (S : (κ → ℝ) → Mat ι) (b : ℝ) (decode : Mat ι → (κ → ℝ))
    (ρ : Output ι) :=
  let q := decode (trace ρ)
  (q, momentum b (chart r S) q (angles r ρ))

theorem data (r : ι) {S : (κ → ℝ) → Mat ι} {b : ℝ} {q : κ → ℝ}
    {decode : Mat ι → (κ → ℝ)} (c : Valid (S q)) (d : decode (S q) = q)
    (p : 0 < b) (hf : DifferentiableAt ℝ (chart r S) q)
    (u : IsUnit (gram (chart r S) q)) (π : κ → ℝ)
    (a : ∀ l, |phase b (chart r S) q π l| < Real.pi) :
    inspect r S b decode (density (S q) (phase b (chart r S) q π)) = (q,π) := by
  simp only [inspect,partialTrace c,d,interference r c a (inactive _ _ _ _ _ hf),recover p u]

end Gravity.GraphInterference
