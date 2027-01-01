module
public import Gravity.ClockBlocks

/-! Proposition J.2 on the original nJ sites. Reindexing intertwines
the entire operator Fourier integral and its projected pulse. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

open MeasureTheory
open scoped FourierTransform

variable [Fintype ι] {n J : ℕ}

theorem flatQuantize (o : ι → Op (Row σ)) (f : Test ι) (v : Many (Fin n → σ) J) :
    quantize (average o (n*J)) f (flatten σ n J v) =
      flatten σ n J (quantize (average (average o n) J) f v) := by
  let U := flatten σ n J
  let C := U.toContinuousLinearEquiv.conjContinuousAlgEquiv
  have h (i : ι) : C (average (average o n) J i) = average o (n*J) i := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := U.surjective w
    change U (average (average o n) J i (U.symm (U v))) = _
    rw [U.symm_apply_apply]
    exact (flatBlock (o i) v).symm
  have W (r : ι → ℝ) : C (wave (average (average o n) J) r) = wave (average o (n*J)) r := by
    unfold wave
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Complex.coe_smul,map_smul,map_smul,h,Complex.coe_smul]
  have a : C (quantize (average (average o n) J) f) = quantize (average o (n*J)) f := by
    unfold quantize
    refine (C.toContinuousLinearEquiv.integral_comp_comm _).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with w
    change C (kernel _ f w) = _
    have m (X : Op (Many (Fin n → σ) J)) :
        C (NormedSpace.exp X) = NormedSpace.exp (C X) :=
      NormedSpace.map_exp_of_mem_ball C C.continuous X
        ((NormedSpace.expSeries_radius_eq_top ℂ (Op (Many (Fin n → σ) J))).symm ▸ edist_lt_top X 0)
    rw [kernel,map_smul,m,W]
    rfl
  rw [← a]
  change U (quantize (average (average o n) J) f (U.symm (U v))) = _
  rw [U.symm_apply_apply]

theorem flatError (o : ι → Op (Row σ)) (x : ι → ℝ) (v : Many (Fin n → σ) J) :
    ‖err (average o (n*J)) x (flatten σ n J v)‖ =
    ‖err (average (average o n) J) x v‖ := by
  have e (i : ι) : err (average o (n*J)) x (flatten σ n J v) i =
      flatten σ n J (err (average (average o n) J) x v i) := by
    rw [err,err,map_sub,← Complex.coe_smul,← Complex.coe_smul,map_smul,Complex.coe_smul]
    exact congrArg (· - x i • flatten σ n J v) (flatBlock (o i) v)
  simp [Pi.norm_def,e]

def independentState (q : Fin J → Many σ n) := flatten σ n J (tensor q)

theorem flatPulse (o : ι → Op (Row σ)) (f : Test ι) (q : Fin J → Many σ n) :
    strength ((J:ℝ) • quantize (average o (n*J)) f) (independentState q) J =
      pulse (average o n) f q := by
  have h : ((J:ℝ) • quantize (average o (n*J)) f : Op (Many σ (n*J))) (independentState q) =
      flatten σ n J (((J:ℝ) • quantize (average (average o n) J) f : Op (Many (Fin n → σ) J))
        (tensor q)) := by
    change (J:ℝ) • quantize _ _ (flatten σ n J (tensor q)) =
      flatten σ n J ((J:ℝ) • quantize _ _ (tensor q))
    rw [flatQuantize,← Complex.coe_smul,← Complex.coe_smul,map_smul]
  rw [strength,h,independentState,horizontalApply,LinearIsometryEquiv.inner_map_map,
    ← map_smul,← map_sub,LinearIsometryEquiv.norm_map]
  rfl

variable [Nonempty σ] [DecidableEq ι]

theorem information {v : Row σ} (hv : ‖v‖ = 1) (pos : 0 < n)
    {q : ∀ J, Fin J → Many σ n} (unit : ∀ J j, ‖q J j‖ = 1) {o : ι → Op (Row σ)}
    (self : ∀ i, IsSelfAdjoint (o i)) (span : ray v ∈ Submodule.span ℝ (Set.range o))
    (conc : Tendsto (fun J => ‖err (average o (n*J)) (SpinCopy.coordinates o v)
      (independentState (q J))‖) atTop (𝓝 0))
    {f : Test ι} (hf : ∀ z, conj (f z) = f z) :
    Tendsto (fun J : ℕ => 4 * strength ((J:ℝ) • quantize (average o (n*J)) f)
      (independentState (q J)) J ^ 2) atTop
        (𝓝 (4*n*variance (SpinCopy.rowH o n f v) v)) ∧
    (0 < 4*n*variance (SpinCopy.rowH o n f v) v ↔
      ¬∃ r : ℝ, SpinCopy.rowH o n f v v = r • v) := by
  simp only [independentState,flatError] at conc
  simp only [flatPulse]
  exact ⟨copies hv pos unit self span conc hf,moving hv pos _⟩

end Gravity.ClockReadout
