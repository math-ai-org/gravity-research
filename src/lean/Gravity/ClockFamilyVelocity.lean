module
public import Gravity.ClockSymbolFamily
public import Gravity.ClockSymbolFlow

/-! The derivative in the rate observable is taken in the symbol
coordinates, with the test fixed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open SpinFourier SpinRows SpinWave ClockSymbol ClockFlow
open scoped ComplexConjugate
variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  (c : ι → ι → ι → ℝ) (H : Test ι) (C G : Symbols ι P)

theorem symbolsContinuous : Continuous G.op := by
  obtain ⟨S,k,h⟩ := G.support
  exact ClockFlow.regular k h G.smooth

theorem spatialDerivative :
    ContDiff ℝ ∞ (fun x : P × Space ι => fderiv ℝ (G.op x.1) x.2) := by
  let g := fun x : P × Space ι => ⇑(G.op x.1)
  have h : ContDiff ℝ ∞ (Function.uncurry g) :=
    G.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv (n := ∞) contDiff_snd (by simp)

theorem jointVelocity :
    ContDiff ℝ ∞ (fun x : P × Space ι => velocity c (G.op x.1) x.2) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  have l : ContDiff ℝ ∞ (fun x : Space ι => SpinFourier.direction c (fun j => x j) i) := by
    refine (contDiff_piLp 2).mpr fun k => ?_
    change ContDiff ℝ ∞ (fun x : Space ι => ∑ j, c k i j * x j)
    have p (j : ι) : ContDiff ℝ ∞ (fun x : Space ι => x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    fun_prop
  exact Complex.reCLM.contDiff.comp ((spatialDerivative G).clm_apply (l.comp contDiff_snd))

variable [DecidableEq ι]

def combined (p : P) := jointSymbol c H (C.op p) (G.op p)

theorem smoothCombined :
    ContDiff ℝ ∞ (fun x : P × Space ι => combined c H C G x.1 x.2) := by
  simp only [combined,jointSymbol,add_apply,principalApply _ _ (G.real _)]
  have d : ContDiff ℝ ∞ (fderiv ℝ H) := (H.smooth ⊤).fderiv_right (by simp)
  exact C.smooth.add ((d.comp contDiff_snd).clm_apply (jointVelocity c G))

theorem supported (h : HasCompactSupport H) :
    ∃ S : Set (Space ι), IsCompact S ∧ ∀ p, tsupport (combined c H C G p) ⊆ S := by
  obtain ⟨S,k,hc⟩ := C.support
  refine ⟨S ∪ tsupport H,k.union h,fun p => ?_⟩
  apply closure_minimal _ (k.union h).isClosed
  intro x hx
  by_contra l
  replace l := not_or.mp (show ¬ (x ∈ S ∨ x ∈ tsupport H) from l)
  apply hx
  rw [combined,jointSymbol,add_apply,principalApply _ _ (G.real _),
    fderiv_of_notMem_tsupport _ l.2,image_eq_zero_of_notMem_tsupport (mt (@hc p x) l.1)]
  simp

end Gravity.ClockBall
