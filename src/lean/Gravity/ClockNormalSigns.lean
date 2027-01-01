module
public import Gravity.ClockNormalCubic

/-! Projection by the four even sign changes of an orthonormal frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
namespace Normal
open Jet (Triple Quad)
variable {u : X} {p : Site}

def flip (l i : I) : ℝ := if i = l then 1 else -1

theorem signs (i : I) : (1:ℝ) + flip 0 i + flip 1 i + flip 2 i = 0 := by
  fin_cases i <;> norm_num [flip]

theorem signs2 (i j : I) :
    (1:ℝ) + flip 0 i * flip 0 j + flip 1 i * flip 1 j + flip 2 i * flip 2 j =
      if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [flip]

set_option maxHeartbeats 1600000 in
theorem signs4 (k a i j : I) :
    (1:ℝ) + flip 0 k * flip 0 a * flip 0 i * flip 0 j +
      flip 1 k * flip 1 a * flip 1 i * flip 1 j + flip 2 k * flip 2 a * flip 2 i * flip 2 j =
      if (k = a ∧ i = j) ∨ (k = i ∧ a = j) ∨ (k = j ∧ a = i) then 4 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [flip]

theorem projectPair (σ : I → I) (M : Matrix3) (i j : I) :
    (1 + flip 0 i * flip 0 j + flip 1 i * flip 1 j + flip 2 i * flip 2 j) * M (σ i) (σ j) =
      4 * diagonal M σ i j := by
  rw [signs2]
  by_cases h : i = j <;> simp [diagonal,h]

theorem projectQuad (σ : I → I) {D : Quad} (s : ∀ k a i j, D k a i j = D k a j i)
    (k a i j : I) :
    (1 + flip 0 k * flip 0 a * flip 0 i * flip 0 j +
      flip 1 k * flip 1 a * flip 1 i * flip 1 j + flip 2 k * flip 2 a * flip 2 i * flip 2 j) *
      reduced D (σ k) (σ a) (σ i) (σ j) =
        4 * lift (fun a i => diff D (σ a) (σ i)) k a i j := by
  rw [signs4,lift]
  by_cases h : k = a ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h
    simp [firstPair]
  simp only [h,false_or,ite_false,mul_zero]
  split
  · next e =>
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [middlePair,mul_zero]
      rw [lastPair s,mul_zero]
  exact zero_mul _

theorem projection (σ : I → I) {T : Terms}
    (s : ∀ k a i j, T.2.2.2 k a i j = T.2.2.2 k a j i) :
    let W := adjust T (correction T.2.2.2)
    axes W σ 1 + axes W σ (flip 0) + axes W σ (flip 1) + axes W σ (flip 2) =
      (4:ℝ) • keep T σ := by
  dsimp only
  ext
  · simpa [axes,adjust,keep,add_mul] using congrArg (· * T.1 (σ _)) (signs _)
  · simpa [axes,adjust,keep,add_mul] using projectPair σ T.2.1 _ _
  · simpa [axes,adjust,keep,add_mul] using projectPair σ T.2.2.1 _ _
  · simpa [axes,adjust,keep,add_mul,reduced] using projectQuad σ s _ _ _ _

end Normal
end Potential
end Gravity.ClockRecursion
