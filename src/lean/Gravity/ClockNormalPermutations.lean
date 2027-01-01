module
public import Gravity.ClockNormalSigns

/-! The six permutations leave two traces and the scalar curvature.
Each diagonal is sampled twice and each ordered off-diagonal pair once. -/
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

def sum6 {E : Type} [Add E] (F : (I → I) → E) :=
  F ![0,1,2] + F ![1,2,0] + F ![2,0,1] + F ![1,0,2] + F ![2,1,0] + F ![0,2,1]

theorem pairSum (M : Matrix3) (i j : I) :
    sum6 (fun σ => diagonal M σ i j) =
      2 * sumDiag M * (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [sum6,diagonal,sumDiag,Fin.sum_univ_three] <;> ring

theorem quadSum (D : Quad) (a i : I) :
    sum6 (fun σ => diff D (σ a) (σ i)) =
      scalar D * (if a = i then 0 else 1) := by
  fin_cases a <;> fin_cases i <;>
    simp [sum6,diff,scalar,Fin.sum_univ_three] <;> ring

def ident : Matrix3 := fun i j => if i = j then 1 else 0
def cross : Quad := lift (fun i j => if i = j then 0 else 1)

theorem liftSum (D : Quad) (k a i j : I) :
    sum6 (fun σ => lift (fun a i => diff D (σ a) (σ i)) k a i j) =
      scalar D * cross k a i j := by
  by_cases e : k = a ∧ i = j
  · obtain ⟨rfl,rfl⟩ := e
    simpa [sum6,cross,lift] using quadSum D k i
  simp [sum6,cross,lift,e]

def hTerm : Terms := (0,ident,0,0)
def gTerm : Terms := (0,0,ident,0)
def rTerm : Terms := (0,0,0,cross)

theorem projectedSum (T : Terms) :
    sum6 (keep T) =
      (2 * sumDiag T.2.1) • hTerm + (2 * sumDiag T.2.2.1) • gTerm +
        scalar T.2.2.2 • rTerm := by
  ext
  · simp [sum6,keep,hTerm,gTerm,rTerm]
  · simpa [sum6,keep,hTerm,gTerm,rTerm,ident] using pairSum T.2.1 _ _
  · simpa [sum6,keep,hTerm,gTerm,rTerm,ident] using pairSum T.2.2.1 _ _
  · simpa [sum6,keep,hTerm,gTerm,rTerm] using liftSum T.2.2.2 _ _ _ _

theorem invariantSum (L : Terms →L[ℝ] ℝ) {T : Terms} {v : ℝ}
    (h : ∀ σ, Function.Bijective σ → L (keep T σ) = v) :
    L (sum6 (keep T)) = 6 * v := by
  have b (σ : I → I) (e : ∀ i j, σ i = σ j → i = j) :=
    h σ ⟨fun i j => e i j,Finite.surjective_of_injective fun i j => e i j⟩
  simp only [sum6,map_add]
  rw [b ![0,1,2] (by decide),
    b ![1,2,0] (by decide),
    b ![2,0,1] (by decide),
    b ![1,0,2] (by decide),
    b ![2,1,0] (by decide),
    b ![0,2,1] (by decide)]
  ring

end Normal
end Potential
end Gravity.ClockRecursion
