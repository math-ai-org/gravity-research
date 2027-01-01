module
public import Gravity.ClockNormalConnection

/-! A cubic coordinate change adds an arbitrary tensor symmetric
in the three lower indices. Choose that tensor to remove the two
mixed pairings left by the sign average. -/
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

def cubic (S : Quad) :=
  (∀ k a i j, S k a i j = S i a k j) ∧ (∀ k a i j, S k a i j = S k a j i)

def correction (D : Quad) (k a i j : I) :=
  if k = i ∨ k = j then D k a k a else if i = j then D i a i a else 0

def diff (D : Quad) (a i : I) := D a a i i - D i a i a

def reduced (D : Quad) := D - correction D

theorem symmetricCorrection (D : Quad) : cubic (correction D) := by
  constructor <;> intro k a i j <;> unfold correction <;> split_ifs <;>
    first | rfl | grind

theorem firstPair (D : Quad) (a i : I) : reduced D a a i i = diff D a i := by
  by_cases h : a = i <;> simp [reduced,correction,diff,h]

theorem middlePair (D : Quad) (k a : I) : reduced D k a k a = 0 := by
  simp [reduced,correction]

theorem lastPair {D : Quad} (s : ∀ k a i j, D k a i j = D k a j i)
    (k a : I) : reduced D k a a k = 0 := by
  simp [reduced,correction,s k a a k]

abbrev Terms := (I → ℝ) × Matrix3 × Matrix3 × Quad

def frame (r : Basis p.1) : Terms :=
  (r.vector p.2.1.2,r.two (Hess p),outer (r.vector p.2.1.2),r.four (connection p))

def adjust (T : Terms) (S : Quad) : Terms := (T.1,T.2.1,T.2.2.1,T.2.2.2 - S)

def axes (T : Terms) (σ : I → I) (ε : I → ℝ) : Terms :=
  (fun i => ε i * T.1 (σ i),
   fun i j => ε i * ε j * T.2.1 (σ i) (σ j),
   fun i j => ε i * ε j * T.2.2.1 (σ i) (σ j),
   fun k a i j => ε k * ε a * ε i * ε j * T.2.2.2 (σ k) (σ a) (σ i) (σ j))

def diagonal (S : Matrix3) (σ : I → I) (i j : I) :=
  if i = j then S (σ i) (σ i) else 0

def lift (M : Matrix3) (k a i j : I) := if k = a ∧ i = j then M a i else 0

def keep (T : Terms) (σ : I → I) : Terms :=
  (0,diagonal T.2.1 σ,diagonal T.2.2.1 σ,lift (fun a i => diff T.2.2.2 (σ a) (σ i)))

end Normal
end Potential
end Gravity.ClockRecursion
