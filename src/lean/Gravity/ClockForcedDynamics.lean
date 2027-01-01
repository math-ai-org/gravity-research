module
public import Gravity.ClockTangentEstimate
public import Gravity.TorusLinear

/-! Compare arbitrary finite perturbations with a common principal part.
The forcing is measured in the phase norm after embedding. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusGraph TorusStability SpatialEnergy TorusEmbedding Set Filter Topology
open scoped RealInnerProductSpace
variable {m : ℕ} {b c δ : ℝ} {T : Slab}
open TorusLinear
variable {s : ℕ} {D : ℝ → Modes m →L[ℝ] Modes m}

def Stable (s : ℕ) (D : ℝ → Modes m →L[ℝ] Modes m) (T : Slab) (b c : ℝ) :=
  ∃ (S R : ℝ → Op G) (A : ℝ → Fin 3 → Op G),
    (∀ t, t ∈ T.closed → Control (S t) (R t) (A t) b c) ∧
    (∀ t, t ∈ T.closed → HasDerivAt S (R t) t) ∧
    ∀ t, t ∈ T.closed → ∀ x, ‖lift (embed s m (D t x)) - TorusLinear.leading (A t) m
      (embed s m x)‖ ≤ b * ‖embed s m x‖

theorem split {A : Fin 3 → Op G} {L : Op G} {x y v : Phase}
    (sym : lift v = (∑ i, A i (derivative i m (lift x))) + L (lift (TorusModes.filter m x)))
    (op : ‖L‖ + 1 ≤ b) (err : ‖y - TorusModes.filter m v‖ ≤ ‖x‖) :
    ‖lift y - TorusLinear.leading A m x‖ ≤ b * ‖x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lift (TorusModes.filter m v)) _).trans ?_
  rw [← map_sub,iso,TorusGraph.commute,sym,map_add,map_sum,TorusLinear.leading,add_sub_cancel_left]
  have filt : ‖lift (TorusModes.filter m x)‖ ≤ ‖x‖ := by
    rw [TorusGraph.commute]; exact liftBound _ _
  have lower := (contractive m (L (lift (TorusModes.filter m x)))).trans
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left filt (norm_nonneg _)))
  refine (add_le_add err lower).trans ?_
  rw [add_comm,← add_one_mul]
  exact mul_le_mul_of_nonneg_right op (norm_nonneg _)

theorem forced (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (st : Stable s D T b c) {x w : ℝ → Modes m}
    (path : ∀ t, t ∈ T.closed → HasDerivAt x (w t) t)
    (defect : ∀ t, t ∈ T.closed → ‖embed s m (w t - D t (x t))‖ ≤ δ)
    {a t : ℝ} (ha : a ∈ T.closed) (ht : t ∈ T.closed) :
    ‖embed s m (x t)‖ ≤ (Real.sqrt b * ‖embed s m (x a)‖ + δ) * factor b c T := by
  obtain ⟨S,R,A,ctrl,ds,lead⟩ := st
  apply estimate (u := fun r => embed s m (x r)) (w := fun r => embed s m (w r))
    hm hb hc hd ctrl ds (fun r hr => (embed s m).hasFDerivAt.comp_hasDerivAt r (path r hr)) _ ha ht
  intro r hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lift (embed s m (D r (x r)))) _).trans ?_
  rw [← map_sub,iso,← map_sub,add_comm]
  exact add_le_add (lead r hr _) (defect r hr)
end Gravity.ClockTangent
