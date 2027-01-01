module
public import Gravity.ClockRaiseOrder
public import Gravity.ClockTangentComparison

/-! The two cutoff factors of the reference Hessian surround a single
bounded operator E^(r+1) → E^r. This identity holds at each cutoff. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockOrder
open TorusModes TorusGraph TorusWave TorusOrbit TorusWaveOrbit TorusGenerator
open SpatialEnergy TorusGradient TorusRows
open Set Filter Topology
open scoped ContDiff
variable {I : Set ℝ} {t : ℝ} {A : ℝ → Op H} {B : ℝ → Op G}
open TorusEmbedding (embed)
open TorusScheme (filtered)
open TorusPrincipal (Blocks direction)
open TorusConstitutive (Lower data Regular)
open TorusFlux (first lowerOrder)
open TorusTail (smoother)
open scoped RealInnerProductSpace
variable {F : ℝ → Blocks} {L : ℝ → Lower} {m : ℕ}

def graph (b : Blocks) (l : Lower) : Op G :=
  (∑ i, (first (data b l 0) i).comp (direction i)) +
    (lowerOrder (data b l 0)).comp (lowerAll 1)

theorem regular (h : Regular I F L) : Smooth I (fun t => graph (F t) (L t)) ∞ := by
  have d (i : Axis) : Smooth I (fun _ => direction i) ∞ :=
    rows (fun _ a => (gradient i).comp (slot a)) fun a =>
      (TorusJet.direction i).comp (proj a)
  have l : Smooth I (fun _ => lowerAll 1) ∞ :=
    rows (fun _ a => (lower 1).comp (slot a)) fun a => (TorusJet.weight 1).comp (proj a)
  have p (i : Axis) : Smooth I (fun t => first (data (F t) (L t) 0) i) ∞ := by
    simp only [TorusConstitutive.firstPair]
    exact TorusConstitutive.smoothPair i (smoothWeighted h.speed 0) (smoothWeighted (h.flux i) 0)
  exact (smoothSum (fun i t => (first (data (F t) (L t) 0) i).comp (direction i))
    (fun i => (p i).comp (d i))).add ((TorusConstitutive.smoothLower 0 h).comp l)

theorem lowerAt (r m : ℕ) (x : Modes m) :
    lowerAll r (lift (embed (r+1) m x)) = lift (embed 1 m x) := by
  rw [ClockTangent.lowerGraph,add_comm r 1,TorusOrders.lowerEmbed]

theorem flux (b : Blocks) (l : Lower) (m : ℕ) (x : Modes m) :
    graph b l (lift (filtered 1 m x)) = ClockTangent.fluxGraph (data b l 0)
      (filtered 0 m x) (ClockTangent.slotsAt 0 m x) := by
  have d (i : Axis) : direction i (lift (filtered 1 m x)) = ClockTangent.slotsAt 0 m x i := by
    unfold ClockTangent.slotsAt
    rw [← ClockTangent.lowerMode 1,TorusScheme.filtered,ContinuousLinearMap.comp_apply,TorusGraph.commute]
    apply PiLp.ext
    intro a
    change gradient i (cut m (lift (embed 1 m x) a)) =
      TorusGradient.derivative i m (lower 1 (lift (embed 1 m x) a))
    rw [TorusGradient.filtered,commutes]
  rw [graph,FunLike.coe_add,Pi.add_apply,FunLike.coe_sum,Finset.sum_apply,
    ContinuousLinearMap.comp_apply,ClockTangent.lowerTest]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg (first (data b l 0) i) (d i))

theorem inverse (x : Phase) : lift.adjoint (lift x) = x := by
  let j : Phase →ₗᵢ[ℝ] G := ⟨lift.toLinearMap,iso⟩
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact j.inner_map_map y x

def operator (r : ℕ) (b : Blocks) (l : Lower) := TorusGraph.pull (lifted r (graph b l))

theorem time (h : Regular I F L) (ht : t ∈ I) (r : ℕ) :
    ContDiffAt ℝ ∞ (fun u => operator r (F u) (L u)) t := by
  have d := (smoothLifted (regular h) r).time ht
  exact contDiffAt_const.clm_comp (d.clm_comp contDiffAt_const)

theorem order (h : Regular I F L) (ht : t ∈ I) (r : ℕ) (x y : Modes m)
    (e : lift (embed 0 m y) = TorusGraph.smooth m (ClockTangent.fluxGraph (data (F t) (L t) 0)
      (filtered 0 m x) (ClockTangent.slotsAt 0 m x))) :
    embed r m y = TorusModes.filter m (operator r (F t) (L t) (filtered (r+1) m x)) := by
  have a : lift (embed r m y) = TorusGraph.smooth m
      (lifted r (graph (F t) (L t)) (lift (filtered (r+1) m x))) := by
    apply ClockTangent.lowerInjective r
    rw [ClockTangent.lowerMode,ClockTangent.lowerSmooth,drop (regular h) ht,
      TorusScheme.filtered,ContinuousLinearMap.comp_apply,TorusGraph.commute,ClockTangent.lowerSmooth,
      lowerAt,← TorusGraph.commute]
    exact e.trans (congrArg _ (flux _ _ _ _).symm)
  have commute (z : G) : lift.adjoint (TorusGraph.smooth m z) = TorusModes.filter m (lift.adjoint z) := by
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,← TorusGraph.selfAdjoint,
      ← TorusGraph.commute,← ContinuousLinearMap.adjoint_inner_right,filterSym]
  rw [← inverse (embed r m y),a,commute]
  rfl
end Gravity.ClockOrder
