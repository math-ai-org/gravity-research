module
public import Gravity.ClockExtendedAtlas

/-! Linearized dynamics about projected data. Stability is proved
from the local density, without extending a nonlinear solution. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExtension
open TorusModes TorusScheme TorusLegendre TorusEmbedding TorusConsistency
open TorusRealization TorusPhysical TorusLocalAtlas TorusDensityHessian
open ClockApprox (Operators Fast RegularSeed)
open ClockTangent (Stable Controlled linear coarse)
open SpatialEnergy (Op)
open Set Filter Topology LegendreFlow
open scoped ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s n m : ℕ} {C : TorusLegendre.Coefficients} {T : Slab} {B : ℝ}
  {U : ℝ → Phase} {A : TorusDensity.Atlas s C B} {hs : 3 ≤ s}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : ℕ → ℝ → Op Phase} {Z : ∀ m, ℝ → Modes m} {t a : ℝ}
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {X : Field} {I : Set ℝ}

theorem bundle {A : TorusDensity.Atlas (2*n) C B} (hs : 3 ≤ 2*n) (loc : Local hs A)
    (nz : B ≠ 0) (cont : ∀ t ∈ T.closed, ContinuousAt U t) (hi : ∀ j, Bounded U T j)
    (reg : ∀ t ∈ T.closed, (U t).fst ∈ A.region)
    (path : TorusFamilies.Smooth T.closed (samples hs C U)) :
    ∃ L, Bundle (2*n) C T U L := by
  let W := frames loc (U 0).fst (reg 0 T.zero)
  have h := density loc W cont reg path
  have a := TorusSecond.constitutive nz h
  have q (t : ℝ) (ht : t ∈ T.closed) := TorusDensity.regular A nz (reg t ht)
  have ins (t : ℝ) (ht : t ∈ T.closed) := TorusLegendre.inside _ C (q t ht)
  have cv : ContinuousOn U T.closed := fun t ht => (cont t ht).continuousWithinAt
  have var (t : ℝ) (ht : t ∈ T.closed) :=
    let r := TorusDensityHessian.represents W nz (reg t ht) (generated loc)
      (TorusLocalAtlas.regular loc (reg t ht))
    let law := TorusLagrangian.rows _ (q t ht) (select W (U t)) nz r
    TorusConstitutive.variation n a ht C _ law
      (fun v => TorusLagrangian.spaceRow _ _ r v (law v))
  refine ⟨_,cv,hi,ins,⟨fun r t ht => ClockOrder.time a ht r,?_⟩,?_⟩
  · intro r m t ht x
    obtain ⟨v,e,p⟩ := TorusFlux.form _ C _ (q t ht) (var t ht) _ _
      (TorusLinear.gradients m (embed (2*n) m x))
    have id : project (2*n) m (TorusModes.filter m v) =
        ClockApprox.matrix (2*n) m (TorusTaylor.hessian (2*n) C (U t)) x := by
      apply ClockApprox.identifies (s := 2*n) (d := TorusTaylor.hessian (2*n) C (U t)
        (filtered (2*n) m x))
      intro w
      rw [← form (2*n),partialSum,support,TorusEquation.adjoint,e]
      rfl
    rw [← id]
    exact ClockOrder.order a ht r x _ (ClockTangent.transportGraph a ht x (n := n) (v := v) p 0)
  intro p
  have f := TorusConstitutive.smoothRemainder p a
  obtain ⟨b,c,S,R,hb,hc,ctrl,ds,op⟩ := ClockTangent.symmetrizer nz (TorusSecond.smooth h)
    (fun _ ht => (f.time ht).continuousAt.continuousWithinAt)
  refine ⟨b,c,hb,hc,?_⟩
  filter_upwards [band hi cv ins,eventually_gt_atTop 0,
    ClockTangent.close _ C (rates hi (2*n)) hi cv ins (ClockTangent.allowance (2*n) (2*p))]
    with m dom hm small
  refine ⟨S,R,_,ctrl,ds,?_⟩
  intro t ht x
  exact ClockTangent.principalError C hm ht a (dom t ht) (q t ht) (var t ht)
    (TorusCharacteristics.cone _ _) (small t ht) (op t ht) x

theorem physical (h : 6 ≤ 2*n) (nz : B ≠ 0) (sub : T.closed ⊆ I)
    (sm : TorusSpacetime.Smooth I X) (reg : TorusEuler.regular I X) :
    ∃ L, Bundle (2*n) (model B h) T (lift B h X) L := by
  have a : TorusRegularPath.Smooth T.closed (TorusSpacetime.state (2*n) X) :=
    fun t ht => TorusSpacetime.smoothState sm _ t (sub ht)
  have d (t : ℝ) (ht : t ∈ T.closed) := TorusEuler.inside h sm reg (sub ht)
  have b := TorusMomentumPath.smooth h B a d
  exact bundle (TorusCoefficients.order h) (TorusConcrete.generated h nz) nz
    (fun _ ht => (TorusRegularPath.derivative a b ht).continuousAt)
    (TorusRegularPath.bounded a b) d (TorusMomentumPath.fields h B nz a d)
end Gravity.ClockExtension
