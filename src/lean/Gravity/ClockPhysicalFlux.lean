module
public import Gravity.ClockFluxOperator
public import Gravity.ClockSourceConvergence

/-! Representation of the Hessian at the physical background. The
coefficients are derived from the constitutive law of the action. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusTaylor (hessian)
open SpatialEnergy (Op)
open TorusRealization (Reference)
open TorusPhysical (select)
variable {n : ℕ} {A : TorusDensity.Atlas (2*n) C B}

abbrev Form := Phase →L[ℝ] Cotangent

def sandwichL {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : D →L[ℝ] E) (R : E →L[ℝ] F) : (F →L[ℝ] D) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E D E L).comp ((ContinuousLinearMap.compL ℝ E F D).flip R)

def matrix (s m : ℕ) : Form →L[ℝ] Op (Modes m) :=
  sandwichL (pull s m) (filtered s m)

theorem matrixAt {z : Modes m} (hz : z ∈ domain (system s C) s m) :
    fderiv ℝ (vector (restricted (resolution s C) m)) z =
      matrix s m (TorusTaylor.hessian s C (filtered s m z)) := by
  apply ContinuousLinearMap.ext
  intro x
  exact identifies (s := s) (d := TorusTaylor.hessian s C (filtered s m z) (filtered s m x))
    (ClockTangent.restrictedForm s C hz x)

structure Operators (s : ℕ) (C : Coefficients) (T : Slab) (U : ℝ → Phase)
    (L : ℕ → ℝ → Op Phase) : Prop where
  time : ∀ r t, t ∈ T.closed → ContDiffAt ℝ ∞ (L r) t
  law : ∀ r m t, t ∈ T.closed → ∀ x,
    embed r m (matrix s m (TorusTaylor.hessian s C (U t)) x) =
      TorusModes.filter m (L r t (filtered (r+1) m x))

theorem operators (hs : 3 ≤ 2*n) (loc : TorusLocalAtlas.Local hs A) (nz : B ≠ 0)
    (ref : Reference (2*n) C A U V T)
    (sm : TorusFamilies.Smooth T.closed (TorusLocalAtlas.samples hs C U)) :
    ∃ L, Operators (2*n) C T U L := by
  let W := TorusLocalAtlas.frames loc (U 0).fst (ref.regular 0 T.zero)
  have h := TorusLocalAtlas.coefficients loc W ref sm
  have f := TorusLocalAtlas.identify loc W nz ref
  have a := TorusSecond.constitutive nz h
  refine ⟨_,fun r t ht => ClockOrder.time a ht r,?_⟩
  intro r m t ht x
  have reg := TorusDensity.regular A nz (ref.regular t ht)
  have law := TorusLagrangian.rows _ reg (select W (U t)) nz (f t ht)
  have var := TorusConstitutive.variation n a ht C _ law
    (fun v => TorusLagrangian.spaceRow _ _ (f t ht) v (law v))
  obtain ⟨v,e,p⟩ := TorusFlux.form _ C _ reg var _ _
    (TorusLinear.gradients m (embed (2*n) m x))
  have id : project (2*n) m (TorusModes.filter m v) = matrix (2*n) m (TorusTaylor.hessian (2*n) C (U t)) x := by
    apply identifies (s := 2*n) (d := TorusTaylor.hessian (2*n) C (U t) (filtered (2*n) m x))
    intro w
    rw [← form (2*n),partialSum,support,TorusEquation.adjoint,e]
    rfl
  rw [← id]
  exact ClockOrder.order a ht r x _ (ClockTangent.transportGraph a ht x (n := n) (v := v) p 0)

theorem flux (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T R) :
    ∃ L, Operators (2*n) (model B h) T (lift B h R) L ∧
      ∀ t ∈ T.closed, lift B h R t ∈ region (system (2*n) (model B h)) := by
  obtain ⟨I,N,β,hi,j,u,b,_,eq⟩ := sol
  obtain ⟨J,o,k,w,f⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I R).mp u) b
  have d : TorusEuler.regular J R := fun r hr z => TorusADM.chart (f r hr z)
  have l := TorusCoefficients.order h
  obtain ⟨ref,sm⟩ := TorusEuler.reference B h nz o k w d
    (fun t ht => TorusWeakForm.weak l B o w d (k ht) (eq t ht))
  obtain ⟨L,v⟩ := operators l (TorusConcrete.generated h nz) nz ref sm
  exact ⟨L,v,TorusFrozen.interiorPath _ _ nz ref⟩
end Gravity.ClockApprox
