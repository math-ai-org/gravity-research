module
public import Gravity.ClockSpacetimeSeed

/-! On the auxiliary open interval the linearized Hamiltonian equation
fixes both the velocity variation and the momentum derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSpatial
open TorusModes TorusTranslation TorusGenerator TorusGradient TorusRegularPath
open SpatialEnergy (Op)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open Set Filter Topology
open scoped ContDiff
variable {r s : ℕ} {I : Set ℝ} {t : ℝ}
open TorusChain (position)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {u : ℝ → Phase} {X : Field}
open TorusLegendre (Coefficients chartRegion velocity)
open TorusSymbol (change positionVariation)
open TorusTaylor (hessian)
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusCoefficients (order)
open ClockApprox (RegularSeed)
variable {C : Coefficients} {T : Slab} {B a : ℝ} {D : Data} {n : ℕ}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

def Equation (s : ℕ) (C : Coefficients) (I : Set ℝ) (U u : ℝ → Phase) :=
  ∀ t ∈ I, ∃ v, HasDerivAt u v t ∧ ∀ w, symplectic s v w = hessian s C (U t) (u t) w

structure Variation (B : ℝ) (h : 6 ≤ s) (I : Set ℝ) (X : Field) (u : ℝ → Phase) : Prop where
  opens : IsOpen I
  spacetime : TorusSpacetime.Smooth I X
  adm : TorusRecovery.SplitField I X (TorusADMOpen.time X) (TorusADMOpen.drift X)
  smooth : ClockExtension.Smooth I u
  equation : Equation s (model B h) I (lift B h X) u

theorem Variation.chart {h : 6 ≤ s} (p : Variation B h I X u) : TorusEuler.regular I X :=
  fun _ ht z => TorusADM.chart (p.adm _ ht z)

include profile in
theorem solution (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (ha : a ∈ T.closed) {x : Phase} (hx : RegularSeed x) :
    ∃ (I : Set ℝ) (u : ℝ → Phase), T.closed ⊆ I ∧ Variation B h I X u ∧
      ClockTangent.Weak (2*n) (model B h) T (lift B h X) u ∧ smoother (2*n) (u a) = x := by
  obtain ⟨I,N,β,hi,j,f,e,_⟩ := sol
  obtain ⟨J,o,k,w,l⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I X).mp f) e
  obtain ⟨S,sub,d⟩ := ClockExtension.larger o k
  have reg : TorusEuler.regular J X := fun _ ht z => TorusADM.chart (l _ ht z)
  obtain ⟨L,b⟩ := ClockExtension.physical (profile := profile) h nz d w reg
  have p : a ∈ S.closed := Ioo_subset_Icc_self (sub ha)
  obtain ⟨v,g⟩ := b.run p x
  obtain ⟨Y,y⟩ := b.all g p hx
  have c : S.core ⊆ J := Ioo_subset_Icc_self.trans d
  refine ⟨S.core,Y (2*n),sub,⟨isOpen_Ioo,fun _ ht => w _ (c ht),
    fun _ ht => l _ (c ht),fun r => ⟨Y (2*n+r),b.time g y p hx _,fun _ ht =>
      y.lower (Ioo_subset_Icc_self ht) _ _⟩,?_⟩,b.weak g y p hx sub,?_⟩
  · intro t ht
    have z : t ∈ S.closed := Ioo_subset_Icc_self ht
    refine ⟨_,b.derivative g y p hx _ ht,fun q => ?_⟩
    rw [ClockExtension.slope,ClockExtension.law b.operators z,y.lower z]
  have r := y.lower p 0 (2*n)
  rw [zero_add] at r
  exact r.trans (y.start g p)

theorem split {y z v : Phase} (reg : y.fst ∈ chartRegion s C)
    (eq : ∀ w, symplectic s v w = hessian s C y z w) :
    lower 1 v.fst = change C y z ∧ ∀ q, pair s v.snd (lower 1 q) = positionVariation s C y z q := by
  have e (q p : H) : pair s p (lower 1 v.fst) - pair s v.snd (lower 1 q) =
      pair s p (change C y z) - positionVariation s C y z q :=
    (eq (WithLp.toLp 2 (q,p))).trans (TorusSymbol.second s C reg _ _)
  constructor
  · apply separates s
    intro p
    simpa [positionVariation,show ((0:H),(0:H)) = (0 : H × H) from rfl] using e 0 p
  intro q
  simpa using e q 0
end Gravity.ClockSpatial
