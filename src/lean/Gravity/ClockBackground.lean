module
public import Gravity.ClockBianchi
public import Gravity.TorusFromData

/-! The background and its constraints come from the same Cauchy data
as the spin model. Only the perturbation satisfies linearized equations. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ}
open TorusBalance TorusStressBalance TorusConstraintWave TorusRules TorusCurvature
variable {p : Event} {κ : ℝ}
open TorusRegularPath (SpaceTime)
open scoped ContDiff
variable {A : ℝ → Field}
open TorusCauchyLimit (coupling calibration)
open TorusFromData (Evolution)
open TorusADMOpen (time drift)
variable {g : ℝ} {d : TorusCauchy.Data} {s t : ℝ}

def perturbation (T : Slab) (κ : ℝ) (X : Field) (u : Index → Event → ℝ) :=
  (∃ A, Linearized T κ X A u) ∧
    ∃ V : Set ℝ, IsOpen V ∧ T.closed ⊆ V ∧ ∀ t ∈ V, ∀ i, At (u i) t

def kernel (X : Field) (u : Index → Event → ℝ) (t : ℝ) :=
  (∀ z i, u i (t,z) = 0) ∧ (∀ z i, constraint X (time X) (drift X) u t z i = 0)

theorem background (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    ∃ J, IsOpen J ∧ T.closed ⊆ J ∧ TorusSpacetime.Smooth J X ∧
      SplitField J X (time X) (drift X) ∧
      (∀ t, t ∈ T.closed → TorusFieldLimit.Equations (coupling g) X t) ∧ Harmonic T X ∧
      ∀ q : Event, q.1 ∈ T.closed → ∀ i j, tensor (g^2) X i j q = 0 := by
  obtain ⟨I,N,β,hi,j,v,a,r,eq⟩ := sol
  obtain ⟨J,o,m,w,b⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I X).mp v) a
  have B := TorusBianchi.region o w b
  have c := (TorusADMConstraint.equivalence (calibration hg) r B (m T.zero)).mp adm
  have con := TorusInitialSlice.constraints r B (m T.zero) b c
  have e (y : ℝ) (hy : y ∈ T.closed) := TorusFieldLimit.derive o w b (m hy) (eq y hy)
  have z (q : Event) (hq : q.1 ∈ T.closed) (i : Index) := TorusPropagation.propagate
    (calibration hg) B m b e (TorusInitialSlice.harmonic r B (m T.zero)) con
    q.1 hq q.2 i
  have harmonic : Harmonic T X := fun q hq i => congrArg Prod.fst (z q hq i)
  have zero (q : Event) (hq : q.1 ∈ T.closed) (i j : Index) : tensor (g^2) X i j q = 0 := by
    have d0 (i j : Index) : diff j (TorusRicci.clock X i) q = 0 :=
      congrFun (congrArg Prod.snd (z q hq i)) j
    have y := reduced (calibration hg) ((e _ hq).2 q.2) i j
    change TorusEinstein.residual _ X q i j = (diff j (TorusRicci.clock X i) q +
      diff i (TorusRicci.clock X j) q - TorusRicci.clock X i q * TorusRicci.clock X j q) / 2 at y
    rw [d0,d0,harmonic q hq] at y
    unfold tensor combine ricComponent square gradient
    unfold TorusEinstein.residual at y
    linear_combination 2 * y
  exact ⟨J,o,m,w,b,e,harmonic,zero⟩

theorem preserve (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) (h : perturbation T (g^2) X u)
    (hs : s ∈ T.closed) (ht : t ∈ T.closed) (k : kernel X u s) : kernel X u t := by
  obtain ⟨J,o,m,w,b,e,harmonic,zero⟩ := background hg adm sol
  have B := TorusBianchi.region o w b
  obtain ⟨⟨A,l⟩,V,op,sub,reg⟩ := h
  have law (p : Event) (hp : p.1 ∈ T.core) (i : Index) : linearWave X (u i) p :=
    wave l harmonic zero hp (fun k => (reg _ (sub (Ioo_subset_Icc_self hp)) k).smooth p.2)
      (TorusBalance.wave B (m (Ioo_subset_Icc_self hp)) (e _ (Ioo_subset_Icc_self hp)).1) i
  have b' : SplitField (J ∩ V) X (time X) (drift X) := fun y hy => b y hy.1
  have out := propagate (TorusBianchi.region (o.inter op) (fun y hy => w y hy.1) b') b'
    (fun _ hy => ⟨m hy,sub hy⟩) (fun y hy => reg y hy.2) law hs k.1 k.2 ht
  exact ⟨fun z i => (out z i).1,fun z i => (out z i).2⟩

end Gravity.ClockWave
