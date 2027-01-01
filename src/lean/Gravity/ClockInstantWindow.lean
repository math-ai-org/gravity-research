module
public import Gravity.ClockClassicalEstimate

/-! At a single observation time only the Hamiltonian velocity is
available from the equations. Smooth background values near that
time may be used to differentiate the test, without solving there. -/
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
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}
open ClockSource (rate)
variable {P Q : Family} {a : K → ℝ → Phase} {d : ℕ}
open ClockSource (adm gauge)
open TorusCoefficients (order)
open HarmonicJets (Index)
open ClockLocal (cutoff)
open SpatialEnergy (Op)
variable {L : ℕ → ℝ → Op Phase} {p : ℕ → ℝ → Form} {q : ℝ → Form}
  {M : ℝ → Op Phase} {b : K → ℝ → Phase}
variable {n : ℕ} {u : ℕ → K → ℝ → Phase}
open ClockExperiment (Sources)
open ClockProbe (Channel)
variable {J : ∀ m, Sources s C m (Bool × Index)} {j : Bool × Index}

variable {S : Slab} {I : Set ℝ}
namespace Initial

def Regular (h : 6 ≤ s) (f : Jet → ℝ) :=
  ∀ x, ClockSlice.valid (order h) x → ∀ z, ContDiffAt ℝ ∞ f (jet h x z)

theorem admRegular (nz : B ≠ 0) (i : Index) : Regular h (adm B i) :=
  fun _ l z => ClockLocal.smoothDensity h nz l (0,i) z

theorem gaugeRegular (B : ℝ) (i : Index) : Regular h (gauge B i) := by
  intro y hy z
  obtain ⟨_,_,a⟩ := ClockLocal.splitAt h hy z
  have c : ContDiff ℝ ∞ (fun y : Jet => y none) := by fun_prop
  exact (ClockLocal.smoothClock a B (ClockLocal.unit i)).comp (jet h y z) c.contDiffAt

theorem window (sol : Evolution B D T R) (reg : Regular h f) :
    ∃ S : Slab, T.closed ⊆ S.core ∧ S.lo < S.hi ∧ Background h S.closed (lift B h R) f := by
  obtain ⟨_,_,_,o,sub,u,b,_⟩ := sol
  obtain ⟨J,a,j,w,k⟩ := TorusADMOpen.extend o sub ((TorusPointwise.equivalence _ _).mp u) b
  obtain ⟨S,c,d⟩ := ClockExtension.larger a j
  have v : TorusRegularPath.Smooth S.closed (TorusSpacetime.state s R) :=
    fun t ht => TorusSpacetime.smoothState w s t (d ht)
  have r := TorusMomentumPath.smooth h B v (fun _ ht =>
    TorusEuler.inside h w (fun _ hr z => TorusADM.chart (k _ hr z)) (d ht))
  refine ⟨S,c,(c T.zero).1.trans (c T.zero).2,v,r,?_⟩
  intro t ht
  filter_upwards [a.mem_nhds (d ht)] with y hy
  exact reg _ (ClockSlice.regularLift h B ⟨J,a,hy,w,k⟩)

theorem seedSmooth (sol : Evolution B D T R) (reg : Regular h f) (ht : t ∈ T.closed)
    (k : K) (d : ℕ) : RegularSeed (rate h 1 d (lift B h R) f k t) := by
  obtain ⟨S,c,w,b⟩ := window h sol reg
  exact smoothRate h w b k d (Ioo_subset_Icc_self (c ht))

theorem send (sol : Evolution B D T R) (reg : Regular h f)
    (du : ∀ t ∈ T.closed, HasDerivAt (lift B h R) (V t) t) :
    let U := lift B h R
    Sent s 2 T (fun t => step (response h f) (U t,V t)) (rate h 1 1 U f) := by
  intro U m k t ht
  obtain ⟨S,c,_,b⟩ := window h sol reg
  have i := Ioo_subset_Icc_self (c ht)
  have a := chain (show ContDiffAt ℝ ∞ (response h f) (U t) from
    (regular h (b.density t i).self_of_nhds).2) (du t ht)
  have z := (embed 2 m).hasFDerivAt.comp_hasDerivAt t
    ((packet s m k).hasFDerivAt.comp_hasDerivAt t a)
  have e := (TorusModes.filter m).hasFDerivAt.comp_hasDerivAt t
    (ClockSource.next h b i 1 0 k)
  apply z.unique
  apply e.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (c ht).1 (c ht).2] with r hr
  exact transmit h b m k r hr

end Initial
end Gravity.ClockApprox
