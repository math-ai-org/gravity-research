module
public import Gravity.ClockInstantLimit

/-! The inverse propagator at the initial time is the identity.
The one-point estimate uses no time derivative of a limiting path. -/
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

def fixed (T : Slab) (v : Phase) : ClockProbe.Path T :=
  ⟨fun _ => v, fun _ => 0, fun _ _ => hasDerivAt_const _ _, continuousOn_const⟩

theorem value (tr : ClockExperiment.Path s C m (Z m) T) (i : Channel) :
    (ClockExperiment.finite J Z T m i).val 0 =
      ClockPhaseSpace.lift 0 (embed 0 m (pulse s C J Z i.2 m i.1 0)) := by
  rw [(ClockTangent.finiteBack _ _ (J := J) tr i 0).1, ClockTangent.backEq _ _ tr,
    Function.comp_apply, pulled, ClockLinearODE.Flow.start]
  rfl

theorem estimate (nw : ¬ T.lo < T.hi) (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (spec : Spectral s (lift B h R) Z T)
    (u : Operators s (model B h) T (lift B h R) L)
    (ins : ∀ t ∈ T.closed, lift B h R t ∈ region (system s (model B h))) :
    ClockExperiment.Estimates (ClockLocal.sources h (model B h) nz) Z T
      (fun i => fixed T (inserted h (lift B h R) B L i 0)) := by
  have atZero : ∀ t ∈ T.closed, t = 0 :=
    fun _ ht => by linarith [ht.1,ht.2,T.zero.1,T.zero.2]
  have lim := tracks h nz sol tr spec u ins
  let e := ClockPhaseSpace.lift 0
  refine ⟨?_,fun w => (nw w).elim,?_⟩
  · intro i t ht
    rw [atZero t ht]
    refine (e.continuous.continuousAt.tendsto.comp
      (Good.point (lim i.2) i.1 0 T.zero)).congr' ?_
    filter_upwards [tr] with m r
    exact (value r i).symm
  choose D d b using fun j => Good.bound (lim j)
  refine ⟨‖e‖*(∑ j, D j),?_⟩
  filter_upwards [tr,eventually_all.mpr b] with m r p i t ht
  rw [atZero t ht,value r,mul_assoc]
  have l := Finset.single_le_sum (f := D) (fun j _ => d j) (Finset.mem_univ i.2)
  exact ⟨(e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((p i.2 i.1 0 T.zero).trans
    (mul_le_mul_of_nonneg_right l (weight _))) (norm_nonneg _)),fun w => (nw w).elim⟩

end Initial
end Gravity.ClockApprox
