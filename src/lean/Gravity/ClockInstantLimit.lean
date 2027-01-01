module
public import Gravity.ClockInstantSources

/-! The rate-vector limit uses the Hessian of the given Hamiltonian
and the time derivative of the clock vector, with their relative sign. -/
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

theorem formula (tr : FiniteFlow s C Z T)
    (d : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → HasDerivAt (clockAt s C J Z j m k) (Q m k t) t) :
    ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed →
      pulse s C J Z j m k t = vector ((J m).C (k,j)) (Z m t) +
        (Apply s (tangent s C Z) (clockAt s C J Z j) m k t - Q m k t) := by
  filter_upwards [tr,d] with m y e k t ht
  have a := (y t ht).1
  have b := (ClockHamilton.smooth ((J m).regG (k,j)) a).differentiableAt one_ne_zero
  have l := (b.hasFDerivAt.comp_hasDerivAt t (ClockHamilton.velocity y ht)).unique (e k t ht)
  unfold pulse ClockTangent.kick source ClockLie.pulse ClockLie.commutator
  rw [← l,matrixAt (C := C) a]
  rfl

theorem tracks (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (spec : Spectral s (lift B h R) Z T)
    (u : Operators s (model B h) T (lift B h R) L)
    (ins : ∀ t ∈ T.closed, lift B h R t ∈ region (system s (model B h))) (j : Bool × Index) :
    Track T 0 (pulse s (model B h) (ClockLocal.sources h (model B h) nz) Z j)
      (initial h (lift B h R) B L j) := by
  obtain ⟨v,o⟩ := physicalMotion h nz sol tr spec
  have ok := ClockLocal.eventually h sol tr spec
  let C := model B h
  let J := ClockLocal.sources h C nz
  rcases j with ⟨(_|_),i⟩
  · have d := (sources h sol (admRegular h nz i) o ok).1
    apply ((d.down (r := 1) 1).down (r := 0) 1).congr
    refine Eventually.of_forall fun m k t _ => ?_
    have z : vector (0 : Modes m → ℝ) = 0 := by funext x; simp [vector]
    simp only [pulse,ClockTangent.kick,source,ClockLie.pulse,ClockLie.commutator,
      show (ClockLocal.sources h (model B h) nz m).G (k,false,i) = 0 from
        ClockLocal.onlyG h (model B h) nz m k i,z]
    simp
    rfl
  obtain ⟨g,Q,q,d⟩ := sources h sol (gaugeRegular h B i) o ok
  have a := o.act (r := 1) u ins g
  apply ((a.sub (q.down (r := 1) 1)).down (r := 0) 1).congr
  filter_upwards [formula (J := J) (j := (true,i)) tr (Q := Q) d] with m l k t ht
  rw [l k t ht,show (J m).C (k,true,i) = 0 from ClockLocal.onlyC h C nz m k i]
  simp [vector]
  rfl

theorem smooth (nz : B ≠ 0) (sol : Evolution B D T R)
    (u : Operators s C T (lift B h R) L) (i : Channel) (ht : t ∈ T.closed) :
    RegularSeed (inserted h (lift B h R) B L i t) := by
  rcases i with ⟨k,(_|_),i⟩
  · exact ((seedSmooth h sol (admRegular h nz i) ht k 0).drop 1).drop 1
  have q := seedSmooth h sol (gaugeRegular h B i) ht k
  exact (((q 0).map u ht 1).sub ((q 1).drop 1)).drop 1

end Initial
end Gravity.ClockApprox
