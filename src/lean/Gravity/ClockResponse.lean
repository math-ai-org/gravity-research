module
public import Gravity.ClockPropagator

/-! The two paths that enter the trace estimate, computed from the
physical Hamiltonian, constraint and clock-momentum observables. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockHamilton
open TorusModes SpinChart SpinRealization Filter Set Topology
open scoped ComplexInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ} {R : Set (Modes m)} {H : Modes m → ℝ}
  {T : Slab} {Z : ℝ → Modes m}

open ClockLinearODE ClockPhaseSpace
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

def linearization (H : Modes m → ℝ) (Z : ℝ → Modes m) (t : ℝ) :=
  fderiv ℝ (vector H) (Z t)

theorem smoothTwo (reg : SmoothNear R H) {z : Modes m} (hz : z ∈ R) :
    ContDiffAt ℝ 2 (vector H) z :=
  (sharp m).contDiff.contDiffAt.comp z ((reg z hz).self_of_nhds.fderiv_right (by simp))

theorem continuousA (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T) :
    ContinuousOn (linearization H Z) T.closed := by
  intro t ht
  have k := ((smoothTwo reg (sol t ht).1).fderiv_right (m := 1) (by norm_num)).continuousAt
  exact (k.comp (velocity sol ht).continuousAt).continuousWithinAt

def propagator (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T) :=
  Classical.choice (existsFlow (continuousA reg sol))

def source (H C G : Modes m → ℝ) :=
  ClockLie.pulse (vector H) (vector C) (vector G)

def correction (H C G : Modes m → ℝ) :=
  ClockLie.commutator (vector H) (source H C G)

theorem smoothSource {C G : Modes m → ℝ} (reg : SmoothNear R H)
    (rc : SmoothNear R C) (rg : SmoothNear R G) {z : Modes m} (hz : z ∈ R) :
    ContDiffAt ℝ 1 (source H C G) z :=
  (smooth rc hz).add ((((smoothTwo reg hz).fderiv_right (by norm_num)).clm_apply
    (smooth rg hz)).sub (((smoothTwo rg hz).fderiv_right (by norm_num)).clm_apply (smooth reg hz)))

variable (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T)
  {C G : Modes m → ℝ} (rc : SmoothNear R C) (rg : SmoothNear R G)

def pulled (U : Flow T (linearization H Z)) (X : Modes m → Modes m) (t : ℝ) :=
  U.back t (X (Z t))

include rc rg in
theorem differentiate {t : ℝ} (ht : t ∈ T.closed) :
    HasDerivAt (pulled (propagator reg sol) (source H C G))
      (pulled (propagator reg sol) (correction H C G) t) t := by
  have d := ((smoothSource reg rc rg (sol t ht).1).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (velocity sol ht)
  exact (propagator reg sol).pull (X := source H C G ∘ Z)
    (dX := fun r => fderiv ℝ (source H C G) (Z r) (vector H (Z r))) ht d

include rc rg in
theorem continuousRate :
    ContinuousOn (pulled (propagator reg sol) (correction H C G)) T.closed := by
  intro t ht
  have h := (sol t ht).1
  have k := smoothSource reg rc rg h
  have l := smooth reg h
  have c : ContinuousAt (correction H C G) (Z t) :=
    (((k.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply l.continuousAt).sub
      (((l.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply k.continuousAt)
  exact (((propagator reg sol).backward t ht).continuousAt.clm_apply
    (c.comp (velocity sol ht).continuousAt)).continuousWithinAt

def toSpace (m : ℕ) : Modes m →L[ℝ] Space := (lift 0).comp (TorusEmbedding.embed 0 m)

def response (rc : SmoothNear R C) (rg : SmoothNear R G) :
    ClockQuadratureTime.Curve T.lo T.hi Space where
  val := toSpace m ∘ pulled (propagator reg sol) (source H C G)
  slope := toSpace m ∘ pulled (propagator reg sol) (correction H C G)
  deriv _ ht := (toSpace m).hasFDerivAt.comp_hasDerivAt _ (differentiate reg sol rc rg ht)
  cont := (toSpace m).continuous.comp_continuousOn (continuousRate reg sol rc rg)

end Gravity.ClockHamilton
