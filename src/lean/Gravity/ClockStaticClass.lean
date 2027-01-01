module
public import Gravity.ClockStaticADM

/-! Constant-coefficient clock class. The kinetic law is arbitrary
on the regular chart. No quadratic ansatz or displacement law is
needed for the single-time equivalence. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology
open TorusModes TorusParseval TorusScheme
open ClockLocal (Jet)
open SpinChart SpinRealization SpinRows SpinWave SpinFourier
open ClockDecode
open ClockExperiment (Spin)
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff
variable {s m : ℕ} (h : 6 ≤ s) {F G : Jet → ℝ} {x : Phase}
  {profile : Profile} [Coding profile] {U : Set Torus}
open TorusCoefficients (order)
open ClockSlice (valid phaseData)
open ClockLocal (jet)
open TorusADM (Split Shift Spatial)
open TorusJetDensity (base)
open scoped Matrix.Norms.Operator
variable {B : ℝ} (nz : B ≠ 0) (ax : valid (order h) x)
open ClockLocal (Q radius scalarGrad pφ mixed scalarNorm ricci connection slot site)
open TorusLocal (Point)

abbrev Arguments := Spatial × Spatial × ℝ

def arguments (B : ℝ) (p : Point) : Arguments :=
  (Q p,mixed B p * (Q p)⁻¹,pφ p / radius p)

def laplace (y : Jet) :=
  ∑ i : Fin 3, ∑ j : Fin 3, (Q (y none))⁻¹ i j *
    (scalarGrad (y (some i)) j - ∑ k : Fin 3, connection i (y none) k j * scalarGrad (y none) k)

def density (B b c e Λ : ℝ) (f : Arguments → ℝ) (y : Jet) :=
  radius (y none) * (f (arguments B (y none)) - b * ricci y -
    e * laplace y - c * scalarNorm (y none) + Λ)

variable {y : Jet} {p : Point} {N : ℝ} {β : Shift} {f : Arguments → ℝ}

include nz in
theorem smoothArguments (a : Split (base p) N β) :
    ContDiffAt ℝ ∞ (arguments B) p :=
  ClockLocal.smoothQ.contDiffAt.prodMk
    (((ClockLocal.smoothMixed a nz).mul (ClockLocal.inverse a)).prodMk
      (ClockLocal.smoothP.contDiffAt.div (ClockLocal.smoothRadius a) (ClockLocal.positive a).ne'))

theorem smoothLaplace (a : Split (base (y none)) N β) : ContDiffAt ℝ ∞ laplace y := by
  have m := (slot none).contDiffAt (x := y)
  have q := (ClockLocal.inverse a).comp y m
  have g (i : Option (Fin 3)) (j : Fin 3) :=
    (contDiff_pi.mp ClockLocal.smoothScalar j).contDiffAt.comp y (slot i).contDiffAt
  unfold laplace
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((GraphLog.entry i j).contDiff.contDiffAt.comp y q).mul ((g (some i) j).sub ?_)
  have u := (ClockLocal.smoothConnection (p := y none) a i).comp y m
  exact ContDiffAt.sum fun k _ =>
    ((GraphLog.entry k j).contDiff.contDiffAt.comp y u).mul (g none k)

def KineticNear (h : 6 ≤ s) (x : Phase) (B : ℝ) (f : Arguments → ℝ) :=
  ∀ z, ∀ᶠ a in 𝓝 (arguments B (site h x z)), ContDiffAt ℝ ∞ f a

include nz in
theorem smoothDensity (split : Split (base (y none)) N β)
    (k : ContDiffAt ℝ ∞ f (arguments B (y none))) (b c e Λ : ℝ) :
    ContDiffAt ℝ ∞ (density B b c e Λ f) y := by
  have t := (slot none).contDiffAt (x := y)
  have u := (smoothArguments nz (p := y none) split).comp y t
  have l := k.comp y u
  have q := (ClockLocal.smoothNorm (p := y none) split).comp y t
  exact ((ClockLocal.smoothRadius (p := y none) split).comp y t).mul
    ((((l.sub (contDiffAt_const.mul (ClockLocal.smoothRicci (y := y) split))).sub
      (contDiffAt_const.mul (smoothLaplace (y := y) split))).sub
      (contDiffAt_const.mul q)).add contDiffAt_const)

include ax nz in
theorem densityRegular (d : KineticNear h x B f) (b c e Λ : ℝ) :
    Regular h x (density B b c e Λ f) := by
  let A := fun p : Phase × Torus => arguments B (site h p.1 p.2)
  have zc (z : Torus) : ContinuousAt A (x,z) := by
    obtain ⟨_,_,a⟩ := ClockLocal.splitAt h ax z
    have l : Continuous (fun p : Phase × Torus => site h p.1 p.2) :=
      ((site h).continuous.comp continuous_fst).eval continuous_snd
    have t := (smoothArguments nz (p := site h x z) a).continuousAt.tendsto
    exact t.comp (l.tendsto (x,z))
  have v := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun w (z : Torus) => ContDiffAt ℝ ∞ f (A (w,z))) (by
      intro z _
      exact (zc z).eventually (d z))
  filter_upwards [v,(ClockLocal.regular h).mem_nhds ax] with w hw g z
  obtain ⟨_,_,a⟩ := ClockLocal.splitAt h g z
  exact smoothDensity nz (y := jet h w z) a (hw z (mem_univ _)) b c e Λ

theorem localClock (b c e Λ : ℝ) (d : KineticNear h x B f)
    (sm : SmoothData x) (op : IsOpen U)
    (a : ∀ z ∈ U, density B b c e Λ f (jet h x z) = 0)
    (m : ∀ i z, z ∈ U → TorusCanonical.Hi B (phaseData (order h) B x ax) z i = 0) :
    NoClock h (densityRegular h nz ax d b c e Λ) U (admMomentum h nz ax) ↔
      Commutes h (density B b c e Λ f) x U := by
  apply iffCommutes h _ _ _ sm op a
  simpa only [ClockLocal.momentumValue h nz ax] using m

end Gravity.ClockStatic
