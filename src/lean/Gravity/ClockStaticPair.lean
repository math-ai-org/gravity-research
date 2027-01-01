module
public import Gravity.ClockStaticDevice

/-! At the preparation time a pulse of the density alone has no rate
term. Its row derivative is evaluated on the physical Hamiltonian
vector using the chart before taking the continuum limit. -/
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
variable {s m : ℕ} (h : 6 ≤ s) {F G : Jet → ℝ} {x : Phase} (r : Regular h x F)
  {profile : Profile} [Coding profile] (U : Set Torus)
open ClockQuadratureTime
open ClockSymbol (velocity)
open ClockPackets (centerPoint)

theorem start {ι σ P : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [TopologicalSpace P] (W : ClockBoson.Device σ ι P) (v : P) (e : W.G v = 0) :
    W.F 0 v = W.C v := by
  ext z
  have c : velocity (scaled W.n W.c) (W.G v) z = 0 := by
    rw [e]
    ext i
    change (fderiv ℝ (fun _ : Space ι => (0:ℂ)) z _).re = 0
    simp
  rw [W.pull,W.start,ClockSymbol.jointSymbol,add_apply,ClockSymbol.principalApply _ _
    (W.realG _),c,map_zero,add_zero]

theorem tangent (hz : seed s m x ∈ region m) (v : H) :
    let W := device h r U m
    let D := apparatus h r m
    velocity (scaled W.n W.c) (W.F 0 v) (point (centerPoint W.o)) =
      fderiv ℝ (ClockLie.embed (chart m) D.o) (seed s m x)
        (ClockHamilton.vector (read h r m v) (seed s m x)) := by
  intro W D
  have a := aligned h r U hz
  have o : ContDiff ℝ ∞ (fun z : Modes m => (v,z)) := contDiff_const.prodMk contDiff_id
  have d := (regularRead h r m).comp o
  change ContDiff ℝ ∞ (read h r m v) at d
  rw [start W v rfl]
  have e : point (centerPoint W.o) = ClockLie.embed (chart m) D.o (seed s m x) := a.start
  rw [e]
  exact ClockLie.push (chart m) D.ho (law h r m) (atlas m).smooth (inside _ _ hz)
    (d.differentiable (by simp) _) (ClockHamilton.evaluates _ _) (represents h r r v hz)

theorem pair (hz : seed s m x ∈ region m) (v w : H) :
    let W := device h r U m
    let X := fun u => ClockHamilton.vector (read h r m u) (seed s m x)
    form (ClockBoson.symplectic (Spin m)) (mode W v 0) (mode W w 0) =
      Complex.I / 2 * ((⟪X v,X w⟫.im : ℝ) : ℂ) :=
  ClockLie.physicalPair (apparatus h r m) (device h r U m) hz (atlas m).smooth
    (inside _ _ hz) (aligned h r U hz) v w 0 0 _ _ (tangent h r U hz v) (tangent h r U hz w)

theorem exactPair :
    ∀ᶠ m in atTop, ∀ v w : H,
      let W := device h r U m
      form (ClockBoson.symplectic (Spin m)) (mode W v 0) (mode W w 0) =
        Complex.I / 2 * (symplectic 0 (finite h F x m v) (finite h F x m w) : ℂ) := by
  filter_upwards [large s x,vectorLimit h r] with m hz vm v w
  have p := pair h r U hz v w
  dsimp only at p
  rw [vm,vm] at p
  rw [finite,finite,TorusEmbedding.form]
  exact p

end Gravity.ClockStatic
