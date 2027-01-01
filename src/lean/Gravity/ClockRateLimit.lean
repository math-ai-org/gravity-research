module
public import Gravity.ClockSpectrum
public import Gravity.ClockSlopeLimit
public import Gravity.ClockPulledRate

/-! Identification of the continuum rate on every normalized test.
The cutoff assumptions only refer to values and the existing uniform
estimate for the joint observable. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
open ClockProbe (Channel)
open HarmonicJets (Index)
variable {profile : Profile} [Coding profile] {s m : ℕ} {B : Coefficients}
  {T : Slab} {Z : ∀ m, ℝ → Modes m}
  {A : ∀ m, Sources s B m (Bool × Index)}
  {y : Channel → ClockProbe.Path T} {w : Mode × Index → ClockProbe.Path T}

def momentum (A : ∀ m, Sources s B m (Bool × Index)) (Z : ∀ m, ℝ → Modes m)
    (T : Slab) (m : ℕ) (j : Mode × Index) : ℝ → Space := by
  classical
  exact if sol : Path s B m (Z m) T then
    toSpace m ∘ pulled (propagator ((resolution s B).smooth m) sol)
      (vector ((A m).G (j.1,true,j.2)))
    else 0

def Clocks (A : ∀ m, Sources s B m (Bool × Index)) (Z : ∀ m, ℝ → Modes m)
    (T : Slab) (w : Mode × Index → ClockProbe.Path T) :=
  ∀ j t, t ∈ T.closed → Tendsto (fun m => momentum A Z T m j t) atTop
    (𝓝 (ClockPhaseSpace.lift 0 ((w j).val t)))

theorem rateLimit (flow : FiniteFlow s B Z T)
    (split : ∀ m k i, (A m).C (k,true,i) = 0)
    (wide : T.lo < T.hi) (est : Estimates A Z T y) (clock : Clocks A Z T w)
    (t : ℝ) (ht : t ∈ T.closed) (k : Mode) (i : Index) :
    (y (k,true,i)).val t = -(w (k,i)).slope t := by
  classical
  obtain ⟨C,b⟩ := est.growth
  let j := (k,true,i)
  let v := fun m => finite A Z T m j
  have k₀ : ∀ᶠ m in atTop, ∀ r ∈ T.closed,
      HasDerivAt (momentum A Z T m (k,i)) (-(v m).val r) r ∧
      HasDerivAt (fun a => -(v m).val a) (-(v m).slope r) r ∧
        ‖-(v m).slope r‖ ≤ C * ratio k := by
    filter_upwards [b,flow] with m hm f r hr
    refine ⟨?_,((v m).deriv r hr).fun_neg,by rw [norm_neg]; exact (hm j r hr).2 wide⟩
    have p : Path s B m (Z m) T := f
    simp only [v,j,momentum,finite,dite_eq_left p]
    exact clockRate _ _ _ _ (split m k i) hr
  have a := ClockProbe.limitDerivative (F := fun m => momentum A Z T m (k,i))
    (D := fun m r => -(v m).val r) (A := fun m r => -(v m).slope r)
    (f := (embedCurve (T := T) (w (k,i))).val)
    (d := fun r => -ClockPhaseSpace.lift 0 ((y j).val r)) k₀ (clock (k,i))
    (fun r hr => (est.value j r hr).neg) ht
  have u := uniqueDiffOn_Icc wide t ht
  have l := (a.derivWithin u).symm.trans
    (((embedCurve (T := T) (w (k,i))).deriv t ht).hasDerivWithinAt.derivWithin u)
  apply injection 0
  rw [map_neg]
  exact neg_eq_iff_eq_neg.mp l

end Gravity.ClockExperiment
