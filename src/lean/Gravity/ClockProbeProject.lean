module
public import Gravity.ClockRateLimit
public import Gravity.ClockHamiltonForm

/-! Pair the transported finite gradient against the spectral
projection of a fixed initial variation. Only strong convergence in
the common Hilbert space is needed for the resulting scalar limit. -/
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

open TorusEmbedding (project hard hardApprox partialSum)
def form (x y : Space) := 2 * ⟪x,operator y⟫.im

theorem represented (x y : Phase) :
    form (ClockPhaseSpace.lift 0 x) (ClockPhaseSpace.lift 0 y) = symplectic 0 x y := by
  rw [form,ClockPhaseSpace.pairing]
  simp [div_eq_mul_inv,Complex.mul_im]

theorem physical (x y : Modes m) :
    form (toSpace m x) (toSpace m y) = ⟪x,y⟫.im := by
  exact (represented _ _).trans (TorusEmbedding.form 0 m x y)

theorem tested {V : ℕ → Space} {x : Phase} {D : ℕ → ℝ} {a : ℝ}
    (v : Tendsto V atTop (𝓝 (ClockPhaseSpace.lift 0 x))) (u : Phase)
    (test : ∀ᶠ m in atTop, form (V m) (toSpace m (project 0 m u)) = D m)
    (lim : Tendsto D atTop (𝓝 a)) : symplectic 0 x u = a := by
  have k : Tendsto (fun m => toSpace m (project 0 m u)) atTop (𝓝 (ClockPhaseSpace.lift 0 u)) := by
    simp only [toSpace,ContinuousLinearMap.comp_apply,partialSum]
    exact (ClockPhaseSpace.lift 0).continuous.continuousAt.tendsto.comp (hardApprox u)
  rw [← represented]
  have c : Tendsto (fun m => form (V m) (toSpace m (project 0 m u))) atTop
      (𝓝 (form (ClockPhaseSpace.lift 0 x) (ClockPhaseSpace.lift 0 u))) :=
    tendsto_const_nhds.mul (Complex.continuous_im.continuousAt.tendsto.comp
      (v.inner (𝕜 := ℂ) (operator.continuous.continuousAt.tendsto.comp k)))
  exact tendsto_nhds_unique (c.congr' test) lim

def push (s : ℕ) (B : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (t : ℝ) (u : Phase) (m : ℕ) : Modes m := by
  classical
  exact if sol : Path s B m (Z m) T then
    (propagator ((resolution s B).smooth m) sol).fwd t (project 0 m u)
    else 0

theorem disappears {G H C : Modes m → ℝ} (e : G = 0) :
    source H C G = vector C := by
  have z : vector G = 0 := funext fun x => by simp [ClockHamilton.vector,e]
  funext x
  simp [source,ClockLie.pulse,ClockLie.commutator,z]

end Gravity.ClockExperiment
