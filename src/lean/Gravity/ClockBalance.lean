module
public import Gravity.ClockWave

/-! The off-shell contracted Bianchi identity for twice the
trace-reversed residual, before imposing either equation of motion. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ} {s t : ℝ}
open TorusBalance TorusStressBalance TorusConstraintWave TorusRules TorusCurvature
open scoped Matrix.Norms.Operator
variable {p : Event} {κ : ℝ}

def tensor (κ : ℝ) (X : Field) :=
  combine 2 (-2*κ) (ricComponent X) (square (gradient X))

theorem ricRegular (h : Region I X) (t : p.1 ∈ I) : Regular (ricComponent X) p := by
  intro i j
  have a : smooth (fun q => TorusContraction.ric (curvature X q) i j) p :=
    TorusRules.sum fun k => (smoothR (smoothA h t) k i).clm (TorusDensitized.entry k j)
  have e : ricComponent X i j =ᶠ[𝓝 p] fun q => TorusContraction.ric (curvature X q) i j :=
    (nearby h t).mono (fun _ ht => (ricciValue h ht i j).symm)
  have c : ContinuousAt (shift p) (origin p) := by unfold shift TorusShift.displacement; fun_prop
  have v : Tendsto (shift p) (𝓝 (origin p)) (𝓝 p) := by simpa only [TorusPartial.center] using c.tendsto
  exact ContDiffAt.congr_of_eventuallyEq a (e.comp_tendsto v)

theorem scalarSource (h : Region I X) (t : p.1 ∈ I) (k : Index) :
    balance X (square (gradient X)) k p =
      2 * (gradient X k p * divergence X (gradient X) p) := by
  have a := gradientSmooth h t
  have e : (∑ i, ∑ j, M X p i j * (diff i (gradient X k) p * gradient X j p)) =
      ∑ i, ∑ j, M X p i j * (diff k (gradient X i) p * gradient X j p) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by rw [mixed h t i k]
  rw [balance,squareDerivative X a,add_comm,← expand h t (u := square (gradient X) k)
    (fun j => mul (a k) (a j)),TorusStressBalance.transport h t a,e]
  ring

theorem offShell (h : Region I X) (t : p.1 ∈ I) (k : Index) :
    balance X (tensor κ X) k p = -4 * κ * gradient X k p * divergence X (gradient X) p := by
  have a : Regular (square (gradient X)) p :=
    fun i j => mul (gradientSmooth h t i) (gradientSmooth h t j)
  rw [tensor,linear (ricRegular h t) a,geometric h t,scalarSource h t]
  ring

theorem diffZero {f : Event → ℝ} (z : ∀ᶠ q in 𝓝 p, f q = 0) (j : Index) :
    diff j f p = 0 := by
  have e : f =ᶠ[𝓝 p] fun _ => 0 := z
  rw [TorusRules.congr e,diffAlong (TorusRules.constant 0),deriv_const]

theorem homogeneous (h : Region I X) (t : p.1 ∈ I)
    (g : ∀ᶠ q in 𝓝 p, ∀ i, TorusRicci.clock X i q = 0)
    (a : ∀ i, smooth (u i) p)
    (law : ∀ k, balance X (strain u) k p = 0) (k : Index) : linearWave X (u k) p := by
  have z (i : Index) : ∀ᶠ q in 𝓝 p, TorusBalance.dm X i q = 0 := by
    filter_upwards [g, nearby h t] with q hq r
    rw [gauge h r]
    simp [raise,hq]
  have e := law k
  rw [TorusStressBalance.split h t a] at e
  simp only [fun i => (z i).self_of_nhds,zero_mul,Finset.sum_const_zero,add_zero,
    mul_eq_zero,OfNat.ofNat_ne_zero,false_or] at e
  unfold linearWave
  rw [show grad (u k) = column u k from rfl,e]
  simp [force,fun i => (z i).self_of_nhds,fun i => diffZero (z i) i]

end Gravity.ClockWave
