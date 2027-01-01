module
public import Gravity.ClockStaticSelection
public import Gravity.ClockStaticReading

/-! All smooth local normal pulses are suppressed on the same pure
states. The converse uses the finite row commutator and its classical
limit, independently of the covariance construction. -/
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
open ClockSymbol (reading)
open ClockBoson (signal)
variable {ψ : ∀ m, Train (device h r U m)}

def Quiet (ψ : ∀ m, Train (device h r U m)) :=
  ∀ v ∈ localTests U, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop,
    reading (device h r U m) ((device h r U m).C v) J (ψ m J) < ε

theorem sufficesForQuiet (sm : SmoothData x) (a : ClosedAt h F x U) :
    ∃ ψ : ∀ m, Train (device h r U m), (∀ m, Concentrates (device h r U m) (ψ m)) ∧
      Quiet h r U ψ := by
  let W := device h r U
  obtain ⟨u,hu,k⟩ := selection h r U sm a
  choose v p eq using fun m => normalize (W m) (hu m)
  refine ⟨v,p,fun y hy ε he => ?_⟩
  obtain ⟨c,hc,g⟩ := covers U hy
  filter_upwards [k (c^2 * ε) (by positivity)] with m hm
  filter_upwards [hm,eq m] with J hj e
  have t := hj _ g
  rw [zeroRate (W m) _ _ _ rfl] at t
  have l : (W m).C (c • y) = c • (W m).C y := map_smul (symbol h r r m).op c y
  rw [l,scaleInfo] at t
  rw [e]
  exact lt_of_mul_lt_mul_left t (sq_nonneg c)

theorem derivativeLimit (sm : SmoothData x) (v w : H) :
    Tendsto (fun m =>
      let W := device h r U m
      fderiv ℝ (W.C w) (point (centerPoint W.o))
        (velocity (scaled W.n W.c) (W.C v) (point (centerPoint W.o)))) atTop
      (𝓝 (2 * Complex.I * (Complex.I / 2 * (bracket h F x v w : ℂ)))) := by
  have l := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (convergence h sm r v w)).const_mul (Complex.I / 2)
  apply (l.const_mul (2 * Complex.I)).congr'
  filter_upwards [exactPair h r U] with m e
  have t := ClockDecode.bracket (device h r U m) v w 0 0
  rw [e v w,start _ v rfl,start _ w rfl] at t
  exact t

theorem necessary (sm : SmoothData x)
    (p : ∀ m, Concentrates (device h r U m) (ψ m)) (q : Quiet h r U ψ) :
    ClosedAt h F x U := by
  intro v hv w hw
  let W := device h r U
  have b := ClockSymbol.weakClosure W (fun m => (W m).C v) (fun m => (W m).C w)
    (fun m => (W m).realC v) (fun m => (W m).realC w)
    (fun m => centerPoint (W m).o) ψ (fun m => (p m).1) (fun m => (p m).2)
    (fun ε he => ((q v hv ε he).and (q w hw ε he)).mono fun _ l => l.1.and l.2)
    (derivativeLimit h r U sm v w)
  simpa [mul_eq_zero] using b

end Gravity.ClockStatic
