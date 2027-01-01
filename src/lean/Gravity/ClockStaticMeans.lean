module
public import Gravity.ClockStaticInformation

/-! The mean is evaluated on the measured state. Its iterated limit is
the integral of the actual density, for each normal or spatial test. -/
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

def observed (a : Regular h x G) (ψ : ∀ m, Train (device h r U m)) (v : H) (m J : ℕ) :=
  let W := device h r U m
  ⟪ψ m J,quantize (average W.o (W.n*J)) ((symbol h r a m).op v) (ψ m J)⟫

def ZeroMean (a : Regular h x G) (ψ : ∀ m, Train (device h r U m)) :=
  ∀ v ∈ localTests U, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop,
    ‖observed h r U a ψ v m J‖ < ε

theorem expectation (a : Regular h x G) (v : H) (hz : seed s m x ∈ region m) :
    let W := device h r U m
    (symbol h r a m).op v (point (centerPoint W.o)) = ↑(read h a m v (seed s m x)) := by
  intro W
  have b := (ClockLie.symbolOn (chart m) (represents h r a v hz)).self_of_nhds
  have g := (symbol h r a m).real v (point (centerPoint W.o))
  rw [← Complex.conj_eq_iff_re.mp g]
  congr 1
  have e : point (centerPoint W.o) = ClockLie.embed (chart m)
      (apparatus h r m).o (seed s m x) := (aligned h r U hz).start
  rw [e]
  exact b

theorem meanLimit (a : Regular h x G) (p : ∀ m, Concentrates (device h r U m) (ψ m)) (v : H) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop,
      dist (observed h r U a ψ v m J) (↑(energy h G v x) : ℂ) < ε := by
  intro ε he
  have outer := Complex.continuous_ofReal.continuousAt.tendsto.comp (valueLimit h a v)
  filter_upwards [large s x,Metric.tendsto_nhds.mp outer _ (half_pos he)] with m hz hm
  let W := device h r U m
  have inner := ClockReadout.mean (fun J : ℕ => average W.o (W.n*J))
    (fun _ => SpinRows.hermitian W.self _) (ψ m) (p m).1 (centerPoint W.o) (p m).2
    ((symbol h r a m).op v)
  rw [expectation h r U a v hz] at inner
  filter_upwards [Metric.tendsto_nhds.mp inner _ (half_pos he)] with J hj
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hj hm).trans_eq (add_halves ε))

theorem zeroMean (a : Regular h x G) (p : ∀ m, Concentrates (device h r U m) (ψ m)) :
    ZeroMean h r U a ψ ↔ ∀ v ∈ localTests U, energy h G v x = 0 := by
  constructor
  · intro z v hv
    by_contra ne
    let c : ℂ := ↑(energy h G v x)
    have b : 0 < ‖c‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr ne)
    obtain ⟨m,k,l⟩ := ((meanLimit h r U a p v _ (half_pos b)).and
      (z v hv _ (half_pos b))).exists
    obtain ⟨J,s,t⟩ := (k.and l).exists
    rw [dist_comm] at s
    have l₀ := dist_triangle c (observed h r U a ψ v m J) 0
    rw [dist_zero_right,dist_zero_right] at l₀
    exact (lt_irrefl _ (l₀.trans_lt ((add_lt_add s t).trans_eq (add_halves ‖c‖))))
  intro z v hv ε he
  simpa only [z v hv,Complex.ofReal_zero,dist_zero_right] using meanLimit h r U a p v ε he

end Gravity.ClockStatic
