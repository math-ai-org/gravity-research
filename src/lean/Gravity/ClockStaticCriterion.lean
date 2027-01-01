module
public import Gravity.ClockStaticMeans
public import Gravity.ClockStaticLocalization

/-! Local single-time criterion. The four means recover the pointwise
constraints. The only additional condition for simultaneous suppression
is commutation of the normal pulses on the chosen open set. -/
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

include r in
theorem scalarEq (sm : SmoothData x) {v w : H} (a : scalar v = scalar w) :
    impulse h F x v = impulse h F x w := by
  have e : smear v = smear w := by
    apply ContinuousLinearMap.ext
    intro u
    change TorusCoefficients.average (scalar v * u) = TorusCoefficients.average (scalar w * u)
    rw [a]
  exact tendsto_nhds_unique (strong h sm r v)
    ((strong h sm r w).congr (fun m => by rw [finite,finite,kick,kick,e]))

def Supported (U : Set Torus) (f : TorusProfiles.Profile) :=
  TorusProfiles.Test f ∧ tsupport f ⊆ U

def Commutes (h : 6 ≤ s) (F : Jet → ℝ) (x : Phase) (U : Set Torus) :=
  ∀ f, Supported U f → ∀ g, Supported U g →
    bracket h F x (coefficients f) (coefficients g) = 0

include r in
theorem closedAt (sm : SmoothData x) : ClosedAt h F x U ↔ Commutes h F x U := by
  constructor
  · exact fun q _ a _ b => q _ (represented a.1 a.2) _ (represented b.1 b.2)
  intro q v hv w hw
  have a := regularTest hv
  have b := regularTest hw
  have e := q (scalar v) ⟨a,hv.2⟩ (scalar w) ⟨b,hw.2⟩
  rw [bracket,scalarEq h r sm (recovered a),scalarEq h r sm (recovered b)] at e
  exact e

theorem means (a : Regular h x G) (op : IsOpen U)
    (p : ∀ m, Concentrates (device h r U m) (ψ m)) :
    ZeroMean h r U a ψ ↔ ∀ z ∈ U, G (ClockLocal.jet h x z) = 0 :=
  (zeroMean h r U a p).trans (vanishing h a op)

variable {Y : Fin 3 → Jet → ℝ} (k : ∀ i, Regular h x (Y i))

def NoClock (k : ∀ i, Regular h x (Y i)) :=
  ∃ ψ : ∀ m, Train (device h r U m),
    (∀ m, Concentrates (device h r U m) (ψ m)) ∧ Quiet h r U ψ ∧
      ZeroMean h r U r ψ ∧ ∀ i, ZeroMean h r U (k i) ψ

theorem criterion (sm : SmoothData x) (op : IsOpen U) :
    NoClock h r U k ↔
      (∀ z ∈ U, F (ClockLocal.jet h x z) = 0) ∧
      (∀ i z, z ∈ U → Y i (ClockLocal.jet h x z) = 0) ∧ Commutes h F x U := by
  constructor
  · rintro ⟨ψ,p,q,b,d⟩
    exact ⟨(means h r U r op p).mp b,fun i => (means h r U (k i) op p).mp (d i),
      (closedAt h r U sm).mp (necessary h r U sm p q)⟩
  rintro ⟨b,d,e⟩
  obtain ⟨ψ,p,q⟩ := sufficesForQuiet h r U sm ((closedAt h r U sm).mpr e)
  exact ⟨ψ,p,q,(means h r U r op p).mpr b,fun i => (means h r U (k i) op p).mpr (d i)⟩

theorem iffCommutes (sm : SmoothData x) (op : IsOpen U)
    (energyZero : ∀ z ∈ U, F (ClockLocal.jet h x z) = 0)
    (momentumZero : ∀ i z, z ∈ U → Y i (ClockLocal.jet h x z) = 0) :
    NoClock h r U k ↔ Commutes h F x U := by
  rw [criterion h r U k sm op,and_iff_right energyZero,and_iff_right momentumZero]

end Gravity.ClockStatic
