module
public import Gravity.ClockNecessity

/-! Relate the operator measurements to the actual single pulse at
time zero. Complete the finitely many unnormalized states by unit vectors. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Topology SpinRows SpinWave SpinFourier ClockPackets ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P] (W : ClockBoson.Device σ ι P)

abbrev Train (W : ClockBoson.Device σ ι P) := ∀ J : ℕ, Many (Option σ) (W.n*J)

def Concentrates (ψ : Train W) :=
  (∀ J, ‖ψ J‖ = 1) ∧ Tendsto (fun J => ‖err (average W.o (W.n*J)) (centerPoint W.o)
    (ψ J)‖) atTop (𝓝 0)

theorem normalize {u : Family σ} (a : ClockBoson.prepared W u) :
    ∃ ψ : Train W, Concentrates W ψ ∧ ∀ᶠ J in atTop, ψ J = u (W.n*J) := by
  classical
  have unit : ‖(reference : ClockPackets.One σ)‖ = 1 := by simp [reference]
  let ψ : Train W := fun J => if ‖u (W.n*J)‖ = 1 then u (W.n*J)
    else power reference (W.n*J)
  have e : ∀ᶠ J in atTop, ψ J = u (W.n*J) := by
    filter_upwards [a.1] with J h
    simp only [ψ,h,ite_true]
  refine ⟨ψ,⟨?_,a.2.congr' ?_⟩,e⟩
  · intro J
    unfold ψ
    split
    · assumption
    exact normalized unit _
  filter_upwards [e] with J h
  rw [h]

theorem zeroRate (u : Family σ) (J : ℕ) (p : P) (e : W.G p = 0) :
    4 * ClockBoson.signal W u J 0 p ^ 2 = reading W (W.C p) J (u (W.n*J)) := by
  let O := average W.o (W.n*J)
  have z : quantize O 0 = 0 := by
    simpa using (quantizeScale O 0 W.H)
  simp only [ClockBoson.signal,measured,reading,joint,e,flow,zero_smul,NormedSpace.exp_zero,
    show quantize (average W.o (W.n*J)) 0 = 0 from z,smul_zero,zero_mul,mul_zero,sub_self,
    add_zero]
  rfl

theorem scaleInfo (f : Test ι) (J : ℕ) (v : Many (Option σ) (W.n*J)) (c : ℝ) :
    reading W (c • f) J v = c^2 * reading W f J v := by
  rw [reading,reading,quantizeScale,smul_comm (J:ℝ) c]
  let A := (J:ℝ) • quantize (average W.o (W.n*J)) f
  change 4 * (‖horizontal v (c • A v)‖ / Real.sqrt J)^2 =
    c^2 * (4 * (‖horizontal v (A v)‖ / Real.sqrt J)^2)
  rw [← Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    div_pow,mul_pow,sq_abs,div_pow]
  ring

end Gravity.ClockStatic
