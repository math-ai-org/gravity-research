module
public import Gravity.ClockNorming
public import Gravity.ClockCoefficients
public import Gravity.ClockSobolevModes

/-! Assess every linear combination of the row gradients, uniformly
in the time and the two test functions. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open Matrix ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open ClockQuadratureTime

variable {σ ι A P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (W : Device σ ι P) (p : A → P) {a b : ℝ}

omit [NormedSpace ℝ P] [CompleteSpace P] in
theorem continuousProbe (z : Phase σ → ℂ) :
    Continuous (fun u : ℝ × P => probe W.o (W.F u.1 u.2) W.n z) := by
  have c (i : ι) : Continuous (fun u : ℝ × P => diff (W.F u.1 u.2) i) :=
    (SchwartzMap.evalCLM ℝ _ _ (axis i) ∘L SchwartzMap.fderivCLM ℝ _ _).continuous.comp W.regular
  unfold probe gradient
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_re.comp
    (((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Space ι) ℂ).continuous.comp (c i)).eval
      (continuous_const (y := point (centerPoint W.o))))).mul continuous_const

omit [NormedSpace ℝ P] [CompleteSpace P] in
theorem addProbe (F : Test ι) (z w : Phase σ → ℂ) :
    probe W.o F W.n (z+w) = probe W.o F W.n z + probe W.o F W.n w := by
  simp only [probe,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]

omit [NormedSpace ℝ P] [CompleteSpace P] in
theorem scaleProbe (F : Test ι) (c : ℝ) (z : Phase σ → ℂ) :
    probe W.o F W.n (c • z) = c • probe W.o F W.n z := by
  simp only [probe,Pi.smul_apply,Complex.real_smul,mul_assoc,← Finset.mul_sum,mul_div_assoc]

variable {X : Type} [TopologicalSpace X]

def functional (g : X → ℝ × P) (cg : Continuous g) :
    (Phase σ → ℂ) →ₗ[ℝ] C(X,ℂ) where
  toFun z := ⟨fun x => probe W.o (W.F (g x).1 (g x).2) W.n z,(continuousProbe W z).comp cg⟩
  map_add' z w := ContinuousMap.ext fun _ => addProbe W _ z w
  map_smul' c z := ContinuousMap.ext fun _ => scaleProbe W _ c z

variable [CompactSpace X] {Y : Type}

omit [NormedSpace ℝ P] [CompleteSpace P] in
theorem control (g : X → ℝ × P) (cg : Continuous g) (d : Y → X) (hd : DenseRange d) (y : Y) :
    ∃ s : Finset Y, ∀ z x, ∃ i ∈ s, ‖probe W.o (W.F (g x).1 (g x).2) W.n z‖ ≤
      2 * ‖probe W.o (W.F (g (d i)).1 (g (d i)).2) W.n z‖ :=
  norming (functional W g cg) d hd y

end Gravity.ClockBall
