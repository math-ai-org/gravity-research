module
public import Gravity.ClockPathDerivative

/-! A finite list of filtered test modes for the two independent
readouts. The joint symbol and its evolution inherit linearity from C,G. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace Matrix FourierTransform
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P]

open Complex
variable {κ : Type} [Fintype κ] (W : Device σ ι P)

def resolves (p : κ → P) :=
  ∀ u ∈ W.K, ∃ r : κ → ℝ, (∑ k, r k ^ 2) ≤ 1 ∧
    W.C u = ∑ k, r k • W.C (p k) ∧ W.G u = ∑ k, r k • W.G (p k)

theorem diffSum (r : κ → ℝ) (F : κ → Test ι) (i : ι) (x : Space ι) :
    diff (∑ k, r k • F k) i x = ∑ k, r k • diff (F k) i x := by
  let L : Test ι →L[ℝ] Test ι :=
    SchwartzMap.evalCLM ℝ _ _ (axis i) ∘L SchwartzMap.fderivCLM ℝ _ _
  have h (f : Test ι) : diff f i = L f := rfl
  simp only [h,map_sum,map_smul,sum_apply,smul_apply]

theorem linearVelocity (r : κ → ℝ) (F : κ → Test ι)
    (re : ∀ k z, conj (F k z) = F k z) (f : Test ι) (real : ∀ z, conj (f z) = f z)
    (eq : f = ∑ k, r k • F k) (c : ι → ι → ι → ℝ) (x : Space ι) :
    velocity c f x = ∑ k, r k • velocity c (F k) x := by
  ext a
  change velocity c f x a = EuclideanSpace.proj a _
  apply Complex.ofReal_injective
  rw [velocityApply c f real,map_sum,Complex.ofReal_sum,eq]
  simp only [diffSum,PiLp.smul_apply,smul_eq_mul,show ∀ y : Space ι, EuclideanSpace.proj a y = y a from fun _ => rfl,
    Complex.ofReal_mul,velocityApply c _ (re _),Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm,← Complex.coe_smul,smul_eq_mul]

theorem combination {p : κ → P} {r : κ → ℝ} {u : P}
    (C : W.C u = ∑ k, r k • W.C (p k)) (G : W.G u = ∑ k, r k • W.G (p k)) (t : ℝ) :
    W.F t u = ∑ k, r k • W.F t (p k) := by
  ext x
  simp only [sum_apply,smul_apply,W.pull,jointSymbol,add_apply,
    principalApply _ _ (W.realG _),smul_add,Finset.sum_add_distrib]
  rw [C,linearVelocity r _ (fun k => W.realG (p k)) _ (W.realG u) G]
  simp only [sum_apply,smul_apply,map_sum,map_smul]

theorem modes {p : κ → P} {r : κ → ℝ} {u : P}
    (C : W.C u = ∑ k, r k • W.C (p k)) (G : W.G u = ∑ k, r k • W.G (p k)) (t : ℝ)
    (j : Phase σ) : mode W u t j = ∑ k, r k * mode W (p k) t j := by
  simp only [mode,gradient,ClockPackets.slope,combination W C G,diffSum,Complex.re_sum,
    Complex.smul_re,smul_eq_mul,Finset.sum_mul,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem projectMode {p : κ → P} {r : κ → ℝ} {u : P}
    (C : W.C u = ∑ k, r k • W.C (p k)) (G : W.G u = ∑ k, r k • W.G (p k)) (t : ℝ)
    (z : Phase σ → ℂ) :
    probe W.o (W.F t u) W.n z = ∑ k, (r k : ℂ) * project z (mode W (p k) t) := by
  rw [probeMode]
  simp only [project,modes W C G,ofReal_sum,ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Gravity.ClockQuadratureTime
