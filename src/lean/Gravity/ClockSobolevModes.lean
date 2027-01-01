module
public import Gravity.ClockModeTests

/-! Bound the H¹ cost of every test by summing the squared paths of
the normalized test modes. On a singleton only the value contributes. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace Matrix FourierTransform
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P]

variable {κ : Type} [Fintype κ] {a b : ℝ} (W : Device σ ι P)

def paths (a b : ℝ) (p : κ → P) (i : κ × Bool) (t : ℝ) :=
  if i.2 then mode W (p i.1) t else if a = b then 0 else rate W (p i.1) t

omit [Fintype κ] in
theorem pathsContinuous (p : κ → P) (i : κ × Bool) (k : Phase σ) :
    ContinuousOn (fun t => paths W a b p i t k) (Icc a b) := by
  unfold paths
  split
  · exact (continuous_iff_continuousAt.mpr
      (fun t => (modeDerivative W (p i.1) k t).continuousAt)).continuousOn
  split
  · exact continuousOn_const
  exact (rateContinuous W _ _).continuousOn

theorem weightsBound (z : κ → ℂ) (r : κ → ℝ) (unit : ∑ i, r i^2 ≤ 1) :
    ‖∑ i, (r i:ℂ)*z i‖^2 ≤ ∑ i, ‖z i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |r i|) (fun i => ‖z i‖)).trans
  simp only [sq_abs]
  exact mul_le_of_le_one_left (by positivity) unit

def sumPath (p : κ → P) (r : κ → ℝ) (z : Phase σ → ℂ) (t : ℝ) :=
  ∑ i, (r i:ℂ)*project z (mode W (p i) t)

def sumRate (p : κ → P) (r : κ → ℝ) (z : Phase σ → ℂ) (t : ℝ) :=
  ∑ i, (r i:ℂ)*project z (rate W (p i) t)

theorem sumD (p : κ → P) (r : κ → ℝ) (z : Phase σ → ℂ) (t : ℝ) :
    HasDerivAt (sumPath W p r z) (sumRate W p r z t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (modeDerivative W (p i) k t)).const_mul _

theorem sumRateContinuous (p : κ → P) (r : κ → ℝ) (z : Phase σ → ℂ) :
    Continuous (sumRate W p r z) := by
  unfold sumRate project
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (rateContinuous W (p i) k)))

theorem batchCont (p : κ → P) (z : Phase σ → ℂ) :
    ContinuousOn (batch (paths W a b p) z) (Icc a b) := by
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (pathsContinuous W p i k))).norm.pow 2

theorem sumCost (hab : a ≤ b) (p : κ → P) (r : κ → ℝ) (unit : ∑ i, r i^2 ≤ 1)
    (z : Phase σ → ℂ) :
    ClockUniform.cost a b (sumPath W p r z) (sumRate W p r z) ≤
      ∫ t, batch (paths W a b p) z t ∂measure a b := by
  have val (t : ℝ) := weightsBound (fun k => project z (mode W (p k) t)) r unit
  unfold ClockUniform.cost measure
  by_cases e : a = b
  · subst b
    simpa [batch,Fintype.sum_prod_type,Fintype.sum_bool,paths,sumPath,project] using val a
  simp only [ite_eq_right e,intervalIntegral.integral_of_le hab]
  have time : Continuous (sumPath W p r z) :=
    continuous_iff_continuousAt.mpr fun t => (sumD W p r z t).continuousAt
  have h : Integrable (batch (paths W a b p) z) (volume.restrict (Ioc a b)) := by
    simpa only [measure,ite_eq_right e] using integrable (batchCont (a := a) (b := b) W p z)
  apply integral_mono _ h
  · intro t
    have der := weightsBound (fun k => project z (rate W (p k) t)) r unit
    simpa only [batch,Fintype.sum_prod_type,Fintype.sum_bool,paths,ite_true,Bool.false_eq_true,
      ite_false,ite_eq_right e,Finset.sum_add_distrib] using! add_le_add (val t) der
  exact (((time.norm.pow 2).add ((sumRateContinuous W p r z).norm.pow 2)).integrableOn_Icc
    (a := a) (b := b)).mono_set Ioc_subset_Icc_self

/-- Finite channels may span the symbols exactly, or control the row
functional uniformly before choosing the covariance. -/
def tested (p : κ → P) (a b : ℝ) := resolves W p ∨
  ∀ u ∈ W.K, ∀ z : Phase σ → ℂ, ∀ t ∈ Icc a b, ∃ r : κ → ℝ, (∑ k, r k ^ 2) ≤ 1 ∧
    ∃ s ∈ Icc a b, ‖probe W.o (W.F t u) W.n z‖ ≤ 2 * ‖sumPath W p r z s‖

theorem representation (hab : a ≤ b) {p : κ → P} (basis : tested W p a b) {d : Nodes a b}
    (eq : ∀ i j, exactOn d (gram (paths W a b p) i j)) :
    represents W (columns d (paths W a b p)) a b := by
  intro u hu z t ht
  have dom : ∃ r : κ → ℝ, (∑ k, r k ^ 2) ≤ 1 ∧ ∃ s ∈ Icc a b,
      ‖probe W.o (W.F t u) W.n z‖ ≤ 2 * ‖sumPath W p r z s‖ := by
    rcases basis with b₁ | b₂
    · obtain ⟨r,h,c,g⟩ := b₁ u hu
      refine ⟨r,h,t,ht,?_⟩
      rw [show probe W.o (W.F t u) W.n z = sumPath W p r z t from projectMode W c g t z]
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
    exact b₂ u hu z t ht
  obtain ⟨r,h,s,hs,k⟩ := dom
  refine ⟨s,hs,sumPath W p r z,sumRate W p r z,k,?_⟩
  exact ⟨fun t _ => sumD W p r z t,(sumRateContinuous W p r z).continuousOn,
    (sumCost W hab p r h z).trans_eq (budgetEq (pathsContinuous W p) eq z)⟩

end Gravity.ClockQuadratureTime
