module
public import Gravity.ClockModeTests

/-! The unit ball of square-summable real coefficients in the product
topology. A summable basis in the uniform norm gives a compact test set. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff

def ball (A : Type) : Set (A → ℝ) := {x | ∀ s : Finset A, ∑ i ∈ s, x i ^ 2 ≤ 1}

variable {A P : Type}

theorem bound (x : ↥(ball A)) (i : A) : |x.val i| ≤ 1 := by
  have b : x.val i ^ 2 ≤ 1 := by simpa using x.property {i}
  rw [abs_le]
  constructor <;> nlinarith

theorem compact (A : Type) : IsCompact (ball A) := by
  refine (isCompact_univ_pi (fun _ : A => isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset
    ?_ (fun x hx i _ => abs_le.mp (bound ⟨x,hx⟩ i))
  unfold ball
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const

instance (A : Type) : CompactSpace ↥(ball A) := isCompact_iff_compactSpace.mp (compact A)

def origin (A : Type) : ↥(ball A) := ⟨0,fun s => by simp⟩

variable [DecidableEq A]

def trim (s : Finset A) (x : ↥(ball A)) : ↥(ball A) :=
  ⟨fun i => if i ∈ s then x.val i else 0,fun t => by
    simpa only [Finset.sum_filter,ite_pow,show (0:ℝ)^2 = 0 by norm_num]
      using x.property (t.filter (· ∈ s))⟩

theorem dense : DenseRange (fun v : Finset A × ↥(ball A) => trim v.1 v.2) := by
  intro x
  have t : Tendsto (fun s => trim s x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset A)] with s hs
    simp [trim,Finset.singleton_subset_iff.mp hs]
  exact mem_closure_of_tendsto t (Eventually.of_forall fun s => ⟨(s,x),rfl⟩)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] (p : A → P)

def series (x : ↥(ball A)) := ∑' i, x.val i • p i

omit [DecidableEq A] in
theorem cont (hp : Summable fun i => ‖p i‖) : Continuous (series p) := by
  refine continuous_tsum (f := fun i (x : ↥(ball A)) => x.val i • p i)
    (fun i => ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const) hp (fun i x => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (bound x i)

omit [CompleteSpace P] in
theorem finite {s t : Finset A} (h : s ⊆ t) (x : ↥(ball A)) :
    series p (trim s x) = ∑ i : ↥t, (trim s x).val i • p i := by
  rw [series,tsum_eq_sum (s := t) (fun i hi => by simp [trim,mt (@h i) hi])]
  exact Finset.sum_subtype t (fun _ => Iff.rfl) _

end Gravity.ClockBall
