module
public import Gravity.ClockJointLimit
public import Gravity.SpinDynamics

/-! Decode observables on the very state used for joint suppression. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P] (W : Device σ ι P)

def path (t : ℝ) := W.X t (point (centerPoint W.o))

theorem moves (t : ℝ) :
    HasDerivAt (path W) (velocity (scaled W.n W.c) W.H (path W t)) t := by
  have d0 : HasDerivAt (fun r => W.X r (path W t)) (velocity (scaled W.n W.c) W.H (path W t))
      (t-t) := by rw [sub_self]; exact W.velocityAtZero _
  have d := d0.scomp (h := fun r => r-t) t ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,path,← W.group,sub_add_cancel,one_smul] using! d

theorem coordinates (t : ℝ) (i : ι) :
    HasDerivAt (fun r => path W r i)
      (field W.H (scaled W.n W.c) (fun j => path W t j) i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (moves W t)

def evolved (u : Family σ) (J : ℕ) (t : ℝ) :=
  flow (generator (average W.o (W.n * J)) W.H J) t (u (W.n * J))

def deviation (u : Family σ) (J : ℕ) (t : ℝ) :=
  ‖err (average W.o (W.n * J)) (fun i => path W t i) (evolved W u J t)‖

theorem propagate {u : Family σ} (hu : prepared W u) (T : Slab)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop, ∀ t ∈ T.closed, deviation W u J t < ε := by
  have c : Continuous (path W) := continuous_iff_continuousAt.mpr
    fun t => (moves W t).continuousAt
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := T.closed) c.continuousOn
  let L := max A (∑ i, ‖W.o i‖)
  have hl : 0 ≤ L := le_max_of_le_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have op (i : ι) : ‖W.o i‖ ≤ L := le_max_of_le_right (Finset.single_le_sum
    (fun j _ => norm_nonneg (W.o j)) (Finset.mem_univ i))
  have bd (t : ℝ) (ht : t ∈ T.closed) (i : ι) : |path W t i| ≤ L :=
    le_max_of_le_left ((PiLp.norm_apply_le (path W t) i).trans (ha t ht))
  have lim := hu.2.mul_const (Real.exp (driftCost W.H (scaled W.n W.c) L * T.radius))
  rw [zero_mul] at lim
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds he)] with J hj h t ht
  have bound := SpinDynamics.comparison (SpinRows.hermitian W.self (W.n*J))
    (averageLaw W.law W.positive hj) W.H W.realH (u (W.n*J)) hl
    (fun i => (SpinRows.uniform W.o (Nat.mul_pos W.positive hj) i).trans (op i))
    (fun r i => path W r i) bd (fun s _ => coordinates W s) t ht
  rw [show path W 0 = point (centerPoint W.o) from W.start _] at bound
  exact bound.trans_lt h

def residual (u : Family σ) (J : ℕ) (g : Test ι) (t : ℝ) :=
  ‖quantize (average W.o (W.n * J)) g (evolved W u J t) -
    g (path W t) • evolved W u J t‖

theorem read {u : Family σ} (hu : prepared W u) (T : Slab) (g : Test ι)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop, ∀ t ∈ T.closed, residual W u J g t < ε := by
  have pos := readNonneg g
  filter_upwards [propagate W hu T (div_pos he (show 0 < readCost g+1 by positivity))]
    with J hj t ht
  have d := (lt_div_iff₀' (show 0 < readCost g+1 by positivity)).mp (hj t ht)
  have e : residual W u J g t ≤ readCost g * deviation W u J t :=
    readout (SpinRows.hermitian W.self _) g _ _
  have n : 0 ≤ deviation W u J t := norm_nonneg _
  linarith

end Gravity.ClockDecode
