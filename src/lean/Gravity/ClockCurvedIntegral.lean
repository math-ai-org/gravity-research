module
public import Gravity.ClockCurvedEuler
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate a compactly smeared density. Only a neighbourhood
of the base variation over the support of the lapse is needed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

theorem smearDerivative {s : ℝ} {N : Patch → ℝ} (n : smooth N) (c : HasCompactSupport N)
    (F : ℝ × Patch → ℝ)
    (reg : ∀ z ∈ tsupport N, ContDiffAt ℝ 1 F (s,z))
    (D : Patch → ℝ)
    (d : ∀ z ∈ tsupport N, HasDerivAt (fun t => F (t,z)) (D z) s) :
    Integrable (fun z => N z * D z) ∧
    HasDerivAt (fun t => ∫ z, N z * F (t,z)) (∫ z, N z * D z) s := by
  let K := tsupport N
  have compact : IsCompact K := c
  have near := compact.eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t z => ContDiffAt ℝ 1 F (t,z))
    (fun z hz => (reg z hz).eventually (by simp))
  obtain ⟨r,hr,safe⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  let V := fun p : ℝ × Patch => fderiv ℝ F p ((1:ℝ),0)
  have dv (t : ℝ) (ht : t ∈ Metric.closedBall s r) (z : Patch) (hz : z ∈ K) :
      ContinuousAt V (t,z) :=
    ((safe ht z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have bound := (isCompact_closedBall s r).prod compact
  obtain ⟨B,hb⟩ := bound.exists_bound_of_continuousOn
    (f := fun p => N p.2 * V p) (fun p hp =>
      ((n.continuous.continuousAt.comp continuousAt_snd).mul
        (dv p.1 hp.1 p.2 hp.2)).continuousWithinAt)
  have int : Integrable (K.indicator (fun _ => B)) :=
    (integrableOn_const (s := K) compact.measure_lt_top.ne).integrable_indicator compact.measurableSet
  have continuous (f : Patch → ℝ) (h : ∀ z ∈ K, ContinuousAt f z) :
      Continuous (fun z => N z * f z) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ K
    · exact n.continuous.continuousAt.mul (h z hz)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hz] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  have cg (t : ℝ) (ht : t ∈ Metric.closedBall s r) :
      Continuous (fun z => N z * F (t,z)) :=
    continuous _ fun z hz => (safe ht z hz).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have cv : Continuous (fun z => N z * V (s,z)) :=
    continuous _ fun z hz => (dv _ (Metric.mem_closedBall_self hr.le) _ hz).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have der (z : Patch) (t : ℝ) (ht : t ∈ Metric.closedBall s r) :
      HasDerivAt (fun s => N z * F (s,z)) (N z * V (t,z)) t := by
    by_cases hz : z ∈ K
    · exact (((safe ht z hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).const_mul _
    simp [image_eq_zero_of_notMem_tsupport hz]
    exact hasDerivAt_const t 0
  have eq : (fun z => N z * D z) = fun z => N z * V (s,z) :=
    funext fun z => by
      by_cases hz : z ∈ K
      · exact ((d z hz).const_mul (N z)).unique (der z s (Metric.mem_closedBall_self hr.le))
      simp [image_eq_zero_of_notMem_tsupport hz]
  rw [eq]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds s hr)
    ((eventually_mem_set.mpr (Metric.closedBall_mem_nhds s hr)).mono
      fun t ht => (cg t ht).aestronglyMeasurable)
    ((cg _ (Metric.mem_closedBall_self hr.le)).integrable_of_hasCompactSupport c.mul_right)
    cv.aestronglyMeasurable ?_ int (ae_of_all _ der)
  filter_upwards with z t ht
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    exact hb (t,z) ⟨ht,hz⟩
  rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport hz,zero_mul,norm_zero]

end Gravity.ClockKinetic.Jet
