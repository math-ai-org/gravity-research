module
public import Gravity.ClockDegreeSection

/-! From configuration readings to uniqueness on a connected analytic
momentum domain. The scalar slope is a nonzero projection of the field
jet, not a condition that the scalar gradient never vanish. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H G : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}
variable {Ω : Set B}

theorem extendSlope {π : B →L[ℝ] (I → ℝ)} (nz : π ≠ 0)
    (op : IsOpen Ω) {f : B → ℝ} {z : B} (hz : z ∈ Ω)
    (c : ContinuousAt f z) (away : ∀ y ∈ Ω, π y ≠ 0 → f y = 0) :
    f z = 0 := by
  by_cases h : π z = 0
  · obtain ⟨v,hv⟩ : ∃ v, π v ≠ 0 := by
      by_contra! no
      exact nz (ContinuousLinearMap.ext fun y => no y)
    have t : Tendsto (fun s : ℝ => z + s • v) (𝓝[>] 0) (𝓝 z) := by
      have e : Continuous (fun s : ℝ => z + s • v) := by fun_prop
      simpa using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have e : (fun s : ℝ => f (z + s • v)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [t.eventually (op.eventually_mem hz),self_mem_nhdsWithin]
        with s hs pos
      apply away _ hs
      simp only [map_add,map_smul,h,zero_add]
      exact smul_ne_zero (show 0 < s from pos).ne' hv
    exact tendsto_nhds_unique (c.tendsto.comp t) (tendsto_const_nhds.congr' e.symm)
  exact away z hz h

def common (Ω : Set B) (π : B →L[ℝ] (I → ℝ)) (H G : B → X → ℝ) :=
  ∀ z ∈ Ω, ∃ q : SectionData B, q.b q.origin = z ∧ (∀ x, q.b x ∈ Ω) ∧
    (π z ≠ 0 → ∃ i, q.g.u q.origin i ≠ 0) ∧ q.reads H ∧ q.reads G

variable [FiniteDimensional ℝ B] {π : B →L[ℝ] (I → ℝ)}

theorem coefficientRigidity (op : IsOpen Ω) (nz : π ≠ 0) (patches : common Ω π H G)
    (same : ∀ z ∈ Ω, H z 0 = G z 0) :
    ∀ k, ∀ z ∈ Ω, ∀ v, slice (difference H G) k (z,v) = 0 := by
  have reg (z) (hz : z ∈ Ω) : Regular H z ∧ Regular G z := by
    obtain ⟨q,e,_,_,h,g⟩ := patches z hz
    rw [← e]
    exact ⟨q.regular h _,q.regular g _⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hz v
    obtain ⟨a,d⟩ := reg z hz
    cases k with
    | zero => exact coefficientZero a d (same z hz) v
    | succ k =>
      apply extendSlope nz op (f := fun y => slice (difference H G) (k+1) (y,v)) hz
        ((regularDifference a d v (k+1)).continuousAt.comp (f := fun y : B => (y,v))
          (continuousAt_id.prodMk_nhds continuousAt_const))
      intro y hy gy
      obtain ⟨q,e,r,t,h,g⟩ := patches y hy
      rw [← e]
      exact q.vanishes h g op r (t gy) k ih v

theorem determinedByRest (op : IsOpen Ω) (nz : π ≠ 0) (patches : common Ω π H G)
    (same : ∀ z ∈ Ω, H z 0 = G z 0)
    {z : B} (hz : z ∈ Ω) {U : Set X} (con : IsPreconnected U) (zero : 0 ∈ U)
    (ha : AnalyticOnNhd ℝ (H z) U) (ga : AnalyticOnNhd ℝ (G z) U) :
    EqOn (H z) (G z) U := by
  obtain ⟨q,e,_,_,h,g⟩ := patches z hz
  have a : Regular H z := e ▸ q.regular h q.origin
  have d : Regular G z := e ▸ q.regular g q.origin
  exact equality a d con zero ha ga fun k => coefficientRigidity op nz patches same k z hz

end Gravity.ClockRecursion
