module
public import Gravity.ClockReadingChart

/-! A small ball in momentum space suffices for comparison. There
is no assumption that the momentum domain is star-shaped. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}

namespace Chart
variable {c : Chart B} (d : c.Reads J H O) (hx : x ∈ O)

theorem interior {v : X} (h : v ∈ c.fiber x) :
    ∃ T ∈ 𝓝 (0:ℝ), ∃ V ∈ 𝓝 x, ∃ K ∈ 𝓝 v, Convex ℝ K ∧
      ∀ t ∈ T, ∀ y ∈ V, ∀ w ∈ K, (c.b t y,w) ∈ c.W := by
  have o := (c.continuous.comp (continuous_fst (Y := X))).prodMk continuous_snd
  obtain ⟨U,m,W,n,a⟩ := mem_nhds_prod_iff.mp
    (o.continuousAt (x := ((0,x),v)) (c.opened.mem_nhds h))
  obtain ⟨T,b,V,l,k⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨s,pos,e⟩ := Metric.mem_nhds_iff.mp n
  exact ⟨T,b,V,l,Metric.ball v s,Metric.ball_mem_nhds _ pos,convex_ball _ _,
    fun t u y r w z => a (a := ((t,y),w)) ⟨k ⟨u,r⟩,e z⟩⟩

include d hx in
theorem segment {v : X} (h : v ∈ c.fiber x) :
    ∃ K ∈ 𝓝 v, ∀ P Q : Patch → X, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
      P x ∈ K → Q x ∈ K → c.agree J H x P Q := by
  obtain ⟨T,m,V,n,K,l,k,a⟩ := interior h
  obtain ⟨r,pos,e⟩ := Metric.mem_nhds_iff.mp l
  refine ⟨Metric.ball v r,Metric.ball_mem_nhds _ pos,?_⟩
  intro F G f g i j
  let U := ((V ∩ O) ∩ F ⁻¹' Metric.ball v r) ∩ G ⁻¹' Metric.ball v r
  have u : U ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem n (d.openSet.mem_nhds hx))
      (f.continuous.continuousAt (Metric.isOpen_ball.mem_nhds i)))
        (g.continuous.continuousAt (Metric.isOpen_ball.mem_nhds j))
  refine ⟨U,u,?_⟩
  filter_upwards [d.configuration,m] with t law ht
  intro N M N' M'
  let D := G-F
  let A := fun s : ℝ => c.defect J H t N M (F+s • D)
  have p : ContDiff ℝ ∞ D := g.sub f
  have z (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt A 0 s := by
    have b : ∀ y ∈ U, (c.b t y,(F+s • D) y) ∈ c.W := by
      intro y hy
      apply a _ ht _ hy.1.1.1
      have w := k (e (show F y ∈ Metric.ball v r from hy.1.2))
        (e (show G y ∈ Metric.ball v r from hy.2)) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      rw [show (F+s • D) y = (1-s) • F y + s • G y from by
        change F y + s • (G y - F y) = _
        module]
      exact w
    have m' := law U (fun _ z => z.1.1.2) N M N' M' _ D (f.add (contDiff_const.smul p)) p b
    have l' := m'.comp_of_eq s ((hasDerivAt_id' s).sub_const s) (by simp)
    have h' (b : ℝ) : F + s • D + (b-s) • D = F + b • D := by module
    change HasDerivAt (fun b : ℝ => c.defect J H t N M (F+s • D + (b-s) • D)) (0*1) s at l'
    simpa only [A,h',zero_mul] using l'
  have eq : A 0 = A 1 := by
    refine (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s l => (z s l).differentiableAt.differentiableWithinAt) ?_ (by simp) (by simp)
    intro s l
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ l) (z s l).differentiableAt,
      (z s l).hasFDerivAt.fderiv]
    simp
  simpa [A,D] using eq

end Chart

end Reading
end Gravity.ClockRecursion
