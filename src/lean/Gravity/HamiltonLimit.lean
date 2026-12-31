module
public import Gravity.SpinContinuum

/-! Passing Hamilton's variational equation to the limit. The derivatives
of the approximating paths need not be known to converge. -/
noncomputable section
@[expose] public section
namespace Gravity.HamiltonLimit
open Set Filter Metric SpinRealization SpinChart
open scoped Topology

theorem limitDerivative {T : Slab} {t b : ℝ} (ht : t ∈ T.core)
    {F G : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (pointwise : ∀ s, s ∈ T.core → Tendsto (fun m => F m s) atTop (𝓝 (f s)))
    (ode : ∀ᶠ m in atTop, ∀ s, s ∈ T.core → HasDerivAt (F m) (G m s) s)
    (joint : Tendsto (fun z : ℕ × ℝ => G z.1 z.2) (atTop ×ˢ 𝓝 t) (𝓝 b)) :
    HasDerivAt f b t := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨p, hp, q, hq, close⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp joint (ε/2) (half_pos hε))
  have nbh := hq.and (isOpen_Ioo.eventually_mem ht)
  obtain ⟨r, hr, mem⟩ := Metric.eventually_nhds_iff.mp nbh
  refine ⟨r, hr, ?_⟩
  intro y hy dist
  have ne : y ≠ t := hy
  have le : ‖(f y - y*b) - (f t - t*b)‖ ≤ ε/2 * ‖y-t‖ := by
    have hlim := (((pointwise y (mem dist).2).sub_const (y*b)).sub
      ((pointwise t ht).sub_const (t*b))).norm
    apply le_of_tendsto hlim
    filter_upwards [hp, ode] with m hm h
    apply (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => F m s - s*b) (f' := fun s => G m s - b) _ _
      (mem_ball_self hr) dist
    · intro s hs
      simpa only [one_mul] using! ((h s (mem hs).2).sub
        ((hasDerivAt_id' s).mul_const b)).hasDerivWithinAt
    · intro s hs
      rw [← dist_eq_norm]
      exact (close hm (mem hs).1).le
  have hn := sub_ne_zero.mpr ne
  rw [dist_eq_norm, slope_def_field,
    show (f y-f t)/(y-t)-b = ((f y-y*b)-(f t-t*b))/(y-t) by field_simp; ring, norm_div]
  exact lt_of_le_of_lt ((div_le_iff₀ (norm_pos_iff.mpr hn)).mpr le) (half_lt_self hε)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem evaluation {α : Type} {l : Filter α} {A : α → E →L[ℝ] ℝ} {z : α → E}
    {a : E →L[ℝ] ℝ} {v : E} (ha : Tendsto A l (𝓝 a)) (hv : Tendsto z l (𝓝 v)) :
    Tendsto (fun i => A i (z i)) l (𝓝 (a v)) := by
  have h : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.continuousAt.tendsto.comp (ha.prodMk_nhds hv)

/-- The filtered Hamiltonian is H composed with the filtered inclusion.
Approximation of a test direction is needed for both inclusions. -/
theorem pass {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    [∀ m, Fintype (σ m)] {n : ℕ → ℕ}
    (C : ∀ m, Chart (X m) (σ m) (n m)) (K : ∀ m, Set (X m))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ)
    (embed filtered : ∀ m, X m →L[ℝ] E)
    (form : ∀ m v w, (C m).form v w = B (embed m v) (embed m w))
    (Z : ∀ m, ℝ → X m) (U : ℝ → E) {T : Slab} {t : ℝ} (ht : t ∈ T.core)
    (finite : ∀ᶠ m in atTop,
      Trajectory (C m) (K m) (H ∘ filtered m) (Z m) T ∧
        ∀ s, s ∈ T.core → DifferentiableAt ℝ H (filtered m (Z m s)))
    (limit : ∀ s, s ∈ T.core → Tendsto (fun m => embed m (Z m s)) atTop (𝓝 (U s)))
    (joint : Tendsto (fun p : ℕ × ℝ => filtered p.1 (Z p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (U t)))
    (reg : ContDiffAt ℝ 1 H (U t)) (w : E) (Y : ∀ m, X m)
    (ey : Tendsto (fun m => embed m (Y m)) atTop (𝓝 w))
    (fy : Tendsto (fun m => filtered m (Y m)) atTop (𝓝 w)) :
    HasDerivAt (fun s => B (U s) w) (fderiv ℝ H (U t) w) t := by
  let F := fun m s => B (embed m (Z m s)) (embed m (Y m))
  let G := fun m s => fderiv ℝ H (filtered m (Z m s)) (filtered m (Y m))
  apply limitDerivative (F := F) (G := G) ht
  · intro s hs
    exact evaluation (B.continuous.continuousAt.tendsto.comp (limit s hs)) ey
  · filter_upwards [finite] with m h
    intro s hs
    obtain ⟨_, v, dz, ham⟩ := h.1 s (Ioo_subset_Icc_self hs)
    have dH := (h.2 s hs).hasFDerivAt.comp (Z m s) (filtered m).hasFDerivAt
    have e := ham (Y m)
    rw [form, dH.fderiv] at e
    exact ((B.flip (embed m (Y m))).hasFDerivAt.comp_hasDerivAt s
      ((embed m).hasFDerivAt.comp_hasDerivAt s dz)).congr_deriv e
  · have h := (reg.continuousAt_fderiv one_ne_zero).tendsto.comp joint
    exact evaluation h (fy.comp tendsto_fst)

/-- Uniform convergence of the unfiltered states implies joint
convergence of the filtered states for contractive strongly convergent
filters. No derivative convergence is used. -/
theorem jointLimit {P : ℕ → E →L[ℝ] E} {T : Slab} {t : ℝ} (ht : t ∈ T.core)
    (op : ∀ m, ‖P m‖ ≤ 1) (approx : ∀ v, Tendsto (fun m => P m v) atTop (𝓝 v))
    {A : ℕ → ℝ → E} {U : ℝ → E} (cont : ContinuousAt U t)
    (uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ s, s ∈ T.closed → ‖A m s - U s‖ < ε) :
    Tendsto (fun z : ℕ × ℝ => P z.1 (A z.1 z.2)) (atTop ×ˢ 𝓝 t) (𝓝 (U t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have pos : 0 < ε/3 := by positivity
  filter_upwards [tendsto_fst.eventually (uniform _ pos),
    tendsto_fst.eventually (Metric.tendsto_nhds.mp (approx (U t)) _ pos),
    tendsto_snd.eventually (Metric.tendsto_nhds.mp cont.tendsto _ pos),
    tendsto_snd.eventually (isOpen_Ioo.eventually_mem ht)]
    with z diff err near inside
  refine (dist_triangle _ (P z.1 (U t)) _).trans_lt ?_
  have h := dist_triangle (A z.1 z.2) (U z.2) (U t)
  rw [dist_eq_norm, ← map_sub]
  have bound := (P z.1).le_of_opNorm_le (op z.1) (A z.1 z.2 - U t)
  rw [one_mul] at bound
  rw [dist_eq_norm, dist_eq_norm (A z.1 z.2)] at h
  linarith [diff z.2 (Ioo_subset_Icc_self inside)]

theorem tests {P : ℕ → E →L[ℝ] E}
    (op : ∀ m, ‖P m‖ ≤ 1) (approx : ∀ v, Tendsto (fun m => P m v) atTop (𝓝 v))
    {Y : ℕ → E} {w : E} (h : Tendsto Y atTop (𝓝 w)) :
    Tendsto (fun m => P m (Y m)) atTop (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε),
    Metric.tendsto_nhds.mp (approx w) _ (half_pos hε)] with m a b
  refine (dist_triangle _ (P m w) _).trans_lt ?_
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at a
  have bound := (P m).le_of_opNorm_le (op m) (Y m - w)
  linarith

theorem hamilton {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    [∀ m, Fintype (σ m)] {n : ℕ → ℕ}
    {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (C : ∀ m, Chart (X m) (σ m) (n m)) (K : ∀ m, Set (X m))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ)
    (embed : ∀ m, X m →L[ℝ] E) (P : ℕ → E →L[ℝ] E)
    (form : ∀ m v w, (C m).form v w = B (embed m v) (embed m w))
    (Z : ∀ m, ℝ → X m) (U : ℝ → E) {T : Slab} {t : ℝ} (ht : t ∈ T.core)
    (finite : ∀ᶠ m in atTop,
      Trajectory (C m) (K m) (H ∘ (P m).comp (embed m)) (Z m) T ∧
        ∀ s, s ∈ T.core → DifferentiableAt ℝ H (P m (embed m (Z m s))))
    (op : ∀ m, ‖P m‖ ≤ 1) (approx : ∀ v, Tendsto (fun m => P m v) atTop (𝓝 v))
    (dense : ∀ w, ∃ Y : ∀ m, X m, Tendsto (fun m => embed m (Y m)) atTop (𝓝 w))
    {A R : ℕ → ℝ → SpatialEnergy.Op E} {W : ℕ → ℝ → E} {δ : ℕ → ℝ}
    {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (small : Tendsto δ atTop (𝓝 0))
    (flow : ∀ᶠ m : ℕ in atTop,
      let e := fun s => embed m (Z m s) - U s
      0 ≤ δ m ∧ SpatialEnergy.energy (A m 0) (e 0) ≤ (δ m)^2 ∧
      ∀ s, s ∈ T.closed → HasDerivAt e (W m s) s ∧ HasDerivAt (A m) (R m s) s ∧
        Nonempty (SpatialEnergy.Witness ι Ω μ (P m) (A m s) (R m s) (e s) (W m s) b c d m (δ m)))
    (reg : ContDiffAt ℝ 1 H (U t)) {v : E} (du : HasDerivAt U v t) (w : E) :
    B v w = fderiv ℝ H (U t) w := by
  let k := Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι b c d + 1)*T.radius))
  have lim : Tendsto (fun m => δ m * k) atTop (𝓝 0) := by simpa using small.mul_const k
  have uniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m : ℕ in atTop, ∀ s, s ∈ T.closed → ‖embed m (Z m s) - U s‖ < ε := by
    filter_upwards [eventually_gt_atTop 0, flow, lim.eventually (gt_mem_nhds hε)] with m hm data e
    obtain ⟨hδ, init, eq⟩ := data
    intro s hs
    exact (SpatialEnergy.uniformWitness (by exact_mod_cast hm : (0:ℝ) < m) hb hc hd hδ init
      (fun r h => (eq r h).1) (fun r h => (eq r h).2.1)
      (fun r h => Classical.choice (eq r h).2.2) s hs).trans_lt e
  obtain ⟨Y, ey⟩ := dense w
  have joint := jointLimit (A := fun m s => embed m (Z m s)) ht op approx du.continuousAt uniform
  have point (s : ℝ) (hs : s ∈ T.core) : Tendsto (fun m => embed m (Z m s)) atTop (𝓝 (U s)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform ε hε] with m e
    exact (dist_eq_norm _ _).trans_lt (e s (Ioo_subset_Icc_self hs))
  have eq := pass C K B H embed (fun m => (P m).comp (embed m)) form Z U ht
    finite point joint reg w Y ey (tests op approx ey)
  exact ((B.flip w).hasFDerivAt.comp_hasDerivAt t du).unique eq

end Gravity.HamiltonLimit
