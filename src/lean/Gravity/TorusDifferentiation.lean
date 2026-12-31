module
public import Gravity.TorusLocal
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Two variations under the integral. Compactness gives a common
parameter interval for the whole image of the unvaried field. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDifferentiation
open MeasureTheory Filter Set TorusParseval
open scoped Topology ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure volume48 :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure Torus))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nearby {f : E → ℝ} {X : Type} [TopologicalSpace X] {g : X → Torus → E} {x : X}
    (c : Continuous (Function.uncurry g)) (h : ∀ z, ContDiffAt ℝ 1 f (g x z)) :
    ∀ᶠ y in 𝓝 x, ∀ z, ContDiffAt ℝ 1 f (g y z) := by
  have e := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y z => ContDiffAt ℝ 1 f (g y z)) (fun z _ =>
      (show Tendsto (Function.uncurry g) (𝓝 (x,z)) (𝓝 (g x z)) from c.continuousAt).eventually
        ((h z).eventually (by simp)))
  exact e.mono fun _ hy z => hy z (mem_univ _)

theorem line {f : E → ℝ} (a b : C(Torus,E)) (h : ∀ z, ContDiffAt ℝ 1 f (a z)) :
    HasDerivAt (fun r : ℝ => ∫ z, f (a z + r • b z) ∂volume48)
      (∫ z, fderiv ℝ f (a z) (b z) ∂volume48) 0 := by
  let u := fun r : ℝ => fun z => a z + r • b z
  let g := fun r : ℝ => fun z => f (u r z)
  let v := fun r : ℝ => fun z => fderiv ℝ f (u r z) (b z)
  have cu : Continuous (Function.uncurry u) := by unfold u Function.uncurry; fun_prop
  have ha (z : Torus) : ContDiffAt ℝ 1 f (u 0 z) := by simpa [u] using h z
  have near := nearby cu ha
  obtain ⟨δ,hδ,safe⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  let K := Metric.closedBall (0:ℝ) δ ×ˢ (univ : Set Torus)
  have compact : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have dv (p : ℝ × Torus) (hp : p ∈ K) : ContinuousAt (Function.uncurry v) p := by
    have e := (safe hp.1 p.2).continuousAt_fderiv (by simp)
    exact (e.comp (f := Function.uncurry u) cu.continuousAt).clm_apply
      (b.continuous.comp continuous_snd).continuousAt
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn (f := Function.uncurry v)
    (fun p hp => (dv p hp).continuousWithinAt)
  have cg (r : ℝ) (hr : ∀ z, ContDiffAt ℝ 1 f (u r z)) : Continuous (g r) := by
    have c : Continuous (u r) := by unfold u; fun_prop
    exact continuous_iff_continuousAt.mpr fun z => (hr z).continuousAt.comp c.continuousAt
  have cv : Continuous (v 0) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (dv (0,z) ⟨Metric.mem_closedBall_self hδ.le,mem_univ _⟩).comp
      (f := fun z => ((0:ℝ),z)) (by fun_prop)
  have der (z : Torus) (r : ℝ) (hr : r ∈ Metric.closedBall 0 δ) :
      HasDerivAt (fun t => g t z) (v r z) r := by
    have d : HasDerivAt (fun t => u t z) (b z) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (b z)).const_add (a z)
    exact ((safe hr z).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r d
  have result := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := v) (bound := fun _ => M) (μ := volume48)
    (Metric.closedBall_mem_nhds (0:ℝ) hδ)
    (near.mono fun r hr => (cg r hr).aestronglyMeasurable)
    ((cg 0 ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    cv.aestronglyMeasurable (ae_of_all _ fun z r hr => hM (r,z) ⟨hr,mem_univ _⟩)
    (integrable_const _) (ae_of_all _ der)).2
  have hz : v 0 = fun z => fderiv ℝ f (a z) (b z) := by simp [v,u]
  rw [hz] at result
  exact result


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : X →L[ℝ] C(Torus,E)} {f : E → ℝ} {F : X → ℝ} {x : X}

theorem derivative (df : ∀ z, ContDiffAt ℝ 1 f (S x z))
    (dF : DifferentiableAt ℝ F x)
    (law : ∀ᶠ y in 𝓝 x, F y = ∫ z, f (S y z) ∂volume48) (u : X) :
    fderiv ℝ F x u = ∫ z, fderiv ℝ f (S x z) (S u z) ∂volume48 := by
  have path : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have a : HasDerivAt (fun t : ℝ => F (x + t • u)) (fderiv ℝ F x u) 0 := by
    have h : HasFDerivAt F (fderiv ℝ F x) (x + (0:ℝ) • u) := by simp [dF.hasFDerivAt]
    exact h.comp_hasDerivAt 0 path
  have c : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using path.continuousAt.tendsto
  refine a.unique ((line (S x) (S u) df).congr_of_eventuallyEq ?_)
  filter_upwards [c.eventually law] with t ht
  simpa only [map_add,map_smul,add_apply,smul_apply] using ht


def evaluate (f : E → ℝ) (p : E × E) := fderiv ℝ f p.1 p.2

theorem firstTest {a : E} (df : ContDiffAt ℝ 2 f a) (b : E) :
    ContDiffAt ℝ 1 (evaluate f) (a,b) := by
  have c : ContDiffAt ℝ 1 (fderiv ℝ f) a := df.fderiv_right (by norm_num)
  exact (c.comp (a,b) contDiffAt_fst).clm_apply contDiffAt_snd

theorem secondTest {a : E} (df : ContDiffAt ℝ 2 f a) (b u : E) :
    fderiv ℝ (evaluate f) (a,b) (u,0) = fderiv ℝ (fderiv ℝ f) a u b := by
  have c : ContDiffAt ℝ 1 (fderiv ℝ f) a := df.fderiv_right (by norm_num)
  have h := ((c.differentiableAt one_ne_zero).hasFDerivAt.comp (a,b)
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).clm_apply
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have e := DFunLike.congr_fun h.fderiv (u,(0:E))
  change fderiv ℝ (evaluate f) (a,b) (u,0) = fderiv ℝ f a 0 +
    fderiv ℝ (fderiv ℝ f) a u b at e
  rwa [map_zero,zero_add] at e

theorem second (df : ∀ z, ContDiffAt ℝ 2 f (S x z))
    (dF : ContDiffAt ℝ 2 F x)
    (law : ∀ᶠ y in 𝓝 x, F y = ∫ z, f (S y z) ∂volume48) (u v : X) :
    fderiv ℝ (fderiv ℝ F) x u v =
      ∫ z, fderiv ℝ (fderiv ℝ f) (S x z) (S u z) (S v z) ∂volume48 := by
  let a : C(Torus,E × E) := ⟨fun z => (S x z,S v z),by fun_prop⟩
  let b : C(Torus,E × E) := ⟨fun z => (S u z,0),by fun_prop⟩
  have h := line (f := evaluate f) a b (fun z => firstTest (df z) _)
  have val : (fun z => fderiv ℝ (evaluate f) (a z) (b z)) =
      fun z => fderiv ℝ (fderiv ℝ f) (S x z) (S u z) (S v z) :=
    funext fun z => secondTest (df z) _ _
  rw [val] at h
  have path : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hF : ContDiffAt ℝ 1 (fderiv ℝ F) x := dF.fderiv_right (by norm_num)
  have dh : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (x + (0:ℝ) • u) := by
    simpa using (hF.differentiableAt one_ne_zero).hasFDerivAt
  have lhs := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (dh.comp_hasDerivAt 0 path)
  have n := nearby (g := fun y z => S y z) (by unfold Function.uncurry; fun_prop)
    (fun z => (df z).of_le (by norm_num))
  have c : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using path.continuousAt.tendsto
  refine lhs.unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [c.eventually n,c.eventually law.eventually_nhds,
    c.eventually ((dF.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp))]
    with r hr hl hd
  have e := derivative (S := S) hr (hd.differentiableAt one_ne_zero) hl v
  change fderiv ℝ F (x + r • u) v = _
  rw [e]
  apply integral_congr_ae
  filter_upwards with z
  simp only [evaluate,a,b,ContinuousMap.coe_mk,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,map_add,map_smul,add_apply,smul_apply]


open TorusLocal TorusModes TorusLegendre TorusDensity

theorem actionHessian {s : ℕ} (hs : 3 ≤ s) {C : Coefficients} {B : ℝ}
    (A : Atlas s C B) {e : TorusFrame.Components → TorusCoordinates.Tetrad}
    (nz : B ≠ 0) (g : Generated hs A e) {y : Phase} (hy : y.fst ∈ A.region)
    (reg : ∀ z, ContDiffAt ℝ 2 (integrand B e) (sample hs (y.fst,velocity C y) z))
    (a v u w : H) :
    TorusLagrangian.second s C y a v u w = ∫ z,
      fderiv ℝ (fderiv ℝ (integrand B e)) (sample hs (y.fst,velocity C y) z)
        (sample hs (a,v) z) (sample hs (u,w) z) ∂volume48 := by
  have c : (y.fst,velocity C y) ∈ {p : Args | p.1 ∈ A.region} := hy
  have openSet : IsOpen {p : Args | p.1 ∈ A.region} := A.openRegion.preimage continuous_fst
  have d := smoothAction s C (interior_subset (TorusDensity.regular A nz hy)) (velocity C y)
  apply second (S := sample hs) reg (d.of_le (by simp))
  filter_upwards [openSet.mem_nhds c] with p hp
  exact localIntegral hs A g p hp

end Gravity.TorusDifferentiation
