module
public import Gravity.TorusShift

noncomputable section
@[expose] public section
namespace Gravity.TorusSmoothFamily
open TorusShift TorusParseval ScalarLocalization Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


abbrev Point := ℝ × Patch

theorem quotient : IsOpenMap displacement := by
  let f := fun _ : Fin 3 => (fun x : ℝ => (x : UnitAddCircle))
  have h : IsOpenMap (Pi.map f) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact h.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenMap

theorem lift {α : Type} [TopologicalSpace α] {x : α} (z : Torus)
    (P : α × Torus → Prop)
    (h : ∀ᶠ q : α × Patch in 𝓝 (x,0), P (q.1,z + displacement q.2)) :
    ∀ᶠ q in 𝓝 (x,z), P q := by
  have m := ((Homeomorph.refl α).isOpenMap.prodMap ((isOpenMap_add_left z).comp quotient))
  have e := m.image_mem_nhds (x := (x,0)) h
  change _ ∈ 𝓝 (x,z + displacement 0) at e
  rw [show displacement 0 = 0 from rfl,add_zero] at e
  exact mem_of_superset e (by rintro _ ⟨q,hq,rfl⟩;exact hq)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Torus → Point → F} {x : Point}

def Compatible (f : Torus → Point → F) := ∀ z w p,
  f (z + displacement w) p = f z (p + (0,w))

def D (f : Torus → Point → F) (z : Torus) := fderiv ℝ (f z)
def collect (f : Torus → Point → F) (p : Point) : C(Torus,F) :=
  ContinuousMap.mkD (fun z => f z p) 0

theorem next (a : Compatible f) : Compatible (D f) := by
  intro z w p
  rw [D,show f (z + displacement w) = _ from funext (a z w),fderiv_comp_add_right]
  rfl

omit [NormedSpace ℝ F] in
theorem continuous (a : Compatible f) (h : ∀ z, ContinuousAt (f z) x) :
    Continuous (fun z => f z x) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have m := ((isOpenMap_add_left z).comp quotient)
  have e := m.image_mem_nhds (x := (0:Patch))
    (show {w | dist (f (z+displacement w) x) (f z x) < ε} ∈ 𝓝 (0:Patch) by
      simp only [a _ _ _]
      have b : ContinuousAt (fun w : Patch => x + ((0:ℝ),w)) 0 := by fun_prop
      have l : Tendsto (fun w : Patch => x + ((0:ℝ),w)) (𝓝 0) (𝓝 x) := by
        simpa only [show ((0:ℝ),(0:Patch)) = (0:Point) from rfl,add_zero] using b.tendsto
      exact (Metric.tendsto_nhds.mp ((h z).tendsto.comp l) ε hε))
  change _ ∈ 𝓝 (z + displacement 0) at e
  rw [show displacement 0 = 0 from rfl,add_zero] at e
  obtain ⟨δ,d,n⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨δ,d,fun y hy => ?_⟩
  obtain ⟨w,hw,rfl⟩ := n (Metric.mem_ball.mpr hy)
  exact hw

omit [NormedSpace ℝ F] in
theorem value (a : Compatible f) (h : ∀ z, ContinuousAt (f z) x) (z : Torus) :
    collect f x z = f z x :=
  ContinuousMap.mkD_apply_of_continuous (continuous a h)

theorem near (a : Compatible f) (h : ∀ z, ContDiffAt ℝ 1 (f z) x) :
    ∀ᶠ y in 𝓝 x, ∀ z, ContDiffAt ℝ 1 (f z) y := by
  have all := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y z => ContDiffAt ℝ 1 (f z) y) (fun z _ => by
      apply lift z
      have l : Tendsto (fun q : Point × Patch => q.1 + ((0:ℝ),q.2)) (𝓝 (x,0)) (𝓝 x) := by
        simpa only [show ((0:ℝ),(0:Patch)) = (0:Point) from rfl,add_zero] using (show Continuous (fun q : Point × Patch => q.1 + ((0:ℝ),q.2)) by
          fun_prop).tendsto (x,0)
      filter_upwards [l.eventually ((h z).eventually (by simp))] with q hq
      rw [show f (z + displacement q.2) = _ from funext (a z q.2)]
      exact hq.comp q.1 (contDiffAt_id.add contDiffAt_const))
  exact all.mono fun _ h z => h z (mem_univ _)

end Gravity.TorusSmoothFamily
