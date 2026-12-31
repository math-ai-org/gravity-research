module
public import Gravity.TorusConstraintWave

/-! Differentiating spacetime coefficients in the uniform norm
allows spatial integration of the constraint energy. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusUniform
open TorusPartial TorusRegularPath TorusParseval TorusSpacetime TorusCoordinateField
open TorusBianchi TorusJetDensity TorusFirstVariation Filter
open HarmonicJets (Index)
open scoped ContDiff Topology Matrix.Norms.Operator

abbrev Family := SpaceTime → C(Torus,ℝ)
def At (f : Event → ℝ) (t : ℝ) :=
  ∃ v : Family, ContDiffAt ℝ ∞ v (t,0) ∧
    ∀ᶠ u in 𝓝 ((t,0) : SpaceTime), ∀ z : Torus, v u z = f (shift (t,z) u)

variable {f g : Event → ℝ} {t : ℝ}

theorem At.smooth (a : At f t) (z : Torus) : TorusPartial.smooth f (t,z) := by
  obtain ⟨v,d,e⟩ := a
  exact ((ContinuousMap.evalCLM ℝ z : C(Torus,ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp _
    d).congr_of_eventuallyEq (e.mono fun _ h => (h z).symm)

theorem At.continuous (a : At f t) (z : Torus) : ContinuousAt f (t,z) := by
  obtain ⟨v,d,e⟩ := a
  have h : ContinuousAt (fun p : Event => (p.1,(0:ScalarLocalization.Patch))) (t,z) := by fun_prop
  have k : ContinuousAt (fun p : Event => v (p.1,0) p.2) (t,z) :=
    (d.continuousAt.comp (f := fun p : Event => (p.1,(0:ScalarLocalization.Patch))) h).eval continuousAt_snd
  apply k.congr_of_eventuallyEq
  filter_upwards [h.eventually e] with p hp
  simpa [shift,show TorusShift.displacement 0 = 0 from rfl] using (hp p.2).symm

theorem At.add (a : At f t) (b : At g t) : At (fun p => f p + g p) t := by
  obtain ⟨v,d,e⟩ := a
  obtain ⟨w,k,h⟩ := b
  refine ⟨fun u => v u + w u,d.add k,?_⟩
  filter_upwards [e,h] with u hv hw
  exact fun z => congrArg₂ (· + ·) (hv z) (hw z)

theorem At.sub (a : At f t) (b : At g t) : At (fun p => f p - g p) t := by
  obtain ⟨v,d,e⟩ := a
  obtain ⟨w,k,h⟩ := b
  refine ⟨fun u => v u - w u,d.sub k,?_⟩
  filter_upwards [e,h] with u hv hw
  exact fun z => congrArg₂ (· - ·) (hv z) (hw z)

theorem At.mul (a : At f t) (b : At g t) : At (fun p => f p * g p) t := by
  obtain ⟨v,d,e⟩ := a
  obtain ⟨w,k,h⟩ := b
  refine ⟨fun u => v u * w u,d.mul k,?_⟩
  filter_upwards [e,h] with u hv hw
  exact fun z => congrArg₂ (· * ·) (hv z) (hw z)

theorem constant (r : ℝ) : At (fun _ => r) t :=
  ⟨fun _ => ContinuousMap.const Torus r,contDiffAt_const,Eventually.of_forall fun _ _ => rfl⟩

theorem sum {α : Type} [Fintype α] {u : α → Event → ℝ} (h : ∀ i, At (u i) t) :
    At (fun p => ∑ i, u i p) t := by
  unfold At at h
  choose v d e using h
  refine ⟨fun y => ∑ i, v i y,ContDiffAt.sum fun i _ => d i,?_⟩
  filter_upwards [eventually_all.mpr e] with y hy
  intro z
  simp only [sum_apply,hy]

theorem At.diff (a : At f t) (i : Index) : At (TorusPartial.diff i f) t := by
  obtain ⟨v,d,e⟩ := a
  refine ⟨fun y => fderiv ℝ v y (unit i),
    (d.fderiv_right (by simp)).clm_apply contDiffAt_const,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,
    (d.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y h k
  intro z
  have eq : f ∘ shift (t,z) =ᶠ[𝓝 y]
      (ContinuousMap.evalCLM ℝ z : C(Torus,ℝ) →L[ℝ] ℝ) ∘ v := h.mono fun _ b => (b z).symm
  rw [TorusPartial.translated,eq.fderiv_eq (𝕜 := ℝ)]
  exact (DFunLike.congr_fun ((ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp _
    (k.differentiableAt one_ne_zero).hasFDerivAt).fderiv (unit i)).symm

variable {I : Set ℝ} {X : TorusSpacetime.Field} (s : Region I X) (ht : t ∈ I)
include s ht

theorem coefficient {F : TorusLocal.Point → ℝ}
    (h : ∀ x, good x → ContDiffAt ℝ ∞ F x) : At (fun p => F (J X p)) t := by
  let w := TorusFamilies.shifted (jets X)
  have a (y : SpaceTime) (k : y.1 ∈ I) (z : Torus) : ContDiffAt ℝ ∞ F (w y z) :=
    h _ (s.chart (shift (t,z) y) k)
  refine ⟨TorusComposition.compose F ∘ w,
    (TorusComposition.smooth (a (t,0) ht)).comp _ (smoothJet s.hi s.h t ht),?_⟩
  filter_upwards [(show ContinuousAt Prod.fst ((t,0):SpaceTime) from continuousAt_fst)
    (s.hi.mem_nhds ht)] with y hy
  exact TorusComposition.value (fun z => (a y hy z).continuousAt)

theorem m (i j : Index) : At (TorusBalance.m X i j) t :=
  coefficient s ht (F := fun x => metricDensity x i j) fun x d =>
    (TorusDensitized.entry i j).contDiff.contDiffAt.comp x (TorusJetSmooth.metric d)

theorem clock (i : Index) : At (TorusRicci.clock X i) t :=
  coefficient s ht (F := fun x => gauge x i) fun _ d =>
    contDiffAt_pi.mp (TorusJetSmooth.vector d) i

theorem dm (i : Index) : At (TorusBalance.dm X i) t :=
  sum fun j => (m s ht i j).diff j

end Gravity.TorusUniform
