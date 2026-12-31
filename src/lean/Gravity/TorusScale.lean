module
public import Gravity.TorusWaveOrbit

/-! Choose one energy scale for all times in the interval. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusScale
open TorusModes TorusGraph TorusWave TorusPrincipal TorusMaterial TorusJacobian
open TorusCharacteristics TorusWaveOrbit TorusOrbit TorusMultiplication
open ScalarLocalization (Patch)
open TorusParseval (Torus)
open SpatialEnergy Set

variable {I : Set ℝ} {e : ℝ → Chart} {B : ℝ}

theorem continuousField {f : ℝ → MatrixField} (h : RegularField I f) : ContinuousOn f I := by
  intro t ht
  have a : ContinuousAt (fun p : ℝ × Patch => TorusShift.move p.2 (f p.1)) (t,0) :=
    (h t ht).continuousAt
  have b : ContinuousAt (fun r : ℝ => (r,(0:Patch))) t := by fun_prop
  have d : (fun p : ℝ × Patch => TorusShift.move p.2 (f p.1)) ∘ (fun r => (r,0)) = f := by
    funext r
    apply ContinuousMap.ext
    intro z
    change f r (z + TorusShift.displacement 0) = f r z
    rw [show TorusShift.displacement 0 = 0 from rfl,add_zero]
  exact (d ▸ a.comp (f := fun r : ℝ => (r,(0:Patch))) b : ContinuousAt f t).continuousWithinAt

theorem continuousMetric (h : Coefficients I e B) (i j : Axis) :
    Continuous fun t : I => spatialField (e t) i j := by
  have a : Continuous fun t : I => q (e t) i j :=
    continuousOn_iff_continuous_domRestrict.mp (continuousField (h.spatial i j))
  let u : TorusFrame.Components := fun _ => 1
  have b : Continuous fun p : I × Torus => q (e p.1) i j p.2 u 0 :=
    (continuous_apply 0).comp (((a.comp continuous_fst).eval continuous_snd).clm_apply
      (continuous_const (y := u)))
  apply ContinuousMap.continuous_of_continuous_uncurry
  have eq : (fun p : I × Torus => q (e p.1) i j p.2 u 0) =
      Function.uncurry (fun t : I => spatialField (e t) i j) := by
    funext p
    exact mul_one _
  rwa [← eq]

theorem cont {f : ℝ → Op G} (h : Smooth I f) : ContinuousOn f I :=
  fun _ ht => (h.time ht).continuousAt.continuousWithinAt

theorem speed {f : ℝ → Op G} (h : Smooth I f) :
    ContinuousOn (deriv f) I ∧ ∀ t ∈ I, HasDerivAt f (deriv f t) t := by
  constructor
  · intro t ht
    have d := (h.time ht).continuousAt_fderiv (by simp)
    exact (d.clm_apply (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  · exact fun _ ht => ((h.time ht).differentiableAt (by simp)).hasDerivAt

theorem scale (hB : B ≠ 0) (h : Coefficients I e B) (compact : IsCompact I) (ne : I.Nonempty) :
    ∃ k : ℝ, ∀ t ∈ I, ∃ ell, Regular (wave (system (e t) hB)) k ell := by
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp compact
  let _ : Nonempty I := Set.nonempty_coe_sort.mpr ne
  obtain ⟨ell,hp,hl,low⟩ := TorusCoercive.uniform (fun t : I => e t) (continuousMetric h)
  obtain ⟨b,hb⟩ := compact.exists_bound_of_continuousOn
    (f := fun t => backward (system (e t) hB).D) (cont (backwardSmooth hB h))
  refine ⟨b^2 / ell,fun t ht => ⟨ell,TorusCoercive.regular _ hB hp hl (low ⟨t,ht⟩)
    (by positivity) ?_⟩⟩
  rw [div_mul_cancel₀ _ hp.ne']
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _


open Filter

theorem bound {f : ℝ → Op G} (compact : IsCompact I) (h : ContinuousOn f I) :
    ∀ᶠ b : ℝ in atTop, ∀ t ∈ I, ‖f t‖ ≤ b := by
  obtain ⟨b,hb⟩ := compact.exists_bound_of_continuousOn (f := f) h
  filter_upwards [eventually_ge_atTop b] with r hr
  exact fun t ht => (hb t ht).trans hr

theorem lipschitz {f : ℝ → Op G} (compact : IsCompact I) (h : Smooth I f) :
    ∀ᶠ c : ℝ in atTop, ∀ t ∈ I, TorusKernel.Lipschitz (f t) c := by
  obtain ⟨c,_,hc⟩ := TorusCommute.uniform h compact
  filter_upwards [eventually_ge_atTop c] with r hr
  intro t ht w x
  exact (hc t ht w x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (norm_nonneg _))

end Gravity.TorusScale
