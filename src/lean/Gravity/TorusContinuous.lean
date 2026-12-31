module
public import Gravity.TorusSummability

/-! Continuous representatives of the torus fields at Sobolev
order at least three. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusContinuous
open TorusModes TorusFrame TorusParseval TorusSummability MeasureTheory UnitAddTorus
open scoped ENNReal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Fields := C(Torus,Components)

variable {s : ℕ} (hs : 3 ≤ s)

def seriesAt (s : ℕ) (u : H) (a : Component) : C(Torus,ℂ) :=
  ∑' k, coefficient (lower s u) a k • mFourier k

def field (s : ℕ) (u : H) : Fields :=
  ⟨fun z a => (seriesAt s u a z).re,continuous_pi fun _ => (seriesAt _ _ _).continuous.re⟩

include hs

theorem expansion (u : H) (a : Component) :
    HasSum (fun k => coefficient (lower s u) a k • mFourier k) (seriesAt s u a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul,mFourier_norm,mul_one] using (series hs u a).1

theorem synthesize (u : H) (a : Component) :
    ContinuousMap.toLp 2 volume ℂ (seriesAt s u a) = synth s u a := by
  have h := (expansion hs u a).mapL (ContinuousMap.toLp 2 volume ℂ)
  have e (k : K) : mFourierCoeff (synth s u a) k = coefficient (lower s u) a k :=
    (mFourierBasis_repr _ _).symm.trans (coeff _ _ _ _)
  have b := hasSum_mFourier_series_L2 (synth s u a)
  simp only [map_smul] at h
  simp only [e] at b
  exact h.unique b

theorem represents (u : H) : ∀ᵐ z ∂volume48, field s u z = read s u z := by
  have h (a : Component) : ∀ᵐ z ∂volume48, field s u z a = read s u z a := by
    have p := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (seriesAt s u a)
    rw [synthesize hs] at p
    filter_upwards [p] with z hz
    exact congrArg Complex.re hz.symm
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact funext hz

theorem bound (u : H) : ‖field s u‖ ≤ 2 * ‖envelope s hs‖ * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  refine (Complex.abs_re_le_norm _).trans (((seriesAt s u a).norm_coe_le_norm z).trans ?_)
  have h : Summable (fun k => ‖coefficient (lower s u) a k • mFourier k‖) := by
    simpa only [norm_smul,mFourier_norm,mul_one] using (series hs u a).1
  apply (norm_tsum_le_tsum_norm h).trans
  simpa only [norm_smul,mFourier_norm,mul_one] using (series hs u a).2

omit hs in
theorem unique {f g : Fields} (e : ∀ᵐ z ∂volume48, f z = g z) : f = g := by
  have h : (f : Torus → Components) =ᵐ[volume] g := e
  exact ContinuousMap.ext (congrFun (Measure.eq_of_ae_eq h f.continuous g.continuous))

omit hs in
theorem asZero (s : ℕ) (v : H) : read s v = read 0 (lower s v) := by
  have eq (i : Component) : synth s v i = synth 0 (lower s v) i := by
    apply mFourierBasis.repr.injective
    refine lp.ext (funext fun k => ?_)
    rw [coeff,coeff,TorusSynthesis.lowerZero]
  funext z i
  exact congrArg (fun f : Space => (f z).re) (eq i)

def realize : H →L[ℝ] Fields :=
  let f : H →ₗ[ℝ] Fields := {
    toFun := field s
    map_add' := by
      intro u v
      apply unique
      filter_upwards [represents hs (u+v),represents hs u,represents hs v,readAdd s u v]
        with z h a b c
      rw [h,c,add_apply,a,b]
    map_smul' := by
      intro r u
      apply unique
      filter_upwards [represents hs (r • u),represents hs u,TorusSynthesis.scale r (lower s u)]
        with z a b c
      change field s (r • u) z = r • field s u z
      rw [a,b,asZero s,asZero s,map_smul,c] }
  f.mkContinuous (2 * ‖envelope s hs‖) (bound hs)


theorem readRealization (u : H) :
    ∀ᵐ z ∂volume48, realize hs u z = read 0 (lower s u) z := by
  rw [← asZero]
  exact represents hs u

end Gravity.TorusContinuous
