module
public import Gravity.TorusConcrete

/-! Raising the order of a smooth orbit preserves joint regularity
in time and space. The generator fixes the normalization of each
spatial derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRegularPath
open TorusModes TorusTranslation TorusGenerator TorusWave TorusGradient
open TorusFlux Filter Set
open ScalarLocalization (Patch)
open scoped ContDiff Topology

abbrev SpaceTime := ℝ × Patch
def orbit (u : ℝ → H) (p : SpaceTime) := rotate p.2 (u p.1)
def Smooth (I : Set ℝ) (u : ℝ → H) :=
  ∀ t ∈ I, ContDiffAt ℝ ∞ (orbit u) (t,0)

def directional (u : ℝ → H) (a : SpaceTime) (t : ℝ) := fderiv ℝ (orbit u) (t,0) a

variable {I : Set ℝ} {u : ℝ → H} {t : ℝ}

theorem zero (u : ℝ → H) (t : ℝ) : orbit u (t,0) = u t := TorusShift.rotateZero _

theorem translated (h : DifferentiableAt ℝ (orbit u) (t,0)) (w : Patch) (a : SpaceTime) :
    rotate w (directional u a t) = fderiv ℝ (orbit u) (t,w) a := by
  have h₀ : HasFDerivAt (orbit u) (fderiv ℝ (orbit u) (t,0)) ((t,w) - (0,w)) := by
    rw [show (t,w) - (0,w) = (t,0) by simp]
    exact h.hasFDerivAt
  have e := (hasFDerivAt_id (t,w) (𝕜 := ℝ)).sub_const (0,w)
  have d := (rotate w).hasFDerivAt.comp (t,w) (h₀.comp (t,w) (f := fun y => y-(0,w)) e)
  have b : rotate w ∘ orbit u ∘ (fun y => y-(0,w)) = orbit u := by
    funext y
    simp [orbit,TorusShift.rotateAdd]
  rw [b] at d
  exact (DFunLike.congr_fun d.fderiv a).symm

theorem Smooth.direction (h : Smooth I u) (a : SpaceTime) : Smooth I (directional u a) := by
  intro r hr
  have d : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (orbit u) p a) (r,0) :=
    ((h r hr).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have c : ∀ᶠ p : SpaceTime in 𝓝 (r,0), ContDiffAt ℝ 1 (orbit u) (p.1,0) :=
    (show ContinuousAt (fun p : SpaceTime => (p.1,(0:Patch))) (r,0) by fun_prop)
      (((h r hr).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  apply d.congr_of_eventuallyEq
  filter_upwards [c] with p hp
  exact translated (hp.differentiableAt (by simp)) _ _

theorem Smooth.time (h : Smooth I u) (ht : t ∈ I) : ContDiffAt ℝ ∞ u t := by
  have e : orbit u ∘ (fun r => (r,(0:Patch))) = u := funext (zero u)
  rw [← e]
  exact (h t ht).comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem spatial (h : Smooth I u) (ht : t ∈ I) (i : Axis) :
    Derivative i (u t) (directional u (0,axis i) t) := by
  have a : HasDerivAt (fun r : ℝ => (t,r • axis i)) (0,axis i) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const (axis i))
  have b : HasFDerivAt (orbit u) (fderiv ℝ (orbit u) (t,0)) (t,(0:ℝ) • axis i) := by
    rw [zero_smul]
    exact ((h t ht).differentiableAt (by simp)).hasFDerivAt
  have d := b.comp_hasDerivAt (l := orbit u) (l' := fderiv ℝ (orbit u) (t,0)) 0 a
  exact TorusGenerator.derivative.mpr d

theorem temporal (h : Smooth I u) (ht : t ∈ I) :
    HasDerivAt u (directional u (1,0) t) t := by
  have a := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:Patch))
  have b := ((h t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t a
  rw [show orbit u ∘ (fun r => (r,(0:Patch))) = u from funext (zero u)] at b
  exact b


theorem rotateGradient (i : Axis) (w : Patch) (x : H) :
    rotate w (gradient i x) = gradient i (rotate w x) := by
  refine lp.ext (funext fun j => ?_)
  rw [TorusTranslation.value,coeff,coeff,opposite,coeff,TorusTranslation.value,reflected,
    Complex.conj_re,Complex.conj_im,show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
  ring

def up (u : ℝ → H) (t : ℝ) :=
  TorusProduct.restore (u t) (fun i => directional u (0,axis i) t)

theorem Smooth.upward (h : Smooth I u) : Smooth I (up u) := by
  have e : orbit (up u) = fun p => lower 1 (orbit u p) -
      ∑ i, gradient i (orbit (directional u (0,axis i)) p) := by
    funext p
    simp only [orbit,up,TorusProduct.restore,map_sub,map_sum,TorusProduct.rotateLower,rotateGradient]
  intro r hr
  rw [e]
  exact ((lower 1).contDiff.contDiffAt.comp _ (h r hr)).sub
    (ContDiffAt.sum fun i _ => (gradient i).contDiff.contDiffAt.comp _ (h.direction (0,axis i) r hr))

def lift : ℕ → (ℝ → H) → ℝ → H
  | 0, f => f
  | k+1, f => up (lift k f)

theorem Smooth.lifted (h : Smooth I u) (k : ℕ) : Smooth I (lift k u) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.upward

theorem liftDown (h : Smooth I u) (ht : t ∈ I) (k : ℕ) :
    lower 1 (lift (k+1) u t) = lift k u t ∧
    ∀ i, gradient i (lift (k+1) u t) = directional (lift k u) (0,axis i) t :=
  TorusProduct.recover _ _ (spatial (h.lifted k) ht)

theorem recover (h : Smooth I u) (ht : t ∈ I) (k : ℕ) : lower k (lift k u t) = u t := by
  induction k with
  | zero => exact TorusSynthesis.lowerZero _
  | succ k ih =>
    rw [← TorusBessel.add,(liftDown h ht k).1,ih]

def join (u v : ℝ → H) (t : ℝ) : Phase := WithLp.toLp 2 (u t,v t)
def rate (u : ℝ → H) := directional u (1,0)
variable {v : ℝ → H}

theorem joined (a : Smooth I u) (b : Smooth I v) :
    ContinuousOn (join u v) I := by
  intro t ht
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuousAt.comp
    ((a.time ht).continuousAt.prodMk_nhds (b.time ht).continuousAt)).continuousWithinAt

theorem derivative (a : Smooth I u) (b : Smooth I v) (ht : t ∈ I) :
    HasDerivAt (join u v) (join (rate u) (rate v) t) t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((temporal a ht).prodMk (temporal b ht))

theorem bounded {T : Slab} (a : Smooth T.closed u) (b : Smooth T.closed v) (k : ℕ) :
    TorusConsistency.Bounded (join u v) T k := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (joined (a.lifted k) (b.lifted k))
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro r hr
  have h : r ∈ T.closed := hr
  refine ⟨join (lift k u) (lift k v) r,?_,(hK r h).trans (le_max_left _ _)⟩
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  exact Prod.ext (recover a h k).symm (recover b h k).symm
end Gravity.TorusRegularPath
