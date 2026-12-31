module
public import Gravity.SpinMixer

noncomputable section
@[expose] public section
namespace Gravity.SpinSwap
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {σ : Type} [Fintype σ]

open SpinMotion SpinMixer

def weight (i : Bool × σ) : ℝ := if i.1 then 1 else 2
def mask {r : ℝ} (h : 0 < r) : ContDiffBump (0:ℝ) :=
  ⟨r^2/2,r^2,by positivity,by nlinarith⟩
def angle {r : ℝ} (h : 0 < r) (a : ℝ) := Real.pi * mask h a
def flip {r : ℝ} (h : 0 < r) : Motion (Bool × σ) :=
  SpinMotion.turn weight (angle h) (contDiff_const.mul (mask h).contDiff)

variable {r : ℝ} (p : 0 < r)
theorem fixed : Supported (flip (σ := σ) p) r := by
  intro x hx
  have e : ‖x‖^2 ≤ SpinTwist.level weight x := by
    rw [EuclideanSpace.norm_sq_eq,SpinTwist.level]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
      (by unfold weight;split <;> norm_num)
  have m : mask p (SpinTwist.level weight x) = 0 := (mask p).zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ p.le hx 2).trans (e.trans (le_abs_self _)))
  change SpinTwist.turn weight (angle p) x = x
  ext i : 1
  simp [SpinTwist.value,SpinTwist.unit,angle,m]

theorem near : ∀ᶠ z : Doubled σ in 𝓝 0,
    (flip p).run z = pack (side false z,-side true z) := by
  have h : SpinTwist.level weight (0 : Doubled σ) = 0 := by simp [SpinTwist.level]
  have a : ∀ᶠ z : Doubled σ in 𝓝 0, SpinTwist.level weight z ∈
      Metric.closedBall 0 (mask p).rIn :=
    (SpinTwist.regular weight).continuous.continuousAt (by
      rw [h];exact Metric.closedBall_mem_nhds _ (mask p).rIn_pos)
  filter_upwards [a] with z hz
  have e : angle p (SpinTwist.level weight z) = Real.pi := by
    rw [angle,(mask p).one_of_mem_closedBall hz,mul_one]
  change SpinTwist.turn weight (angle p) z = _
  apply PiLp.ext
  rintro ⟨b,i⟩
  cases b
  · change SpinTwist.turn weight (angle p) z (false,i) = z (false,i)
    rw [SpinTwist.value,e,SpinTwist.unit,show weight (false,i) = 2 from rfl,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,one_mul]
  change SpinTwist.turn weight (angle p) z (true,i) = -z (true,i)
  rw [SpinTwist.value,e,SpinTwist.unit,show weight (true,i) = 1 from rfl,
    one_mul,Complex.exp_pi_mul_I,neg_one_mul]

def Plane (j : σ) (x : Doubled σ) := ∀ b, x (b,j) = 0

theorem mixPlane {j : σ} {x : Doubled σ} (a : Plane j x) : Plane j (mix x) := by
  have k (b) : side b x j = 0 := a b
  have e := mixer (side false x) (side true x)
  rw [split x] at e
  rw [e]
  intro b
  cases b
  · change (SpinStandard.scale 1 • (side false x + side true x)) j = _
    simp [k]
  change (SpinStandard.scale 1 • (side false x - side true x)) j = _
  simp [k]

theorem localSwap (σ : Type) [Fintype σ] {r : ℝ} (p : 0 < r) :
    ∃ S : Motion (Bool × σ), Supported S r ∧ (∀ᶠ z in 𝓝 0, S.run z = reverse z) ∧
      ∀ j x, Plane j x → Plane j (S.run x) := by
  obtain ⟨d,q,_,h⟩ := shrink (hadamard (σ := σ)) p
  refine ⟨hadamard.conjugate (flip q),h _ (fixed q),?_,?_⟩
  · have c : Tendsto (mix (σ := σ)) (𝓝 0) (𝓝 0) :=
      by simpa using! (mix (σ := σ)).continuous.tendsto (0:Doubled σ)
    filter_upwards [c.eventually (near q)] with x hx
    change mix ((flip q).run (mix x)) = _
    rw [hx,conjugated,split,twice]
  intro j x a
  apply mixPlane
  intro b
  change SpinTwist.turn weight (angle q) (mix x) (b,j) = 0
  rw [SpinTwist.value,mixPlane a b,mul_zero]

end Gravity.SpinSwap
