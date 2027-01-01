module
public import Gravity.ClockDegreeClosing
public import Gravity.ClockDegreeDifference

/-! The first possible difference annihilates all spatial generators.
Both Hamiltonians are tested at the same velocities, with their own
momenta computed by the local inverse. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H G : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}
variable {N M ρ : Patch → ℝ} {R v : Patch → X} {D : Set (B × X)}

def difference (H G : B → X → ℝ) := scaled H - scaled G

def testShift (L : B × X → ℝ) (b : Patch → B) (v R : Patch → X) :=
  ∫ x, fderiv ℝ L (b x,v x) (0,R x)

namespace Prolongation
variable [FiniteDimensional ℝ B] (J : Prolongation B)

theorem compareDensities (h : Domain H W b) (g : Domain G D b) (d : ContDiff ℝ ∞ b)
    (n : Jet.smooth N) (m : Jet.smooth M) (r : ContDiff ℝ ∞ R)
    (l : J.configuration H b N M R W) (u : J.configuration G b N M R D)
    (p : Jet.smooth ρ) (c : HasCompactSupport ρ) (e : covers ρ N M R)
    (a : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) :
    ∀ᶠ t in 𝓝 0, integrated (difference H G) (fun y => (b y,v y))
      (fun y => (J.exchange N M v y,0)) (fun y => (0,R y)) ρ t = 0 :=
  subtractLaws p c (fun y => smoothScaled (h.regular y) (v y))
    (fun y => smoothScaled (g.regular y) (v y)) (d.prodMk a)
    ((J.regularExchange n m a).prodMk contDiff_const) (contDiff_const.prodMk r)
    (J.closing h d l e a compact) (J.closing g d u e a compact)

theorem firstDifference (h : Domain H W b) (g : Domain G D b) (d : ContDiff ℝ ∞ b)
    (n : Jet.smooth N) (m : Jet.smooth M) (r : ContDiff ℝ ∞ R)
    (nc : HasCompactSupport N) (mc : HasCompactSupport M) (rc : HasCompactSupport R)
    (l : J.configuration H b N M R W) (u : J.configuration G b N M R D)
    (a : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) (k : ℕ)
    (lower : ∀ i < k, ∀ x, fderiv ℝ (slice (difference H G) i) (b x,v x) = 0) :
    testShift (slice (difference H G) k) b v R = 0 := by
  obtain ⟨ρ,p,c,e⟩ := coverExists nc mc rc
  have z := J.compareDensities h g d n m r l u p c e a compact
  have eq := integratedLaw p c (F := difference H G) (base := fun y => (b y,v y))
    (fun y _ => (smoothScaled (h.regular y) _).sub (smoothScaled (g.regular y) _))
    (d.prodMk a) ((J.regularExchange n m a).prodMk contDiff_const)
    (contDiff_const.prodMk r) z k
  apply neg_eq_zero.mp
  unfold testShift
  rw [← integral_neg]
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards with y
  have nil : k.choose 2 * (2:ℝ) * fderiv ℝ (slice (difference H G) (k-2))
      (b y,v y) (J.exchange N M v y,0) = 0 := by
    by_cases small : k < 2
    · simp [Nat.choose_eq_zero_of_lt small]
    simp [lower (k-2) (by omega) y]
  rw [nil,zero_sub]
  by_cases hy : ρ y = 1
  · rw [hy,one_mul]
  rw [(e y hy).2.2,show ((0,0) : B × X) = 0 from rfl,map_zero,neg_zero,mul_zero]

end Prolongation
end Gravity.ClockRecursion
