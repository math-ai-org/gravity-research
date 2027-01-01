module
public import Gravity.ClockDegreeScaling

/-! Derive the weak velocity equation from the configuration reading. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H G : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}
variable {N M ρ : Patch → ℝ} {R v : Patch → X}

def covers (ρ N M : Patch → ℝ) (R : Patch → X) :=
  ∀ x, ρ x ≠ 1 → N x = 0 ∧ M x = 0 ∧ R x = 0

theorem coverExists (n : HasCompactSupport N) (m : HasCompactSupport M)
    (r : HasCompactSupport R) :
    ∃ ρ, Jet.smooth ρ ∧ HasCompactSupport ρ ∧ covers ρ N M R := by
  have k := ((show IsCompact (tsupport N) from n).union m).union r
  obtain ⟨ρ,h,c,e,_⟩ := SpinSymbol.cutoff k isOpen_univ (subset_univ _)
  refine ⟨ρ,h,c,fun x a => ?_⟩
  have o : x ∉ tsupport N ∪ tsupport M ∪ tsupport R := fun g => a (e x g).self_of_nhds
  exact ⟨image_eq_zero_of_notMem_tsupport (fun g => o (.inl (.inl g))),
    image_eq_zero_of_notMem_tsupport (fun g => o (.inl (.inr g))),
    image_eq_zero_of_notMem_tsupport (fun g => o (.inr g))⟩

namespace Prolongation
variable (J : Prolongation B)

theorem regularExchange (n : Jet.smooth N) (m : Jet.smooth M) (a : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (J.exchange N M v) :=
  (m.smul (J.regular _ (n.smul a))).sub (n.smul (J.regular _ (m.smul a)))

theorem covered (c : covers ρ N M R) (P : Patch → X) (x : Patch) :
    ρ x * J.defectDensity H b N M R P x = J.defectDensity H b N M R P x := by
  by_cases g : ρ x = 1
  · rw [g,one_mul]
  obtain ⟨u,w,r⟩ := c x g
  simp [defectDensity,exchange,Pi.smul_apply',u,w,r,show ((0,0) : B × X) = 0 from rfl]

variable [FiniteDimensional ℝ B]

theorem closing (h : Domain H W b) (d : ContDiff ℝ ∞ b)
    (constraint : J.configuration H b N M R W) (c : covers ρ N M R)
    (a : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) :
    ∀ᶠ t in 𝓝 0, integrated (scaled H) (fun y => (b y,v y))
      (fun y => (J.exchange N M v y,0)) (fun y => (0,R y)) ρ t = 0 := by
  filter_upwards [prepare h d a compact] with t p
  let P := prepared H b v t
  have z : J.defect H b N M R P = 0 := J.close H b N M R h.regular constraint p.1 p.2.1
    (fun s hs x => (p.2.2 x).2.2.1 s ⟨hs.1.le,hs.2.le⟩)
  have vel : velocities H b P = t • v := funext fun x => (p.2.2 x).2.1
  suffices eq : integrated (scaled H) (fun y => (b y,v y))
      (fun y => (J.exchange N M v y,0)) (fun y => (0,R y)) ρ t =
        t * J.defect H b N M R P by rw [eq,z,mul_zero]
  unfold defect
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [scaleIdentity (p.2.2 y),← J.covered (H := H) (b := b) c P y,defectDensity,vel,J.exchangeScale]
  simp only [Pi.smul_apply,recoverMap,P,prepared]
  ring

end Prolongation
end Gravity.ClockRecursion
