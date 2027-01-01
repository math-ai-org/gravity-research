module
public import Gravity.TorusStability

/-! The energy estimate with forcing, based at any insertion time in the slab. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusGraph TorusStability SpatialEnergy TorusEmbedding Set Filter Topology
open scoped RealInnerProductSpace
variable {m : ℕ} {b c δ : ℝ} {T : Slab}

def factor (b c : ℝ) (T : Slab) :=
  Real.sqrt (2 * Real.exp ((exponent (Fin 3) b (cost c) (2*TorusGradient.unit)+1)*(2*T.radius)))

theorem estimate {S R : ℝ → Op G} {A : ℝ → Fin 3 → Op G} {u w : ℝ → Phase}
    (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (ctrl : ∀ t, t ∈ T.closed → Control (S t) (R t) (A t) b c)
    (ds : ∀ t, t ∈ T.closed → HasDerivAt S (R t) t)
    (du : ∀ t, t ∈ T.closed → HasDerivAt u (w t) t)
    (small : ∀ t, t ∈ T.closed →
      ‖lift (w t) - (∑ i, smooth m (A t i (derivative i m (lift (u t)))))‖ ≤ b * ‖u t‖ + δ)
    {s t : ℝ} (hs : s ∈ T.closed) (ht : t ∈ T.closed) :
    ‖u t‖ ≤ (Real.sqrt b * ‖u s‖ + δ) * factor b c T := by
  let I : Slab := ⟨T.lo-s,T.hi-s,sub_nonpos.mpr hs.1,sub_nonneg.mpr hs.2⟩
  have mem (r : ℝ) (hr : r ∈ I.closed) : r+s ∈ T.closed :=
    ⟨sub_le_iff_le_add.mp hr.1,le_sub_iff_add_le.mp hr.2⟩
  have rad : I.radius ≤ 2*T.radius := by
    have e := abs_le.mp (Slab.bound hs)
    change max (-(T.lo-s)) (T.hi-s) ≤ _
    exact max_le (by linarith [show -T.lo ≤ T.radius from le_max_left _ _])
      (by linarith [show T.hi ≤ T.radius from le_max_right _ _])
  let d := Real.sqrt b * ‖u s‖ + δ
  have pos : 0 ≤ d := by unfold d; positivity
  have h₁ : 0 ≤ cost c := mul_nonneg (TorusKernel.momentPos _) hc
  have h₂ : 0 ≤ 2*TorusGradient.unit := mul_nonneg (by norm_num) TorusGradient.unitPos.le
  have initial : energy (pull (S (0+s))) (u (0+s)) ≤ d^2 := by
    rw [zero_add]
    refine (upper _ (ctrl s hs).bounded _).trans ?_
    calc
      _ = (Real.sqrt b * ‖u s‖)^2 := by rw [mul_pow,Real.sq_sqrt hb]
      _ ≤ d^2 := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hd) _
  have shifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {v : ℝ → E} {y : E} {r : ℝ} (h : HasDerivAt v y (r+s)) :
      HasDerivAt (fun a => v (a+s)) y r := by
    simpa [Function.comp_def] using! h.scomp r ((hasDerivAt_id' r).add_const s)
  have e := uniformWitness (T := I) (ι := Fin 3) (μ := MeasureTheory.Measure.dirac (0:ℝ))
    (P := TorusModes.filter m) (A := fun r => pull (S (r+s))) (R := fun r => pull (R (r+s)))
    (U := fun r => u (r+s)) (W := fun r => w (r+s))
    (by exact_mod_cast hm : (0:ℝ) < m) hb h₁ h₂ pos initial
    (fun r hr => shifted (du _ (mem r hr))) (fun r hr => pullDerivative (shifted (ds _ (mem r hr))))
    (fun r hr => by
      have k := mem r hr
      have inc : δ ≤ d := le_add_of_nonneg_left (by positivity)
      exact .ambient lift (smooth m) (S (r+s)) (R (r+s)) iso (commute m)
        (pullPair _) (pullPair _) (Classical.choice (principalAt hm (ctrl _ k)
          ((small _ k).trans (add_le_add le_rfl inc)))))
    (t-s) ⟨sub_le_sub_right ht.1 s,sub_le_sub_right ht.2 s⟩
  rw [sub_add_cancel] at e
  exact e.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left rad
      (by unfold exponent; positivity))) (by norm_num))) pos)
end Gravity.ClockTangent
