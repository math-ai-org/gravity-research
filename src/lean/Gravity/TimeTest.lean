module
public import Gravity.Realization

/-! Time localization using windows with a double zero at each endpoint.
Fluxes through a time slice are retained until the time integral is taken. -/
noncomputable section
@[expose] public section
namespace Gravity.TimeTest
open Set MeasureTheory Filter LegendreFlow Realization
open scoped Topology Interval

def interiorTime (T : ℝ) := {t : ℝ | |t| < T}
def window (a b t : ℝ) := (t-a)^2 * (b-t)^2

theorem ends (a b : ℝ) :
    window a b a = 0 ∧ window a b b = 0 ∧
    HasDerivAt (window a b) 0 a ∧ HasDerivAt (window a b) 0 b := by
  have d (t : ℝ) := (((hasDerivAt_id' t).sub_const a).pow 2).mul
    (((hasDerivAt_id' t).const_sub b).pow 2)
  refine ⟨by simp [window], by simp [window], ?_, ?_⟩
  · simpa using! d a
  · simpa using! d b

variable {T t : ℝ} {f : ℝ → ℝ}

theorem nonpositive (h : ContinuousOn f (interiorTime T))
    (weak : ∀ a b, uIcc a b ⊆ interiorTime T →
      (∫ s in a..b, window a b s * f s) = 0)
    (ht : |t| < T) : f t ≤ 0 := by
  by_contra! pos
  have mem : interiorTime T ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have good : {s | 0 < f s} ∈ 𝓝 t :=
    (h.continuousAt mem).eventually (lt_mem_nhds pos)
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem mem good)
  obtain ⟨c,ac,ct⟩ := exists_between ha
  obtain ⟨d,td,db⟩ := exists_between hb
  have cd := ct.trans td
  have inside : uIcc c d ⊆ interiorTime T := by
    rw [uIcc_of_le cd.le]
    exact fun s hs => (sub ⟨ac.trans_le hs.1,hs.2.trans_lt db⟩).1
  have int : IntervalIntegrable (fun s => window c d s * f s) volume c d :=
    ((show Continuous (window c d) by unfold window; fun_prop).continuousOn.mul
      (h.mono inside)).intervalIntegrable
  have p := intervalIntegral.intervalIntegral_pos_of_pos_on int (by
    intro s hs
    exact mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hs.1))
      (sq_pos_of_pos (sub_pos.mpr hs.2))) (sub ⟨ac.trans hs.1,hs.2.trans db⟩).2) cd
  exact p.ne' (weak c d inside)

theorem localize (h : ContinuousOn f (interiorTime T))
    (weak : ∀ a b, uIcc a b ⊆ interiorTime T →
      (∫ s in a..b, window a b s * f s) = 0)
    (ht : |t| < T) : f t = 0 := by
  refine le_antisymm (nonpositive h weak ht) (neg_nonpos.mp ?_)
  refine nonpositive (f := fun s => -f s) h.neg (fun a b h => ?_) ht
  simp_rw [mul_neg]
  rw [intervalIntegral.integral_neg, weak a b h, neg_zero]

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def displacement (a b : ℝ) (q : ℝ → Q) (t : ℝ) := window a b t • q t

def displaced (L : Model E Q P W) (U : ℝ → E) (a b : ℝ) (q : ℝ → Q) (t : ℝ) :=
  variation L (U t) (displacement a b q t,L.incl (deriv (displacement a b q) t))

/-- The temporal divergence term is a derivative. The other boundary
term accounts for replacing the first-order density by curvature. -/
structure Balance (L : Model E Q P W) (U : ℝ → E) (a b : ℝ) (q : ℝ → Q)
    (raw flux : ℝ → ℝ) : Prop where
  regular : ∀ s ∈ uIcc a b, DifferentiableAt ℝ (displacement a b q) s
  finite : IntervalIntegrable (displaced L U a b q) volume a b
  bulk : IntervalIntegrable raw volume a b
  boundary : IntervalIntegrable flux volume a b
  comparison : ∃ K, K a = K b ∧ ∀ s ∈ uIcc a b,
    HasDerivAt K (raw s - displaced L U a b q s) s
  divergence : ∃ J, J a = J b ∧ ∀ s ∈ uIcc a b, HasDerivAt J (flux s) s

theorem balance {L : Model E Q P W} {U V : ℝ → E} {a b : ℝ} {q : ℝ → Q}
    {raw flux : ℝ → ℝ} (stat : Stationary L U V T) (sub : uIcc a b ⊆ interiorTime T)
    (data : Balance L U a b q raw flux)
    (eq : ∀ s ∈ uIcc a b, raw s = window a b s * f s + flux s) :
    (∫ s in a..b, window a b s * f s) = 0 := by
  obtain ⟨K, same, dk⟩ := data.comparison
  obtain ⟨J, endsJ, dj⟩ := data.divergence
  have hv : (∫ s in a..b, displaced L U a b q s) = 0 :=
    stat.2 a b (fun _ h => sub h) _ _ (fun s h => (data.regular s h).hasDerivAt)
      (by simp [displacement,(ends a b).1]) (by simp [displacement,(ends a b).2.1]) data.finite
  have comp := intervalIntegral.integral_eq_sub_of_hasDerivAt dk (data.bulk.sub data.finite)
  rw [intervalIntegral.integral_sub data.bulk data.finite, hv, same, sub_self, sub_zero] at comp
  have div := intervalIntegral.integral_eq_sub_of_hasDerivAt dj data.boundary
  rw [endsJ, sub_self] at div
  rw [intervalIntegral.integral_congr (g := fun s => raw s - flux s)
    (fun s h => by dsimp; rw [eq s h,add_sub_cancel_right]),
    intervalIntegral.integral_sub data.bulk data.boundary, comp, div, sub_self]

end Gravity.TimeTest
