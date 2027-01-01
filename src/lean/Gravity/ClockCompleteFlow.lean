module
public import Gravity.SpinExistence

/-! Complete autonomous flows for the compactly supported symbol
velocities. One local time works throughout the support and points
outside it are fixed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFlow
open Filter Set Topology Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : E → E} {X : ℝ → E → E}

open SpinExistence (ExistsOn)
theorem extend (d : ContDiff ℝ ∞ v) (k : HasCompactSupport v) (x : E) (T : ℝ) :
    ExistsOn v x T := by
  obtain ⟨δ,b,h⟩ := SpinExistence.localTime
    (fun _ _ => (d.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt) k
  have step (y : E) : ExistsOn v y δ := by
    by_cases a : y ∈ tsupport v
    · exact h _ a
    refine ⟨fun _ => y,rfl,fun t _ => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport a]
    exact hasDerivAt_const _ _
  have grow (n : ℕ) : ExistsOn v x (n*δ) := by
    induction n with
    | zero =>
      obtain ⟨q,r,l⟩ := step x
      exact ⟨q,r,fun t ht => l _ (ht.trans (by simpa using b.le))⟩
    | succ n ih =>
      obtain ⟨q,r,l⟩ := ih
      rw [Nat.cast_succ,add_mul,one_mul]
      exact SpinExistence.extend (good := fun _ => True) b (by positivity)
        (fun y _ => step y) q r l (fun _ _ => trivial)
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  obtain ⟨q,r,l⟩ := grow n
  exact ⟨q,r,fun t ht => l _ (ht.trans ((div_lt_iff₀ b).mp hn).le)⟩

theorem unique {f g : ℝ → E} {T t : ℝ} (d : ContDiff ℝ ∞ v)
    (a : ∀ t, |t| ≤ T → HasDerivAt f (v (f t)) t)
    (b : ∀ t, |t| ≤ T → HasDerivAt g (v (g t)) t)
    (e : f 0 = g 0) (ht : |t| ≤ T) : f t = g t := by
  have p := (abs_nonneg t).trans ht
  let I : Slab := ⟨-T,T,neg_nonpos.mpr p,p⟩
  have cf : ContinuousOn f I.closed := fun r hr => (a r (abs_le.mpr hr)).continuousAt.continuousWithinAt
  have cg : ContinuousOn g I.closed := fun r hr => (b r (abs_le.mpr hr)).continuousAt.continuousWithinAt
  obtain ⟨r,u⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  obtain ⟨s,w⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  obtain ⟨K,l⟩ := d.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : E) (max r s)) (isCompact_closedBall _ _)
  have z := SpinDynamics.both (T := I) (F := f-g) (G := fun x => v (f x) - v (g x))
    K.coe_nonneg (fun x hx => (a x (abs_le.mpr hx)).sub (b x (abs_le.mpr hx))) (fun x hx => by
      have m : f x ∈ closedBall (0:E) (max r s) := by
        simpa [mem_closedBall] using (u x hx).trans (le_max_left r s)
      have n : g x ∈ closedBall (0:E) (max r s) := by
        simpa [mem_closedBall] using (w x hx).trans (le_max_right r s)
      simpa only [dist_eq_norm,Pi.sub_apply] using l.dist_le_mul _ m _ n) t (abs_le.mp ht)
  simpa [e,sub_eq_zero] using z

structure Solves (v : E → E) (X : ℝ → E → E) : Prop where
  start : ∀ x, X 0 x = x
  ode : ∀ t x, HasDerivAt (fun s => X s x) (v (X t x)) t

theorem existsFlow (d : ContDiff ℝ ∞ v) (k : HasCompactSupport v) : ∃ X, Solves v X := by
  choose f a b using (extend d k)
  let X := fun (t : ℝ) x => f x (|t|+1) t
  have zero (x : E) : X 0 x = x := a x _
  refine ⟨X,zero,fun t x => ?_⟩
  apply (b x (|t|+1) t (by linarith)).congr_of_eventuallyEq
  filter_upwards [(continuous_abs.continuousAt (x := t)).eventually
    (gt_mem_nhds (show |t| < |t|+1 by linarith))] with s hs
  exact unique (T := min (|s|+1) (|t|+1)) d
    (fun u hu => b x _ u (le_min_iff.mp hu).1) (fun u hu => b x _ u (le_min_iff.mp hu).2)
    ((a x _).trans (a x _).symm) (le_min (by linarith) (le_of_lt hs))

theorem Solves.group (q : Solves v X) (d : ContDiff ℝ ∞ v) (t s : ℝ) (x : E) :
    X (t+s) x = X t (X s x) := by
  apply unique (f := fun r => X (r+s) x) (g := fun r => X r (X s x)) d _
    (fun _ _ => q.ode _ _) (by simp [q.start]) le_rfl
  intro r _
  simpa only [Function.comp_def,one_smul] using! (q.ode (r+s) x).scomp r
    ((hasDerivAt_id' r).add_const s)

theorem Solves.fixed (q : Solves v X) (d : ContDiff ℝ ∞ v) (t : ℝ) {x : E} (e : v x = 0) :
    X t x = x :=
  unique (f := fun r => X r x) (g := fun _ => x) d (fun _ _ => q.ode _ _)
    (fun r _ => by rw [e];exact hasDerivAt_const r x) (q.start x) le_rfl

end Gravity.ClockFlow
