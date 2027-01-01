module
public import Gravity.ClockSpan

/-! The kinetic classification from smeared closure. It is enough to
test the analytic conformal solutions and a single live chart.
No arbitrary-jet existence theorem is assumed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

theorem extendResponse {f : X → ℝ} {x : X} {b c e : ℝ}
    (test : ∀ w, available w → ∀ S g, compatible w x S g → ∀ i,
      response f b c e x (fun j => w j • S) (fun j => g*w j) i = 0)
    (T : I → X) (u : I → ℝ) (ht : admissible x T u) (i : I) :
    response f b c e x T u i = 0 := by
  let D := fun a j => fderiv ℝ (R f b e a j) x
  let r := D 0 0 (E 0 0)
  have sym (a j : I) : D a j = D j a := by
    have h : R f b e a j = R f b e j a := by
      funext z
      simp only [R, K, swap a j, eq_comm (a := a) (b := j)]
    unfold D
    rw [h]
  have jac : ∀ a j S, fderiv ℝ (R f b e a j) x S = r * S (slot a j) := by
    apply planeJacobian D sym
    intro w av S hs k
    simpa [response,D] using test w av S 0 (by intro j; simp [hs]) k
  have eq (j : I) : r * (x 6/2) * unit j i +
      e * (trK f x * unit j i - 2*K f i j x) + 2*c*V f x * unit j i = 0 := by
    let S := (x 6/2) • E j j
    have comp : compatible (unit j) x S 1 := by
      intro k
      rw [contractUnit]
      simp [S,diagColumn]
    have v := test _ (availUnit j) S 1 comp i
    simp only [response,jac,Pi.smul_apply,smul_eq_mul,one_mul] at v
    simpa [S,unit,Pi.single_apply,ite_mul,mul_ite,E,column,mul_assoc] using v
  have sum := Finset.sum_eq_zero (s := Finset.univ) (f := fun j =>
    (r * (x 6/2) * unit j i + e * (trK f x * unit j i - 2*K f i j x) +
       2*c*V f x * unit j i) * u j) (fun j _ => by rw [eq,zero_mul])
  simp only [add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at sum
  simp [unit, Pi.single_apply,ite_mul] at sum
  unfold response
  simp only [jac, ← Finset.mul_sum]
  change r * divP T i + _ + _ = _
  linarith [congrArg (r * ·) (ht i)]

theorem classify {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0) (closed : weak Ω f b c e U)
    (live : ∃ q : Chart, q.smooth ∧ q.center ∈ Ω ∧ q.closed f b c e ∧
      V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      ∀ x ∈ Ω, ∀ (T : I → X) (u : I → ℝ) i, response f b c e x T u i =
        b*A*(2*divP T i - x 6*u i) := by
  obtain ⟨q,sq,qx,w,v,i,g⟩ := live
  let tests := fun x T u => ((b ≠ 0 ∨ e ≠ 0) ∧ x ∈ Ω ∧ admissible x T u) ∨
    (x = q.center ∧ T = q.jet ∧ u = q.slope)
  refine ClockKinetic.classify op con hz (fun x hx => (reg x hx).contDiffAt) even nd hc tests
    (fun used _ hx _ _ a => .inl ⟨used,hx,a⟩) ⟨_,_,_,i,.inr ⟨rfl,rfl,rfl⟩,v,g⟩ ?_
  rintro x T u (⟨used,hx,a⟩|⟨rfl,rfl,rfl⟩)
  · exact extendResponse (fun _ av _ _ h =>
      rankOne op con hz reg nd used closed av hx h) T u a
  · exact q.read (reg _ qx).contDiffAt sq w

end Plane
end Gravity.ClockKinetic
