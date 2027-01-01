module
public import Gravity.ClockPotentialExtension

/-! The integrated law has no driving term at any positive degree
except two. The vanishing test on the right is a consequence. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable [FiniteDimensional ℝ B] {Ω : Set B}

omit [FiniteDimensional ℝ B] in
theorem cancel {J : Prolongation B} (p : prolongs π J) {N M : Patch → ℝ} {v : Patch → X}
    (n : smooth N) (m : smooth M) (a : ContDiff ℝ ∞ v) (x : Patch) :
    (π (J.exchange N M v x)).1 = 0 := by
  simp only [Prolongation.exchange,Pi.sub_apply,Pi.smul_apply',map_sub,map_smul,
    p _ (n.smul a),p _ (m.smul a),Prod.fst_sub,Prod.smul_fst,derivatives,
    smul_comm (M x) (N x),sub_self]

namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) {z : B}
include r op

theorem kernel (m : Model π C H q) (inside : ∀ x, q.b x ∈ Ω)
    (k : ℕ) (hne : k ≠ 2)
    (lower : ∀ i < k, i ≠ 0 → i ≠ 2 → ∀ z ∈ Ω, ∀ v, slice (scaled H) i (z,v) = 0) :
    q.g.silent (slice (scaled H) k) q.b q.O := by
  obtain ⟨W,h,u⟩ := m.configuration
  intro v d compact N M n l
  obtain ⟨ρ,p,c,e⟩ := coverExists n.2.1 l.2.1 (q.g.compactShift n.2.1 M)
  have z := q.J.closing h q.smooth (u N M n l) e d compact
  have eq := integratedLaw p c (F := scaled H) (base := fun y => (q.b y,v y))
    (fun y _ => smoothScaled (h.regular y) _)
    (q.smooth.prodMk d) ((q.J.regularExchange n.1 l.1 d).prodMk contDiff_const)
    (contDiff_const.prodMk (q.g.smoothShift n.1 l.1)) z k
  apply neg_eq_zero.mp
  unfold testShift
  rw [← integral_neg]
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards with y
  have nil : k.choose 2 * (2:ℝ) * fderiv ℝ (slice (scaled H) (k-2))
      (q.b y,v y) (q.J.exchange N M v y,0) = 0 := by
    by_cases small : k < 2
    · simp [Nat.choose_eq_zero_of_lt small]
    by_cases two : k - 2 = 2
    · rw [two,r.exchangeZero op (inside y) _ _ (cancel m.derivative n.1 l.1 d y),mul_zero]
    have s : slice (scaled H) (k-2) =ᶠ[𝓝 (q.b y,v y)] 0 := by
      filter_upwards [(continuous_fst.tendsto (q.b y,v y)).eventually
        (op.eventually_mem (inside y))] with b hb
      exact lower _ (by omega) (by omega) two b.1 hb b.2
    simp [s.fderiv_eq]
  rw [nil,zero_sub]
  by_cases hy : ρ y = 1
  · rw [hy,one_mul]
  rw [(e y hy).2.2,show ((0,0) : B × X) = 0 from rfl,map_zero,neg_zero,mul_zero]

theorem truncates :
    ∀ k, k ≠ 0 → k ≠ 2 → ∀ z ∈ Ω, ∀ v, slice (scaled H) k (z,v) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro pos ne z hz v
    apply extendSlope (r.nonzero hz) op (f := fun y => slice (scaled H) k (y,v)) hz
      ((sliceSmooth (smoothScaled (r.regular hz) v) k).continuousAt.comp
        (f := fun y : B => (y,v)) (continuousAt_id.prodMk_nhds continuousAt_const))
    intro y hy nz
    obtain ⟨p,e,inside,m,a⟩ := r y hy
    rw [← e] at nz ⊢
    have d := p.regular m.configuration
    have coeff (x : Patch) (u : X) :
        slice (scaled H) k (p.b x,u) = radial k (lagrangian (H (p.b x))) u :=
      stageEq (smoothScaled (d x) u) k
    have symm (x : Patch) (u : X) :
        slice (scaled H) k (p.b x,-u) = slice (scaled H) k (p.b x,u) := by
      rw [coeff,coeff]
      exact evenRadial (evenLegendre (d x).analytic (d x).even (d x).hessian) _ _
    rw [p.g.inject p.smooth (fun x w => sliceSmooth (smoothScaled (d x) w) k)
      (r.kernel op m inside k ne ih) p.opened p.inside symm (live a nz) v,coeff]
    cases k with
    | zero => contradiction
    | succ j => exact radialOrigin _ j

end chartRange
end Potential
end Gravity.ClockRecursion
