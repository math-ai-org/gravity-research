module
public import Gravity.HamiltonLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Legendre transformation on spaces of Cauchy data. Keeping the
configuration space separate from the velocity space permits a loss
of one spatial derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.LegendreFlow
open Set MeasureTheory
open scoped Interval

structure Model (E Q P W : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  position : E →L[ℝ] Q
  momentum : E →L[ℝ] P
  onto : ∀ x p, ∃ y, position y = x ∧ momentum y = p
  incl : Q →L[ℝ] W
  pair : P →L[ℝ] W →L[ℝ] ℝ
  separate : ∀ u v, (∀ p, pair p u = pair p v) → u = v
  velocity : E → W
  lagrangian : Q × W → ℝ

variable {E Q P W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (L : Model E Q P W)

def args (x : E) := (L.position x, L.velocity x)
def energy (x : E) := L.pair (L.momentum x) (L.velocity x) - L.lagrangian (args L x)
def variation (x : E) := fderiv ℝ L.lagrangian (args L x)
def omega (x y : E) :=
  L.pair (L.momentum y) (L.incl (L.position x)) - L.pair (L.momentum x) (L.incl (L.position y))

structure Regular (x : E) : Prop where
  dv : DifferentiableAt ℝ L.velocity x
  dl : DifferentiableAt ℝ L.lagrangian (args L x)
  momentum : ∀ w, variation L x (0,w) = L.pair (L.momentum x) w

theorem derivative {x : E} (reg : Regular L x) (y : E) :
    fderiv ℝ (energy L) x y = L.pair (L.momentum y) (L.velocity x) -
      variation L x (L.position y,0) := by
  let u (s : ℝ) := x + s • y
  have h₀ : u 0 = x := by simp [u]
  have h : HasDerivAt u y 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have dv : DifferentiableAt ℝ L.velocity (u 0) := h₀.symm ▸ reg.dv
  have dl : DifferentiableAt ℝ L.lagrangian (args L (u 0)) := by rw [h₀]; exact reg.dl
  have dH : DifferentiableAt ℝ (energy L) (u 0) := by
    have dq := L.position.differentiableAt (x := u 0)
    have dp := (L.pair.comp L.momentum).differentiableAt (x := u 0)
    exact (dp.clm_apply dv).sub (dl.comp (u 0) (dq.prodMk dv))
  have v := dv.hasFDerivAt.comp_hasDerivAt 0 h
  have p := (L.pair.comp L.momentum).hasFDerivAt.comp_hasDerivAt 0 h
  have q := L.position.hasFDerivAt.comp_hasDerivAt 0 h
  have l := dl.hasFDerivAt.comp_hasDerivAt 0 (q.prodMk v)
  have eq := (dH.hasFDerivAt.comp_hasDerivAt 0 h).unique ((p.clm_apply v).sub l)
  let w := fderiv ℝ L.velocity (u 0) y
  change fderiv ℝ (energy L) (u 0) y = L.pair (L.momentum y) (L.velocity (u 0)) +
    L.pair (L.momentum (u 0)) w - variation L (u 0) (L.position y,w) at eq
  rw [h₀, show (L.position y,w) = (L.position y,0) + ((0:Q),w) by simp,
    map_add, reg.momentum] at eq
  linarith

theorem euler {x v : E} (reg : Regular L x)
    (ham : ∀ y, omega L v y = fderiv ℝ (energy L) x y) :
    L.incl (L.position v) = L.velocity x ∧
      ∀ a, variation L x (a,0) = L.pair (L.momentum v) (L.incl a) := by
  have e (a : Q) (p : P) : L.pair p (L.incl (L.position v)) -
      L.pair (L.momentum v) (L.incl a) =
      L.pair p (L.velocity x) - variation L x (a,0) := by
    obtain ⟨y, hq, hp⟩ := L.onto a p
    have h := ham y
    rw [omega, derivative L reg, hq, hp] at h
    exact h
  constructor
  · apply L.separate
    intro p
    simpa [reg.momentum] using e 0 p
  · intro a
    simpa [eq_comm] using e a 0

theorem action {U V : ℝ → E} {Y Y' : ℝ → Q} {a b : ℝ}
    (du : ∀ t ∈ uIcc a b, HasDerivAt U (V t) t)
    (dy : ∀ t ∈ uIcc a b, HasDerivAt Y (Y' t) t)
    (ha : Y a = 0) (hb : Y b = 0)
    (reg : ∀ t ∈ uIcc a b, Regular L (U t))
    (ham : ∀ t ∈ uIcc a b, ∀ w, omega L (V t) w = fderiv ℝ (energy L) (U t) w)
    (finite : IntervalIntegrable (fun t => variation L (U t) (Y t,L.incl (Y' t))) volume a b) :
    (∀ t ∈ uIcc a b, L.incl (L.position (V t)) = L.velocity (U t)) ∧
      ∫ t in a..b, variation L (U t) (Y t,L.incl (Y' t)) = 0 := by
  have eq (t : ℝ) (ht : t ∈ uIcc a b) := euler L (reg t ht) (ham t ht)
  refine ⟨fun t ht => (eq t ht).1, ?_⟩
  let boundary (s : ℝ) := L.pair (L.momentum (U s)) (L.incl (Y s))
  have h (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt boundary (variation L (U t) (Y t,L.incl (Y' t))) t := by
    have dp := (L.pair.comp L.momentum).hasFDerivAt.comp_hasDerivAt t (du t ht)
    have d := L.incl.hasFDerivAt.comp_hasDerivAt t (dy t ht)
    rw [show (Y t,L.incl (Y' t)) = (Y t,0) + ((0:Q),L.incl (Y' t)) by simp,
      map_add, (eq t ht).2, (reg t ht).momentum]
    exact dp.clm_apply d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h finite]
  simp [boundary, ha, hb]

end Gravity.LegendreFlow
