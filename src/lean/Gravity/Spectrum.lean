module
public import Gravity.Information
public import Gravity.Readout
public import Mathlib.Tactic.FinCases

noncomputable section
@[expose] public section
namespace Gravity.Spectrum
open Real

/-- A strictly positive, normalized finite spectrum, with repeated entries allowed. -/
structure Law (n : ℕ) where
  p : Fin n → ℝ
  pos : ∀ i, 0 < p i
  prob : ∑ i, p i = 1

abbrev Rule := (n : ℕ) → Law n → Fin n → ℝ

def partner (r : ℝ) (hr : r > 0) : Law 2 where
  p := ![1/(1+r), r/(1+r)]
  pos := by intro i; fin_cases i <;> simp <;> positivity
  prob := by simp [Fin.sum_univ_two]; field_simp

def triple (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : Law 3 where
  p := ![r*s/(r*s+s+1),s/(r*s+s+1),1/(r*s+s+1)]
  pos := by intro i; fin_cases i <;> simp <;> positivity
  prob := by simp [Fin.sum_univ_three]; field_simp

/-- Scalarity on a degenerate product eigenspace, after cancelling the common
shift in the tensor-additivity law. No ratio dependence assumed of the rule. -/
def Compatible (K : Rule) := ∀ (n m : ℕ) (p : Law n) (q : Law m)
    (i j : Fin n) (a b : Fin m), p.p i*q.p a = p.p j*q.p b →
      K n p i + K m q a = K n p j + K m q b

def gap (K : Rule) (r : ℝ) : ℝ :=
  if h : 0 < r then K 2 (partner r h) 1 - K 2 (partner r h) 0 else 0

theorem ratio (K : Rule) (h : Compatible K) {n : ℕ} (p : Law n)
    (i j : Fin n) (r : ℝ) (hr : 0 < r) (e : p.p i = r*p.p j) :
    gap K r = K n p i - K n p j := by
  rw [gap, dite_eq_left hr]
  have eq := h n 2 p (partner r hr) i j 0 1 (by simp [partner,e]; ring)
  linarith

theorem additive (K : Rule) (h : Compatible K) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    gap K (r*s) = gap K r + gap K s := by
  let p := triple r s hr hs
  rw [ratio K h p 0 2 (r*s) (by positivity) (by simp [p,triple];ring),
      ratio K h p 0 1 r hr (by simp [p,triple]; ring),
      ratio K h p 1 2 s hs (by simp [p,triple];ring)]
  ring

/-- A single positive coefficient works in every dimension, including all
multiplicities. Continuity and sign need only be imposed on binary probes. -/
theorem spectralLaw (K : Rule) (h : Compatible K)
    (cont : Continuous fun x => gap K (exp x)) (order : gap K (exp 1) < 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (n : ℕ) (p : Law n), ∃ c : ℝ,
      ∀ i, K n p i = -σ*log (p.p i)+c := by
  refine ⟨-gap K (exp 1), neg_pos.mpr order, ?_⟩
  intro n p
  have hn : 0 < n := by
    by_contra! e
    obtain rfl := Nat.eq_zero_of_le_zero e
    simpa using p.prob
  let j : Fin n := ⟨0,hn⟩
  refine ⟨K n p j - gap K (exp 1)*log (p.p j), ?_⟩
  intro i
  have hi := p.pos i
  have hj := p.pos j
  have a := Information.logGap (gap K) cont (additive K h) (p.p i / p.p j) (by positivity)
  rw [ratio K h p i j _ (by positivity) (by field_simp),
    log_div hi.ne' hj.ne'] at a
  linear_combination a

end Gravity.Spectrum
