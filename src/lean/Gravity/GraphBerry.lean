module
public import Gravity.GraphProtocol
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
@[expose] public section
namespace Gravity.GraphBerry
open GraphLog GraphState GraphProtocol GraphCoordinates GraphInterference
open Filter
open scoped Matrix.Norms.Operator
open scoped ComplexConjugate Topology ContDiff

variable {ι κ : Type} [Fintype ι] [LinearOrder ι]

theorem osc {f : ℝ → ℝ} {d t : ℝ} (a : HasDerivAt f d t) :
    HasDerivAt (fun r => wave (f r)) (wave (f t) * (-(d:ℂ) * Complex.I)) t := by
  have e : HasDerivAt (fun y => (f y : ℂ)) (d:ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ a
  exact (e.neg.mul_const Complex.I).cexp

theorem polar {p f : ℝ → ℝ} {d t : ℝ} (a : DifferentiableAt ℝ p t) (b : HasDerivAt f d t) :
    let h := fun y => (p y : ℂ) * wave (f y)
    (-(deriv h t * conj (h t)).im = d * (h t * conj (h t)).re) := by
  have c : HasDerivAt (fun y => (p y : ℂ)) ((deriv p t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ a.hasDerivAt
  dsimp only
  rw [(c.fun_mul (osc b)).deriv,map_mul,Complex.conj_ofReal]
  have e : (((deriv p t : ℝ) : ℂ) * wave (f t) + (p t : ℂ) * (wave (f t) *
        (-(d:ℂ) * Complex.I))) * ((p t : ℂ) * conj (wave (f t))) =
      (((deriv p t : ℝ) : ℂ) * (p t : ℂ) - (p t : ℂ)^2 * d * Complex.I) *
        (wave (f t) * conj (wave (f t))) := by ring
  rw [e,mul_mul_mul_comm (p t : ℂ) (wave (f t)),GraphState.unit,mul_one,mul_one]
  simp
  rw [← Complex.ofReal_pow,Complex.ofReal_re,mul_comm,sq]

variable {C : ℝ → Mat ι} {f : ℝ → Label ι → ℝ} {u : Label ι → ℝ} {t : ℝ}

theorem entry (a : DifferentiableAt ℝ C t) (c : Valid (C t)) (b : HasDerivAt f u t)
    (i : ι) (l : Label ι) :
    let h := fun y => state (C y) (f y) i l
    (-(deriv h t * conj (h t)).im = u l * (h t * conj (h t)).re) := by
  by_cases e : i = l.1 ∨ i = l.2
  · simp only [state,e,ite_true]
    have v : DifferentiableAt ℝ (fun y => Real.sqrt (mass (C y) l)) t := by
      rcases le_or_gt l.1 l.2 with k|k
      · exact ((massSmooth (C t) l).differentiableAt (by simp) |>.comp t a).sqrt (pos c k).ne'
      simp only [mass,k.ne',k.not_gt,ite_false]
      exact differentiableAt_const _
    have w : HasDerivAt (fun y => f y l) (u l) t :=
      (ContinuousLinearMap.proj l : (Label ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ b
    exact polar v w
  simp [state,e]

def inner (ψ : ℝ → Slot ι → ℂ) (t : ℝ) :=
  ∑ i, ∑ l, deriv (fun y => ψ y (i,l)) t * conj (ψ t (i,l))

theorem imag (a : DifferentiableAt ℝ C t) (c : Valid (C t)) (b : HasDerivAt f u t) :
    -(inner (fun y i => state (C y) (f y) i.1 i.2) t).im = prob (C t) ⬝ᵥ u := by
  simp only [inner,Complex.im_sum,← Finset.sum_neg_distrib,entry a c b,dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← Finset.mul_sum,← Complex.re_sum,branch c,Complex.ofReal_re,mul_comm]

omit [LinearOrder ι] in
theorem real {ψ : ℝ → Slot ι → ℂ} (a : ∀ i, DifferentiableAt ℝ (fun y => ψ y i) t)
    (e : ∀ᶠ y in 𝓝 t, (∑ i, ∑ l, ψ y (i,l) * conj (ψ y (i,l))) = 1) :
    (inner ψ t).re = 0 := by
  have b (i : Slot ι) : HasDerivAt (fun y => conj (ψ y i))
      (conj (deriv (fun y => ψ y i) t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (a i).hasDerivAt
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (a (i,l)).hasDerivAt.fun_mul (b (i,l))
  have m := h.unique ((hasDerivAt_const t (1:ℂ)).congr_of_eventuallyEq e)
  simp only [Finset.sum_add_distrib] at m
  have d : inner ψ t + conj (inner ψ t) = 0 := by
    simp only [inner,map_sum,map_mul,starRingEnd_self_apply,mul_comm (conj (deriv _ _))]
    exact m
  exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp ((Complex.add_conj _).symm.trans d))).resolve_left
    (by norm_num)


theorem berry (a : DifferentiableAt ℝ C t) (c : ∀ᶠ y in 𝓝 t, Valid (C y))
    (b : HasDerivAt f u t) :
    Complex.I * inner (fun y i => state (C y) (f y) i.1 i.2) t = ↑(prob (C t) ⬝ᵥ u) := by
  let ψ := fun y (i : Slot ι) => state (C y) (f y) i.1 i.2
  have d (i : Slot ι) : DifferentiableAt ℝ (fun y => ψ y i) t :=
    DifferentiableAt.comp (𝕜 := ℝ) t (f := fun x => (C x,f x))
      (g := fun z : Mat ι × (Label ι → ℝ) => state z.1 z.2 i.1 i.2)
      ((stateSmooth c.self_of_nhds (f t) i.1 i.2).differentiableAt (by simp))
      (a.prodMk b.differentiableAt)
  have r : (inner ψ t).re = 0 :=
    real d (c.mono fun y h => normalizedState h (f y))
  apply Complex.ext
  · simpa using (imag a c.self_of_nhds b)
  simpa using r

end Gravity.GraphBerry
