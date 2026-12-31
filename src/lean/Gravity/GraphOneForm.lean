module
public import Gravity.GraphBerry

noncomputable section
@[expose] public section
namespace Gravity.GraphOneForm
open GraphLog GraphState GraphProtocol GraphCoordinates GraphInterference
open Filter
open scoped Matrix.Norms.Operator
open scoped ComplexConjugate Topology ContDiff

variable {ι κ : Type} [Fintype ι] [LinearOrder ι]

open GraphRank
variable [Fintype κ] [DecidableEq κ] {N : Net ι κ} {s : Setting ι}
  {γ : ℝ → Pair κ} {v : Pair κ} {t : ℝ}

def primitive (N : Net ι κ) (s : Setting ι) (z : Pair κ) :=
  s.scale * (probabilities N s z.1 ⬝ᵥ θ N s z)

def Canonical (N : Net ι κ) (s : Setting ι) (z : Pair κ) :=
  ∀ (γ : ℝ → Pair κ) (t : ℝ) (v : Pair κ), γ t = z → HasDerivAt γ v t →
    Complex.I * GraphBerry.inner (target N s ∘ γ) t * s.scale =
      ↑(z.2 ⬝ᵥ v.1 + deriv (primitive N s ∘ γ) t)

theorem recover (a : Ready N s (γ t)) (b : HasDerivAt γ v t) :
    Complex.I * GraphBerry.inner (target N s ∘ γ) t =
      ↑(probabilities N s (γ t).1 ⬝ᵥ deriv (θ N s ∘ γ) t) := by
  obtain ⟨h,k⟩ := immersion a.1 a.2.2.1
  have d : DifferentiableAt ℝ (θ N s) (γ t) :=
    (phaseSmooth h k s.scale (γ t).2).differentiableAt (by simp)
  have g : HasDerivAt (fun y => (γ y).1) v.1 t := b.fst
  have sC := (direct a.1 a.2.2.1.self_of_nhds).2.1
  have c := (sC.differentiableAt (by simp)).comp t g.differentiableAt
  have u := (d.comp t b.differentiableAt).hasDerivAt
  have e := GraphBerry.berry c
    ((g.continuousAt.eventually a.2.2.1).mono fun y m => (direct a.1 m).1) u
  refine e.trans ?_
  apply congrArg Complex.ofReal
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases w : independent s.ref l
  · simp only [probabilities,chart,coords,w,ite_true,Function.comp_apply]
  have z : deriv (θ N s ∘ γ) t l = 0 := by
    have p : HasDerivAt (fun y => θ N s (γ y) l) 0 t := by
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [g.continuousAt.eventually (eventually_eventually_nhds.mpr a.2.2.1)] with y hy
      exact inactive s.ref (source N s) (γ y).1 (γ y).2 s.scale
        ((immersion a.1 hy).1.differentiableAt (by simp)) l w
    exact ((ContinuousLinearMap.proj l :
      (Label ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ u).unique p
  rw [z,mul_zero,mul_zero]

theorem exactForm (a : Ready N s (γ t)) (b : HasDerivAt γ v t) :
    s.scale * (probabilities N s (γ t).1 ⬝ᵥ deriv (θ N s ∘ γ) t) =
      (γ t).2 ⬝ᵥ v.1 + deriv (primitive N s ∘ γ) t := by
  obtain ⟨h,k⟩ := immersion a.1 a.2.2.1
  have d : DifferentiableAt ℝ (θ N s) (γ t) :=
    (phaseSmooth h k s.scale (γ t).2).differentiableAt (by simp)
  have g : HasDerivAt (fun y => (γ y).1) v.1 t := b.fst
  have u := (d.comp t b.differentiableAt).hasDerivAt
  have p := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t g
  let proj := fun l => (ContinuousLinearMap.proj l : (Label ι → ℝ) →L[ℝ] ℝ)
  have r := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
    ((proj l).hasFDerivAt.comp_hasDerivAt _ p).fun_mul
      ((proj l).hasFDerivAt.comp_hasDerivAt _ u)
  have m : deriv (primitive N s ∘ γ) t =
      s.scale * ∑ l, (fderiv ℝ (probabilities N s) (γ t).1 v.1 l * θ N s (γ t) l +
      probabilities N s (γ t).1 l * deriv (θ N s ∘ γ) t l) := (r.const_mul s.scale).deriv
  rw [m,← canonicalPair a]
  simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem canonical {z : Pair κ} (a : Ready N s z) : Canonical N s z := by
  rintro γ t v rfl b
  rw [recover a b,← exactForm a b,Complex.ofReal_mul,mul_comm]

end Gravity.GraphOneForm
