module
public import Gravity.ScalarResponse
public import Gravity.PulseLimit

/-! From energy measurements on evolved spin states to uniqueness
of the metric on a patch. Minimal coupling and the perturbations
that keep the metric data fixed have to be verified for the model. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarReadout
open ScalarResponse ScalarLocalization Filter MeasureTheory LegendreFlow Realization
open SpinContinuum PulseLimit
open scoped Topology

/-- The momentum and gradient of the background field are independent
of the test. The metric is kept fixed during the displacement. -/
def scalar (M : ADM) (b : Profile) (w : Patch → Vec) (p f : Profile) (r : ℝ) (x : Patch) :=
  let y := b x + r * p x
  let k := fun i => w x i + r * grad f x i
  (y^2 * M.C.A x + 2 * (y * ∑ i, M.C.β x i * k i) + quadratic (M.C.D x) k) / 2

theorem cancel (M : ADM) (b : Profile) (w : Patch → Vec) (p f : Profile) (s : ℝ) (x : Patch) :
    scalar M b w p f s x + scalar M b w p f (-s) x - 2 * scalar M b w p f 0 x =
    s^2 * density M.C p f x := by
  have lin (r : ℝ) : (∑ i, M.C.β x i * (w x i + r * grad f x i)) =
      (∑ i, M.C.β x i * w x i) + r * ∑ i, M.C.β x i * grad f x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have quad :
      quadratic (M.C.D x) (fun i => w x i + s * grad f x i) +
      quadratic (M.C.D x) (fun i => w x i + -s * grad f x i) -
      2 * quadratic (M.C.D x) (w x) = 2 * s^2 * quadratic (M.C.D x) (grad f x) := by
    unfold quadratic
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [scalar,density,lin,zero_mul,add_zero]
  linear_combination quad / 2

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, Fintype (σ m)]
  {L : Model E Q P W} {S : Scheme L X σ}
  {D : ∀ m, Device (S.C m) (S.K m) (restricted S m)}
  {Z : ∀ m, ℝ → X m} {x : E} {t : ℝ}

def Coupling (H : E → ℝ) (x : E) (v : Profile → Profile → E)
    (s : Profile → Profile → ℝ) (M : ADM) :=
  ∃ (b : Profile) (w : Patch → Vec) (c : ℝ), ∀ p f, Test p → Test f →
    ∀ r : ℝ, |r| ≤ |s p f| → Integrable (scalar M b w p f r) ∧
    H (x + r • v p f) = c + ∫ y, scalar M b w p f r y

theorem response {H : E → ℝ} {v : Profile → Profile → E} {s : Profile → Profile → ℝ}
    {M : ADM} (law : Coupling H x v s M) {p f : Profile} (hp : Test p) (hf : Test f)
    (hs : s p f ≠ 0) : difference H x (v p f) (s p f) = form M.C p f := by
  obtain ⟨b,w,c,h⟩ := law
  obtain ⟨i,plus⟩ := h p f hp hf (s p f) le_rfl
  obtain ⟨j,minus⟩ := h p f hp hf (-(s p f)) (abs_neg _).le
  obtain ⟨k,atZero⟩ := h p f hp hf 0 (by simp)
  rw [zero_smul,add_zero] at atZero
  have eq := congrArg (fun F : Profile => ∫ y, F y) (funext (cancel M b w p f (s p f)))
  rw [integral_sub (i.fun_add j) (k.const_mul 2), integral_add i j,
    integral_const_mul, integral_const_mul] at eq
  rw [difference,plus,minus,atZero,div_eq_iff (pow_ne_zero 2 hs),form]
  linear_combination eq

/-- The pulse sequence and its allowed nonzero size are fixed before
testing candidate metrics against the measured values. -/
structure Probes (S : Scheme L X σ) (Z : ∀ m, ℝ → X m) (t : ℝ) (x : E) where
  v : Profile → Profile → E
  d : Profile → Profile → ∀ m, X m
  s : Profile → Profile → ℝ
  size : ∀ p f, Test p → Test f → s p f ≠ 0
  approx : ∀ p f, Test p → Test f → Tendsto (fun m => S.embed m (d p f m)) atTop (𝓝 (v p f))
  stay : ∀ p f, Test p → Test f → ∀ᶠ m : ℕ in atTop, ∀ r : ℝ, |r| ≤ |s p f| →
    Z m t + r • d p f m ∈ S.K m
  cont : ∀ p f, Test p → Test f → ∀ r : ℝ, |r| ≤ |s p f| →
    ContinuousAt (energy L) (x + r • v p f)

def Matches (D : ∀ m, Device (S.C m) (S.K m) (restricted S m))
    (P : Probes S Z t x) (M : ADM) :=
  ∀ p f, Test p → Test f →
    Tendsto (second S D Z (P.d p f) t (P.s p f)) order (𝓝 (form M.C p f))

theorem identify (test : Tests S D Z t x) (P : Probes S Z t x) (M : ADM)
    (law : Coupling (energy L) x P.v P.s M) :
    Matches D P M ∧ ∀ N, Matches D P N → M.N = N.N ∧ M.C.β = N.C.β ∧ M.q = N.q := by
  have measured : Matches D P M := by
    intro p f hp hf
    rw [← response law hp hf (P.size p f hp hf)]
    exact test _ _ _ (P.size p f hp hf) (P.approx p f hp hf) (P.stay p f hp hf) (P.cont p f hp hf)
  let _ := proper
  exact ⟨measured, fun N hn => recover M N
    (fun p f hp hf => tendsto_nhds_unique (measured p f hp hf) (hn p f hp hf))⟩

end Gravity.ScalarReadout
