module
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Gravity.Canonical
public import Gravity.Composition
public import Gravity.HarmonicJets

/-! Generator selection and clock rates in Appendix J, together with the
separate lattice note. Its null balance argument takes the balance, modular
Hamiltonian, entropy density and Raychaudhuri equation as inputs. -/
noncomputable section
@[expose] public section
namespace Gravity.Equilibrium
open HarmonicJets

def quad (S : Two) (k : Vec) := ∑ a, ∑ b, S a b * k a * k b

def Null (k : Vec) : Prop := quad η k = 0

/-- A symmetric form that vanishes on every null vector is a multiple
of the metric. The proof uses the nine directions of Appendix H. -/
theorem nullCone (S : Two) (sym : ∀ a b, S a b = S b a)
    (test : ∀ k, Null k → quad S k = 0) :
    ∀ a b, S a b = -S 0 0 * η a b := by
  have run (t x y z : ℝ) (h : -t^2+x^2+y^2+z^2 = 0) :
      S 0 0*t^2 + S 1 1*x^2 + S 2 2*y^2 + S 3 3*z^2 + 2*S 0 1*t*x + 2*S 0 2*t*y
        + 2*S 0 3*t*z + 2*S 1 2*x*y + 2*S 1 3*x*z + 2*S 2 3*y*z = 0 := by
    have e := test ![t,x,y,z] (by
      simp [Null, quad, η, sign, Fin.sum_univ_four]
      linarith)
    simp [quad, Fin.sum_univ_four] at e
    rw [sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2] at e
    linarith
  have xp := run 1 1 0 0 (by norm_num)
  have xm := run 1 (-1) 0 0 (by norm_num)
  have yp := run 1 0 1 0 (by norm_num)
  have ym := run 1 0 (-1) 0 (by norm_num)
  have zp := run 1 0 0 1 (by norm_num)
  have zm := run 1 0 0 (-1) (by norm_num)
  have xy := run 5 3 4 0 (by norm_num)
  have xz := run 5 3 0 4 (by norm_num)
  have yz := run 5 0 3 4 (by norm_num)
  obtain ⟨h1,h2,d1,d2,h12⟩ := Composition.nullPair (S 0 0) (S 0 1) (S 0 2) (S 1 1) (S 1 2) (S 2 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨_,h3,_,d3,h13⟩ := Composition.nullPair (S 0 0) (S 0 1) (S 0 3) (S 1 1) (S 1 3) (S 3 3)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨_,_,_,_,h23⟩ := Composition.nullPair (S 0 0) (S 0 2) (S 0 3) (S 2 2) (S 2 3) (S 3 3)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [η, sign, h1, h2, h3, h12, h13, h23, d1, d2, d3, sym 1 0, sym 2 0, sym 3 0,
      sym 2 1, sym 3 1, sym 3 2]

/-- At a cut without expansion or shear, A''/A = -Ric(k,k). Balance
with the coherent-state relative entropy fixes Ricci up to the metric. -/
theorem balance (Ric : Two) (u : Vec) (s : ℝ) (hs : s ≠ 0)
    (sym : ∀ a b, Ric a b = Ric b a)
    (test : ∀ k, Null k → s * (-quad Ric k) + 2*Real.pi*(∑ a, u a * k a)^2 = 0) :
    ∃ f, ∀ a b, Ric a b = 2*Real.pi/s * (u a*u b) + f * η a b := by
  refine ⟨-(Ric 0 0 - 2*Real.pi/s * (u 0*u 0)), fun a b => ?_⟩
  have e := nullCone (fun a b => Ric a b - 2*Real.pi/s*(u a*u b))
    (fun a b => by rw [sym a b, mul_comm (u a)]) (fun k hk => ?_) a b
  · linarith
  have t := test k hk
  have split : quad (fun a b => Ric a b - 2*Real.pi/s*(u a*u b)) k =
      quad Ric k - 2*Real.pi/s*(∑ a, u a*k a)^2 := by
    simp only [quad, Fin.sum_univ_four]
    ring
  rw [split]
  field_simp
  linarith

/-- The entropy of a coherent state equals that of the vacuum. Balance
with the entropy change alone would remove the matter source. -/
theorem entropyOnly (Ric : Two) (s : ℝ) (hs : s ≠ 0)
    (sym : ∀ a b, Ric a b = Ric b a)
    (test : ∀ k, Null k → s * (-quad Ric k) = 0) :
    ∀ a b, Ric a b = -Ric 0 0 * η a b :=
  nullCone Ric sym fun k hk => by
    have h := (mul_eq_zero.mp (test k hk)).resolve_left hs
    linarith

/-- The gradient of the undetermined trace term is the scalar source.
The jets are taken in a normal frame, as in `HarmonicJets`. -/
theorem potential {h : Five} (s : Third h) (p df : Vec) (H : Two) (c : ℝ)
    (sym : ∀ a b, H a b = H b a)
    (field : ∀ r a b, ricci (h r) a b = c * productJet p H r a b + df r * η a b) (b : Index) :
    c * (tr H * p b) = df b := by
  have e := bianchi s b
  have t := stressDivergence p H sym b
  have trace : tr η = 4 := by
    simp [tr, η, sign, Fin.sum_univ_four]
    norm_num
  have split (r a : Index) : reverse (ricci (h r)) a b =
      c * reverse (productJet p H r) a b - η a b * df r := by
    have q : tr (ricci (h r)) = c * tr (productJet p H r) + df r * tr η := by
      simp only [tr, field, Fin.sum_univ_four]
      ring
    simp only [reverse, q, trace, field]
    ring
  unfold div at e t
  simp only [split, mul_sub, Finset.sum_sub_distrib, mul_left_comm (sign _) c,
    ← Finset.mul_sum] at e
  rw [t, contraction df b] at e
  linarith

/-- A constant trace term gives the scalar wave equation wherever the
gradient is nonzero. -/
theorem waveEquation {h : Five} (s : Third h) (p : Vec) (H : Two) (c : ℝ) (hc : c ≠ 0)
    (sym : ∀ a b, H a b = H b a)
    (field : ∀ r a b, ricci (h r) a b = c * productJet p H r a b)
    (b : Index) (hp : p b ≠ 0) : tr H = 0 := by
  have e := potential s p (fun _ => 0) H c sym (fun r a b => by rw [field]; ring) b
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc)).resolve_right hp

/-- Stationarity under traceless variations in a Euclidean frame leaves
only a multiple of the metric. -/
theorem tracefree (S : Two) (sym : ∀ a b, S a b = S b a)
    (test : ∀ h : Two, (∀ a b, h a b = h b a) → ∑ a, h a a = 0 →
      ∑ a, ∑ b, h a b * S a b = 0) :
    ∀ a b, S a b = if a = b then S 0 0 else 0 := by
  intro a b
  by_cases e : a = b
  · subst e
    rw [ite_eq_left rfl]
    have t := test (fun i j => (if i = a ∧ j = a then 1 else 0) - (if i = 0 ∧ j = 0 then 1 else 0))
      (by intro i j; simp only [and_comm]) (by simp [Finset.sum_sub_distrib])
    simp [sub_mul, Finset.sum_sub_distrib, ite_and] at t
    linarith
  · rw [ite_eq_right e]
    have t := test (fun i j => (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0))
      (by intro i j; simp only [and_comm, add_comm])
      (by
        rw [Finset.sum_add_distrib]
        have z (i : Index) : ¬(i = a ∧ i = b) := fun h => e (h.1.symm.trans h.2)
        have y (i : Index) : ¬(i = b ∧ i = a) := fun h => e (h.2.symm.trans h.1)
        simp [z, y])
    simp [add_mul, Finset.sum_add_distrib, ite_and] at t
    linarith [sym a b]

/-- With the scalar equation the trace term is locally constant. It is
an integration constant when the volume element is fixed. -/
theorem multiplier {h : Five} (s : Third h) (p df : Vec) (H : Two) (c : ℝ)
    (sym : ∀ a b, H a b = H b a) (scalar : tr H = 0)
    (field : ∀ r a b, ricci (h r) a b = c * productJet p H r a b + df r * η a b) :
    df = 0 := by
  funext b
  rw [← potential s p df H c sym field b, scalar]
  simp

/-- The entropy density fixes the scale left free in Section 2. -/
theorem scale (s B : ℝ) (hs : s ≠ 0) (hB : B ≠ 0) :
    2*Real.pi/s = 1/(2*B) ↔ s = 4*Real.pi*B := by
  constructor <;> intro h
  · field_simp at h
    linarith
  · subst h
    field_simp
    norm_num

/-- With a fixed area the same relative entropy violates the balance
wherever the flux is nonzero. -/
theorem fixedArea (s : ℝ) (u k : Vec) (flux : ∑ a, u a * k a ≠ 0) :
    s * 0 + 2*Real.pi*(∑ a, u a * k a)^2 ≠ 0 := by
  rw [mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 flux)

/-- A solution with coupling c balances an entropy density s at a
null direction with nonzero flux exactly when c = 2π/s. -/
theorem couplingFixed (Ric : Two) (u k : Vec) (s c f : ℝ) (hs : s ≠ 0) (hk : Null k)
    (field : ∀ a b, Ric a b = c * (u a*u b) + f * η a b)
    (flux : ∑ a, u a * k a ≠ 0) :
    s * (-quad Ric k) + 2*Real.pi*(∑ a, u a * k a)^2 = 0 ↔ c = 2*Real.pi/s := by
  have e : quad Ric k = c * (∑ a, u a*k a)^2 := by
    have split : quad Ric k = c * (∑ a, u a*k a)^2 + f * quad η k := by
      simp only [quad, field, Fin.sum_univ_four]
      ring
    rw [split, show quad η k = 0 from hk, mul_zero, add_zero]
  have factor : s * (-quad Ric k) + 2*Real.pi*(∑ a, u a * k a)^2 =
      (2*Real.pi - s*c) * (∑ a, u a * k a)^2 := by rw [e]; ring
  rw [factor, mul_eq_zero, or_iff_left (pow_ne_zero 2 flux), eq_div_iff hs]
  constructor <;> intro h <;> linarith

/-- Energy above the ground state excludes the Einstein response to
expansion with a positive curvature coefficient. -/
theorem expansionSign (E E₀ V B r : ℝ) (hV : 0 < V) (hr : r ≠ 0)
    (ground : E₀ ≤ E) (response : E = E₀ - 6*B*r^2*V) : B ≤ 0 := by
  have p : 0 < r^2*V := mul_pos (sq_pos_of_ne_zero hr) hV
  by_contra h
  have := mul_pos (not_le.mp h) p
  nlinarith

/-- The second-order adiabatic energy is nonnegative. -/
theorem adiabatic {ι : Type} [Fintype ι] (c Δ : ι → ℝ) (gap : ∀ n, 0 < Δ n) :
    0 ≤ ∑ n, c n^2 / Δ n^3 :=
  Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (pow_pos (gap n) 3).le

/-- A nonnegative response on diagonal velocities cannot equal the
Einstein form, whose shear and trace have opposite signs. -/
theorem noKineticMatch (M : (Fin 3 → ℝ) → ℝ) (B : ℝ) (pos : ∀ K, 0 ≤ M K)
    (same : ∀ K, M K = B * (∑ i, K i^2 - (∑ i, K i)^2)) : B = 0 := by
  have shear := pos ![1,-1,0]
  have trace := pos ![1,1,1]
  rw [same] at shear trace
  simp [Fin.sum_univ_three] at shear trace
  norm_num at shear trace
  linarith

/-- Pointwise matching for Theorem J.1. The coefficients depend on the
scalar value s. T is the gradient of the velocity K, u the gradient of the
scalar, w the gradient of its velocity V. A solution of the closing relation
for every jet has the Einstein trace coefficient and fixed couplings. -/
theorem kineticMatch (α β γ ζ b c e : ℝ → ℝ)
    (match_ : ∀ (s : ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
      (u w : Fin 3 → ℝ) (V : ℝ), (∀ k i j, T k i j = T k j i) → (∀ i j, K i j = K j i) →
      ∀ i,
      -(2*α s*(∑ j, T j i j) + 2*deriv α s*(∑ j, K i j*u j)
        + 2*β s*(∑ j, T i j j) + 2*deriv β s*(∑ j, K j j)*u i
        + γ s*w i + deriv γ s*V*u i) + (γ s*(∑ j, K j j) + ζ s*V)*u i =
      -(2*b s*((∑ j, T j i j) - ∑ j, T i j j)
        - 2*deriv b s*((∑ j, K i j*u j) - (∑ j, K j j)*u i)
        + e s*((∑ j, K j j)*u i - 2*∑ j, K i j*u j)
        + e s*w i - deriv e s*V*u i + 2*c s*V*u i)) :
    α = b ∧ β = (fun s => -b s) ∧ γ = e ∧ (∀ s, e s = -2*deriv b s) ∧
      ∀ s, ζ s = 2*deriv e s - 2*c s := by
  have ha : α = b := by
    funext s
    have h := match_ s (fun k i j => if k = 1 ∧ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) then 1 else 0)
      (fun _ _ => 0) (fun _ => 0) (fun _ => 0) 0
      (by intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp) (by simp) 0
    simp at h
    linarith
  have hb : β = fun s => -b s := by
    funext s
    have h := match_ s (fun k i j => if k = 0 ∧ i = 1 ∧ j = 1 then 1 else 0)
      (fun _ _ => 0) (fun _ => 0) (fun _ => 0) 0
      (by intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp) (by simp) 0
    simp at h
    linarith
  have hg : γ = e := by
    funext s
    have h := match_ s (fun _ _ _ => 0) (fun _ _ => 0) (fun _ => 0)
      (fun i => if i = 0 then 1 else 0) 0 (by simp) (by simp) 0
    simp at h
    linarith
  subst ha hb hg
  have he (s : ℝ) : γ s = -2*deriv α s := by
    have h := match_ s (fun _ _ _ => 0) (fun i j => if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then 1 else 0)
      (fun i => if i = 1 then 1 else 0) (fun _ => 0) 0 (by simp)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp) 0
    simp at h
    linarith
  refine ⟨rfl, rfl, rfl, he, fun s => ?_⟩
  have h := match_ s (fun _ _ _ => 0) (fun _ _ => 0) (fun i => if i = 0 then 1 else 0)
    (fun _ => 0) 1 (by simp) (by simp) 0
  simp at h
  linarith

/-- The extra term in the momentum reading vanishes for every pair of
lapses only on the momentum constraint. -/
theorem momentumConstraint (H : Fin 3 → ℝ)
    (reading : ∀ (Y : Fin 3 → ℝ) i j, H i*Y j + H j*Y i = 0) : H = 0 := by
  funext i
  have h := reading (fun _ => 1) i i
  simp only [mul_one] at h
  simp only [Pi.zero_apply]
  linarith

/-- With the trace coefficient of Theorem J.1 a positive shear energy
gives the volume a negative one. -/
theorem volumeEnergy (b x h : ℝ) (hx : x ≠ 0) (hh : h ≠ 0)
    (shear : 0 < b*(∑ i, (![x,-x,0] : Fin 3 → ℝ) i^2 - (∑ i, (![x,-x,0] : Fin 3 → ℝ) i)^2)) :
    b*(∑ _i : Fin 3, h^2 - (∑ _i : Fin 3, h)^2) < 0 := by
  simp [Fin.sum_univ_three] at shear
  have p : 0 < x^2 := sq_pos_of_ne_zero hx
  have q : 0 < h^2 := sq_pos_of_ne_zero hh
  have hb : 0 < b := by
    by_contra n
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp n)) p.le]
  simp only [Fin.sum_univ_three]
  nlinarith [mul_pos hb q]

/-- The mixed phase of two generators is bounded by what each of them does
to the state. A state unchanged by both has zero phase. -/
theorem clockBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E) :
    ‖inner ℂ ψ (A (B ψ) - B (A ψ))‖ ≤ 2*(‖A ψ‖*‖B ψ‖) := by
  rw [inner_sub_right, ← hA ψ (B ψ), ← hB ψ (A ψ)]
  have a := norm_inner_le_norm (𝕜 := ℂ) (A ψ) (B ψ)
  have b := norm_inner_le_norm (𝕜 := ℂ) (B ψ) (A ψ)
  have c := norm_sub_le (inner ℂ (A ψ) (B ψ)) (inner ℂ (B ψ) (A ψ))
  nlinarith [mul_comm ‖A ψ‖ ‖B ψ‖]

/-- A linear response to momentum gradients that vanishes whenever the
divergence does is a multiple of the identity on symmetric tensors. -/
theorem divergenceFactor (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (out : ∀ i j k l, M i j k l = M j i k l) (inn : ∀ i j k l, M i j k l = M i j l k)
    (test : ∀ T : Fin 3 → Fin 3 → Fin 3 → ℝ, (∀ j k l, T j k l = T j l k) →
      (∀ k, ∑ j, T j k j = 0) → ∀ i, ∑ j, ∑ k, ∑ l, M i j k l*T j k l = 0) :
    ∀ i j k l, M i j k l = M 0 0 0 0/2*
      ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  have off (i j k l : Fin 3) (h : j ≠ k) (g : j ≠ l) : M i j k l = 0 := by
    have t := test (fun a b c => if a = j ∧ (b = k ∧ c = l ∨ b = l ∧ c = k) then 1 else 0)
      (by intro a b c; congr 1; apply propext; tauto)
      (by
        intro b
        refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
        rintro ⟨rfl, ⟨_, r⟩ | ⟨_, r⟩⟩
        · exact g r
        · exact h r) i
    have s := inn i j k l
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] at h g t s ⊢ <;>
      linarith
  have move (i j m k : Fin 3) (h : j ≠ k) (g : m ≠ k) : M i j j k = M i m m k := by
    have t := test (fun a b c =>
        (if a = j ∧ (b = j ∧ c = k ∨ b = k ∧ c = j) then 1 else 0)
          - (if a = m ∧ (b = m ∧ c = k ∨ b = k ∧ c = m) then 1 else 0))
      (by intro a b c; congr 2 <;> apply propext <;> tauto)
      (by
        intro b
        fin_cases b <;> fin_cases j <;> fin_cases m <;> fin_cases k <;>
          simp at h g ⊢) i
    have s := inn i j j k
    have u := inn i m m k
    fin_cases j <;> fin_cases m <;> fin_cases k <;> simp [Fin.sum_univ_three] at h g t s u ⊢ <;>
      linarith
  have diag (i j k : Fin 3) (h : j ≠ k) : M i k k k = 2*M i j j k := by
    have t := test (fun a b c => (if a = k ∧ b = k ∧ c = k then 1 else 0)
          - (if a = j ∧ (b = j ∧ c = k ∨ b = k ∧ c = j) then 1 else 0))
      (by intro a b c; congr 2 <;> apply propext <;> tauto)
      (by
        intro b
        fin_cases b <;> fin_cases j <;> fin_cases k <;> simp at h ⊢) i
    have s := inn i j j k
    fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] at h t s ⊢ <;> linarith
  -- The mixed entries agree through the symmetry of the output pair.
  have half (i j : Fin 3) (h : i ≠ j) : M i j j i = M i i i i/2 ∧ M j j j j = M i i i i := by
    have a := diag i j i h.symm
    have b := diag j i j h
    have c : M i j j i = M j i i j := by rw [out, inn]
    constructor <;> linarith
  have all (i : Fin 3) : M i i i i = M 0 0 0 0 := by
    by_cases h : (0 : Fin 3) = i
    · rw [← h]
    · exact (half 0 i h).2
  have cross (i k : Fin 3) (h : i ≠ k) : M i i i k = 0 := by
    obtain ⟨j, hj, hk⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by
      revert i k; decide
    rw [move i i j k h hk, out]
    exact off j i j k hj.symm h
  intro i j k l
  by_cases jk : j = k
  · subst jk
    by_cases il : i = l
    · subst il
      by_cases ij : i = j
      · subst ij; simp [all i]; ring
      · have e := (half i j ij).1
        rw [e, all i]; simp [ij]
    · by_cases ij : i = j
      · subst ij; simp [cross i l il, il]
      · rw [out, off j i j l ij il]; simp [il, ij]
  · by_cases jl : j = l
    · subst jl
      by_cases ik : i = k
      · subst ik
        have e := (half i j (Ne.symm jk)).1
        rw [inn, e, all i]; simp [Ne.symm jk]
      · by_cases ij : i = j
        · subst ij; rw [inn, cross i k ik]; simp [ik]
        · rw [out, off j i k j ik ij]; simp [ik, ij]
    · rw [off i j k l jk jl]; simp [jk, jl]

/-- Theorem J.3 for quadratic kinetic terms. No displacement is assumed.
The bracket only has to vanish on gradients that obey the momentum
constraint. T is the gradient of the momentum, P its trace, s the scalar
momentum with gradient w, and u the scalar gradient. -/
theorem jointInvariance (A D E Z b c : ℝ) (hb : b ≠ 0)
    (silent : ∀ (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (u w : Fin 3 → ℝ) (P s : ℝ),
      (∀ k i j, T k i j = T k j i) → (∀ i, 2*∑ j, T j i j = s*u i) → ∀ i,
      2*b*(A*(∑ j, T j i j) - (A+2*D)*(∑ j, T i j j) - E*w i) + 2*c*(E*P+Z*s)*u i = 0) :
    E = 0 ∧ D = -A/2 ∧ b*A = -2*c*Z := by
  have e := silent (fun _ _ _ => 0) (fun _ => 0) (fun i => if i = 0 then 1 else 0) 0 0
    (by simp) (by simp) 0
  have t := silent (fun k i j => if k = 0 ∧ i = 1 ∧ j = 1 then 1 else 0) (fun _ => 0) (fun _ => 0)
    0 0 (by intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp) 0
  have x := silent (fun k i j => if k = 1 ∧ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) then 1/2 else 0)
    (fun i => if i = 0 then 1 else 0) (fun _ => 0) 0 1
    (by intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp [Fin.sum_univ_three]) 0
  simp [hb] at e t x
  subst e
  refine ⟨rfl, by linarith, by linarith⟩

section
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Vary the clock at fixed physical data and fixed translated clock momentum.
The clock-dependent part of the energy on the zero-momentum slice is affine. -/
theorem clockSlope (c₀ c : ℝ) (l : Y →L[ℝ] ℝ) (F : ℝ → Y) (a : Y)
    (h : HasDerivAt F a 0) :
    HasDerivAt (fun u : ℝ => c₀ + u*c + l (F u)) (c + l a) 0 := by
  have j := (hasDerivAt_const (0 : ℝ) l).clm_apply h
  simpa using ((hasDerivAt_const (0 : ℝ) c₀).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const c)).fun_add j

/-- Differentiate the rate in all initial data, including clock momenta.
The last summand survives even when the background momentum is zero. -/
theorem clockDifferential {x : V} {C : V → ℝ} {L : V → Y →L[ℝ] ℝ} {A : V → Y}
    {c : V →L[ℝ] ℝ} {l : V →L[ℝ] Y →L[ℝ] ℝ}
    (base : V → ℝ) (F : V → ℝ → Y) (hF : ∀ z, HasDerivAt (F z) (A z) 0)
    (hc : HasFDerivAt C c x) (hl : HasFDerivAt L l x) (ha : DifferentiableAt ℝ A x)
    (zero : L x = 0) :
    fderiv ℝ (fun z => deriv (fun u => base z + u*C z + L z (F z u)) 0) x =
      c + l.flip (A x) := by
  have slope : (fun z => deriv (fun u => base z + u*C z + L z (F z u)) 0) =
      fun z => C z + L z (A z) :=
    funext fun z => (clockSlope _ _ _ _ _ (hF z)).deriv
  rw [slope]
  simpa [zero] using (hc.fun_add (HasFDerivAt.clm_apply hl ha.hasFDerivAt)).fderiv

/-- C and L are the constraint and clock momentum pulled back to the same
initial phase space. Only the elementary brackets at one time and propagation
of the linearized constraints are hypotheses. The conclusion includes every
cross term of the ADM pulse and the clock rate at two different times. -/
theorem jointClockPairing {T : Type*} (x : V) (J : (V →L[ℝ] ℝ) →ₗ[ℝ] V)
    (C : T → Y → V → ℝ) (L : T → V → Y →L[ℝ] ℝ) (A : T → Y → V → Y)
    (base : T → V → ℝ) (F : T → Y → V → ℝ → Y)
    (hF : ∀ t f z, HasDerivAt (F t f z) (A t f z) 0)
    (c : T → Y → V →L[ℝ] ℝ) (l : T → V →L[ℝ] Y →L[ℝ] ℝ)
    (hc : ∀ t f, HasFDerivAt (C t f) (c t f) x)
    (hl : ∀ t, HasFDerivAt (L t) (l t) x)
    (ha : ∀ t f, DifferentiableAt ℝ (A t f) x) (zero : ∀ t, L t x = 0)
    (cc : ∀ t f g, c t f (J (c t g)) = 0)
    (cl : ∀ t f g, c t f (J ((l t).flip g)) = 0)
    (lc : ∀ t f g, (l t).flip f (J (c t g)) = 0)
    (ll : ∀ t f g, (l t).flip f (J ((l t).flip g)) = 0)
    (propagate : ∀ s t v, (∀ f, c s f v = 0 ∧ (l s).flip f v = 0) →
      ∀ f, c t f v = 0 ∧ (l t).flip f v = 0)
    (s t : T) (y f u g : Y) :
    let d := fun r b a => c r b +
      fderiv ℝ (fun z => deriv (fun u => base r z + u*C r a z + L r z (F r a z u)) 0) x
    d t y f (J (d s u g)) = 0 := by
  intro d
  have split (r : T) (b a : Y) :
      d r b a = c r b + (c r a + (l r).flip (A r a x)) := by
    unfold d
    rw [clockDifferential (base r) (F r a) (hF r a) (hc r a) (hl r) (ha r a) (zero r)]
  have h := propagate s t (J (d s u g)) (by
    intro i
    rw [split]
    simp only [map_add, cc, cl, lc, ll, add_zero, and_self])
  rw [split t]
  let v := J (d s u g)
  change c t y v + (c t f v + (l t).flip (A t f x) v) = 0
  dsimp only [v]
  rw [(h y).1, (h f).1, (h (A t f x)).2, add_zero, add_zero]

end

/-- The covariance of Theorem J.4 is that of a pure state. Here a is the
square root of the regularized Gram matrix, w the symplectic matrix and m the
modulus of a*w*a. The factor 1/4 is absorbed into the units. -/
theorem squeezedPure {R : Type*} [Ring R] (a : Rˣ) (w m : R) (hw : w*w = -1)
    (modulus : m*m = -((a*w*a)*(a*w*a))) (comm : m*(a*w*a) = (a*w*a)*m) :
    (↑a⁻¹*m*↑a⁻¹)*w*(↑a⁻¹*m*↑a⁻¹) = w := by
  set s : R := a*w*a with hs
  set t : R := ↑a⁻¹*w*↑a⁻¹ with ht
  have st : s*t = -1 := by
    calc s*t = a*w*(a*↑a⁻¹)*w*↑a⁻¹ := by simp only [hs, ht, mul_assoc]
      _ = a*(w*w)*↑a⁻¹ := by simp [mul_assoc]
      _ = -1 := by simp [hw]
  have ts : t*s = -1 := by
    calc t*s = ↑a⁻¹*w*(↑a⁻¹*a)*w*a := by simp only [hs, ht, mul_assoc]
      _ = ↑a⁻¹*(w*w)*a := by simp [mul_assoc]
      _ = -1 := by simp [hw]
  have tm : m*t = t*m := by
    have e : t*(m*s)*t = t*(s*m)*t := by rw [comm]
    have l : t*(m*s)*t = -(t*m) := by
      calc t*(m*s)*t = t*m*(s*t) := by simp only [mul_assoc]
        _ = -(t*m) := by rw [st, mul_neg, mul_one]
    have r : t*(s*m)*t = -(m*t) := by
      calc t*(s*m)*t = t*s*(m*t) := by simp only [mul_assoc]
        _ = -(m*t) := by rw [ts, neg_mul, one_mul]
    rw [l, r] at e
    exact (neg_injective e).symm
  have core : m*t*m = s := by
    rw [tm, mul_assoc, modulus, mul_neg, ← mul_assoc, ts]; simp
  calc (↑a⁻¹*m*↑a⁻¹)*w*(↑a⁻¹*m*↑a⁻¹) = ↑a⁻¹*(m*t*m)*↑a⁻¹ := by simp only [ht, mul_assoc]
    _ = ↑a⁻¹*(a*w*a)*↑a⁻¹ := by rw [core]
    _ = w := by simp [mul_assoc]

/-- Boost energy of n sites, counted towards the cut from the far end.
The site next to the cut has weight 1/2 and the bond across it weight 1. -/
def boost (h b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (((n:ℝ)-i-1/2)*h i + ((n:ℝ)-i)*b i)

/-- The second difference in the cut position is the energy at the cut. -/
theorem secondDifference (h b : ℕ → ℝ) (n : ℕ) :
    boost h b (n+2) - 2*boost h b (n+1) + boost h b n = (h n + h (n+1))/2 + b (n+1) := by
  have step (m : ℕ) : boost h b (m+1) - boost h b m =
      (∑ i ∈ Finset.range m, (h i + b i)) + h m/2 + b m := by
    unfold boost
    rw [Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_congr rfl fun i _ => show
      ((m:ℝ)+1-i-1/2)*h i + ((m:ℝ)+1-i)*b i - (((m:ℝ)-i-1/2)*h i + ((m:ℝ)-i)*b i) = h i + b i by ring]
    ring
  have a := step n
  have c := step (n+1)
  rw [Finset.sum_range_succ] at c
  linarith

end Gravity.Equilibrium
