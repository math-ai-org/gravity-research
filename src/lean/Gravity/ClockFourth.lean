module
public import Gravity.ClockDouble

/-! Ordered centered products at the empirical mean. The estimate is
uniform over all normalized preparations of the individual copies. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

def empirical (o : ι → Op (Row σ)) (q : Fin N → Row σ) (i : ι) :=
  (N:ℝ)⁻¹ * ∑ j, expect (o i) (q j)

theorem siteId (i : Fin N) : site i (1 : Op (Row σ)) = 1 := by
  apply tensorExt
  intro q
  rw [siteTensor]
  change tensor (Function.update q i (q i)) = tensor q
  rw [Function.update_eq_self]

theorem centeredSite (q : Fin N → Row σ) (A : Op (Row σ)) (j : Fin N) :
    site j (centeredRow A (q j)) = site j A - expect A (q j) • 1 := by
  change (liftSite j).restrictScalars ℝ (A - expect A (q j) • 1) = _
  rw [map_sub,map_smul]
  change site j A - expect A (q j) • site j 1 = _
  rw [siteId]

theorem expand (q : Fin N → Row σ) (o : ι → Op (Row σ)) (v : Many σ N) (i : ι) :
    err (average o N) (empirical o q) v i =
      (N:ℝ)⁻¹ • ∑ j, site j (centeredRow (o i) (q j)) v := by
  have app (A : Op (Many σ N)) (r : ℝ) : (A - r • 1) v = A v - r • v := rfl
  simp only [err,average,empirical,centeredSite,app,Finset.sum_sub_distrib,
    ← Finset.sum_smul,mul_smul,smul_sub]
  change (N:ℝ)⁻¹ • (∑ j : Fin N, site j (o i)) v - _ = _
  rw [SpinWave.evalSum]

theorem expandTwo (q : Fin N → Row σ) (o : ι → Op (Row σ)) (i j : ι) :
    err (average o N) (empirical o q)
        (err (average o N) (empirical o q) (tensor q) i) j =
      ((N:ℝ)⁻¹)^2 • ∑ k, ∑ l, double q (o j) (o i) k l := by
  rw [expand q,expand q,sq,mul_smul]
  unfold double insert
  apply congrArg ((N:ℝ)⁻¹ • ·)
  conv_rhs => rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.coe_smul,map_smul,map_sum,Complex.coe_smul]

variable [Nonempty σ]

theorem total {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1) {A B : Op (Row σ)}
    (a : IsSelfAdjoint A) (b : IsSelfAdjoint B) :
    ‖∑ i, ∑ j, double q A B i j‖ ≤ 12*N*‖A‖*‖B‖ := by
  have lower := triangle unit a b (· < ·) (fun _ _ h => h.ne) (fun _ _ h => h.not_gt)
  have upper := triangle unit a b (· > ·) (fun _ _ h => h.ne') (fun _ _ h => h.not_gt)
  have diag : ‖∑ i, double q A B i i‖ ≤ N * (4*‖A‖*‖B‖) := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => doubleBound unit A B i i)
  have term (i j : Fin N) : double q A B i j =
      (if i < j then double q A B i j else 0) + (if i > j then double q A B i j else 0) +
        (if j = i then double q A B i i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.not_gt,h.ne']
    · subst j; simp
    · simp [h,h.not_gt,h.ne]
  conv_lhs =>
    arg 1
    arg 2
    ext i
    arg 2
    ext j
    rw [term]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add lower upper)) diag).trans (le_of_eq (by ring)))

theorem fourth {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1) {o : ι → Op (Row σ)}
    (a : ∀ i, IsSelfAdjoint (o i)) (pos : 0 < N) (i j : ι) :
    ‖err (average o N) (empirical o q)
      (err (average o N) (empirical o q) (tensor q) i) j‖ ≤ 12*‖o j‖*‖o i‖ / N := by
  rw [expandTwo,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (total unit (a j) (a i)) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem secondBound [Fintype ι] {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1)
    {o : ι → Op (Row σ)} (a : ∀ i, IsSelfAdjoint (o i)) (pos : 0 < N) :
    second (average o N) (empirical o q) (tensor q) ≤ 12*(∑ i, ‖o i‖)^2 / N := by
  unfold second
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    fourth unit a pos i j))).trans
  simp only [← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

end Gravity.ClockReadout
