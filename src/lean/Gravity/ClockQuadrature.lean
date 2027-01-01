module
public import Gravity.ClockModes

/-! The row basis is chosen with the initial pure state in the first slot.
The coefficients of the limiting quadrature are entries of the same matrix. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPackets
open ClockOccupation ClockTruncation ClockFock SpinRows SpinWave Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

abbrev One (σ : Type) [Fintype σ] := Row (Option σ)

def reference : One σ := EuclideanSpace.single none 1

def entry (A : Op (One σ)) (a b : Option σ) : ℂ := A (EuclideanSpace.single a 1) b

theorem rebuild (A : Op (One σ)) :
    (∑ a, ∑ b, entry A a b • unitOp a b) = A := by
  have ex (v : One σ) : v = ∑ a, v a • (EuclideanSpace.single a 1 : One σ) := by
    ext i
    change (EuclideanSpace.proj i) v = (EuclideanSpace.proj i) _
    rw [map_sum]
    simp
  have col (a : Option σ) (v : One σ) :
      (∑ b, entry A a b • unitOp a b) v = v a • A (EuclideanSpace.single a 1) := by
    rw [evalSum]
    conv_rhs => rw [ex (A _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change entry A a b • EuclideanSpace.single b (v a) = v a • entry A a b • EuclideanSpace.single b 1
    rw [smul_comm (v a)]
    ext i
    by_cases h : i = b <;> simp [h]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [evalSum]
  conv_rhs => rw [ex v, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [col, map_smul]

theorem vacuumEntry {A : Op (One σ)} (ha : IsSelfAdjoint A) :
    (expect A reference : ℂ) = entry A none none := by
  have he : (expect A reference : ℂ) = ⟪reference, A reference⟫ :=
    Complex.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (ha.isSymmetric _ _))
  rw [he, reference, EuclideanSpace.inner_single_left]
  simp [entry]

def fluct (N : ℕ) (A : Op (One σ)) :=
  ∑ a, ∑ b, entry A a b • centeredUnit N a b

def quad (A : Op (One σ)) : Amplitudes σ →ₗ[ℂ] Amplitudes σ :=
  ∑ a, ∑ b, entry A a b • limiting a b

theorem toModes {u : Family σ} {x : Amplitudes σ} (h : Tracks u x) (A : Op (One σ)) :
    Tracks (fun N => fluct N A (u N)) (quad A x) := by
  have t (a b : Option σ) : Tracks (fun N => entry A a b • centeredUnit N a b (u N))
      (entry A a b • limiting a b x) := (action a b h).scale tendsto_const_nhds
  unfold fluct quad
  simp only [evalSum, smul_apply, LinearMap.sum_apply]
  exact sum (U := fun a N => ∑ b, entry A a b • centeredUnit N a b (u N)) fun a =>
    sum (U := fun b N => entry A a b • centeredUnit N a b (u N)) (t a)

theorem restoreSites (A : Op (One σ)) (N : ℕ) :
    (∑ a, ∑ b, entry A a b • move N a b) = ∑ j : Fin N, site j A := by
  simp only [move, Finset.smul_sum]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (liftSite (σ := Option σ) j) (rebuild A)
  simp only [map_sum, map_smul] at h
  exact h

theorem fluctEq (A : Op (One σ)) (N : ℕ) :
    fluct N A = (Real.sqrt N)⁻¹ •
      ((∑ j : Fin N, site j A) - ((N:ℂ) * entry A none none) • 1) := by
  have e (a b : Option σ) : entry A a b • centeredUnit N a b =
      (Real.sqrt N)⁻¹ • (entry A a b • move N a b -
        ((N:ℂ) * entry A a b * vac a b) • (1 : Op (Many (Option σ) N))) := by
    rw [centeredUnit, smul_comm (entry A a b) (_ : ℝ), smul_sub, smul_smul,
      ← mul_assoc, mul_comm (entry A a b)]
  simp only [fluct, e, ← Finset.smul_sum, Finset.sum_sub_distrib, restoreSites,
    ← Finset.sum_smul]
  simp [vac, Fintype.sum_option]

theorem scaledAverage {ι : Type} {o : ι → Op (One σ)} (ho : ∀ i, IsSelfAdjoint (o i))
    {N : ℕ} (h : 0 < N) (v : Many (Option σ) N) (i : ι) :
    Real.sqrt N • err (average o N) (fun a => expect (o a) reference) v i = fluct N (o i) v := by
  have hn : 0 < (N:ℝ) := by positivity
  have hs : 0 < Real.sqrt N := by positivity
  have eq : Real.sqrt N * (N:ℝ)⁻¹ = (Real.sqrt N)⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_iff hn.ne', ← Real.mul_self_sqrt hn.le]
    field_simp
    rw [Real.sqrt_sq hs.le]
  have one : (1 : Op (Many (Option σ) N)) v = v := rfl
  rw [err, average, fluctEq, smul_apply, smul_apply, sub_apply, smul_apply, one, ← vacuumEntry (ho i),
    show (N:ℂ) = ((N:ℝ):ℂ) by simp, mul_smul, Complex.coe_smul, Complex.coe_smul, smul_sub,
    smul_sub, smul_smul, eq, smul_smul (Real.sqrt N)⁻¹ (N:ℝ)]
  have e : (Real.sqrt N)⁻¹ * (N:ℝ) = Real.sqrt N := by
    rw [← div_eq_inv_mul, div_eq_iff hs.ne', Real.mul_self_sqrt hn.le]
  rw [e]

end Gravity.ClockPackets
