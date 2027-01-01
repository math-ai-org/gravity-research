module
public import Gravity.ClockCopies

/-! Identify blocks of rows with the nJ-site Hilbert space used in
spin dynamics. The equivalence preserves arbitrary entanglement. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

def index (n J : ℕ) : Fin J × Fin n ≃ Fin (n*J) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def group (σ : Type) (n J : ℕ) : (Fin (n*J) → σ) ≃ (Fin J → Fin n → σ) :=
  ((index n J).symm.arrowCongr (Equiv.refl σ)).trans (Equiv.curry _ _ _)

def flatten (σ : Type) [Fintype σ] (n J : ℕ) :
    Many (Fin n → σ) J ≃ₗᵢ[ℂ] Many σ (n*J) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (group σ n J).symm

variable {n J : ℕ}

theorem flatValue (v : Many (Fin n → σ) J) (w : Fin (n*J) → σ) :
    flatten σ n J v w = v (group σ n J w) := rfl

omit [Fintype σ] in
theorem groupUpdate (w : Fin (n*J) → σ) (i : Fin J) (j : Fin n) (s : σ) :
    group σ n J (Function.update w (index n J (i,j)) s) =
      Function.update (group σ n J w) i (Function.update (group σ n J w i) j s) := by
  funext k l
  change Function.update w (index n J (i,j)) s (index n J (k,l)) = _
  by_cases h : k = i
  · subst k
    by_cases g : l = j
    · subst l; simp
    simp [g,show index n J (i,l) ≠ index n J (i,j) by simp [g]]
    rfl
  rw [Function.update_of_ne h,Function.update_of_ne (by simp [h])]
  rfl

theorem flatSite (i : Fin J) (j : Fin n) (A : Op (Row σ)) (v : Many (Fin n → σ) J) :
    site (index n J (i,j)) A (flatten σ n J v) =
      flatten σ n J (site i (site j A) v) := by
  refine PiLp.ext fun w => ?_
  have h : slice (index n J (i,j)) (flatten σ n J v) w =
      slice j (slice i v (group σ n J w)) (group σ n J w i) := by
    refine PiLp.ext fun s => ?_
    change flatten σ n J v (Function.update w (index n J (i,j)) s) = _
    rw [flatValue,groupUpdate]
    rfl
  change A (slice _ (flatten σ n J v) w) _ = _
  rw [h]
  rfl

theorem flatBlock (A : Op (Row σ)) (v : Many (Fin n → σ) J) :
    block A (n*J) (flatten σ n J v) =
      flatten σ n J (block (block A n) J v) := by
  let B := fun (i : Fin J) (j : Fin n) => site i (site j A) v
  have e : (∑ k, site k A (flatten σ n J v)) = flatten σ n J (∑ i, ∑ j, B i j) := by
    rw [← Fintype.sum_prod_type',map_sum]
    exact (Fintype.sum_equiv (index n J) _ _ fun t => (flatSite t.1 t.2 A v).symm).symm
  have s (i : Fin J) : site i (block A n) v = (n:ℝ)⁻¹ • ∑ j, B i j := by
    let L := (liftSite (σ := Fin n → σ) i).restrictScalars ℝ
    change L ((n:ℝ)⁻¹ • ∑ j : Fin n, site j A) v = _
    rw [map_smul,map_sum]
    change (n:ℝ)⁻¹ • (∑ j : Fin n, L (site j A)) v = _
    rw [SpinWave.evalSum]
    rfl
  change ((↑(n*J) : ℝ)⁻¹) • (∑ k : Fin (n*J), site k A) (flatten σ n J v) =
    flatten σ n J ((J:ℝ)⁻¹ • (∑ i : Fin J, site i (block A n)) v)
  rw [SpinWave.evalSum,SpinWave.evalSum,e]
  simp only [s,← Finset.smul_sum,← Complex.coe_smul,map_smul,Nat.cast_mul,
    mul_inv_rev,mul_smul]

end Gravity.ClockReadout
