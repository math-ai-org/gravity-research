module
public import Gravity.TorusSpinRow

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinBasis
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusModes TorusSpinRow SpinStretch
abbrev Records (m : ℕ) := Fin 3 → TorusSpinModes.Group m
def size (m : ℕ) := max (Fintype.card (Records m)) (2 * Fintype.card (low m))
def exponent (m : ℕ) := (Nat.log 2 (size m)).succ
def bits (m : ℕ) := exponent m + 1
def extra (m : ℕ) := 2^exponent m - (2 * Fintype.card (low m) + 1)
def padding (m : ℕ) := 2^bits m - Fintype.card (Records m)
abbrev Book (m : ℕ) := Records m ⊕ Fin (padding m)
abbrev Alphabet (m : ℕ) := SpinAtlas.Sites (low m) (Fin (extra m))

theorem bound (m : ℕ) : size m < 2^exponent m := Nat.lt_pow_succ_log_self (by norm_num) _

theorem card (m : ℕ) : Fintype.card (Alphabet m) = 2^bits m := by
  have a : 2 * Fintype.card (low m) < 2^exponent m := (le_max_right _ _).trans_lt (bound m)
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,extra,bits,pow_succ]
  omega

theorem book (m : ℕ) : Fintype.card (Book m) = 2^bits m := by
  have a : Fintype.card (Records m) < 2^exponent m := (le_max_left _ _).trans_lt (bound m)
  rw [Fintype.card_sum,Fintype.card_fin,padding,bits,pow_succ]
  omega

def store (m : ℕ) : Space m →ₗᵢ[ℂ] Row (Book m) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun x => z x) fun _ => 0)
  map_add' x y := PiLp.ext fun i => by cases i <;> simp
  map_smul' c x := PiLp.ext fun i => by cases i <;> simp
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,EuclideanSpace.norm_sq_eq]
    simp

def index (m : ℕ) : TorusSpinRow.Label m ↪ Alphabet m where
  toFun
    | none => (false,none)
    | some (b,j) => (false,some (.inl (b,j.val)))
  inj' := by
    rintro (_|⟨b,j⟩) (_|⟨c,k⟩) <;> simp [Subtype.ext_iff]

theorem unitary (m : ℕ) : ∃ U : Row (Alphabet m) ≃ₗᵢ[ℂ] Row (Book m),
    ∀ i, U (EuclideanSpace.basisFun (Alphabet m) ℂ (index m i)) =
      store m (frame m i) := by
  refine SpinBasis.map (u := (store m) ∘ frame m) ?_ ?_ (index m)
  · rw [finrank_euclideanSpace,book,card]
  classical
  exact orthonormal_iff_ite.mpr fun j k => ((store m).inner_map_map _ _).trans
    (orthonormal_iff_ite.mp (orthonormal m) j k)

theorem reference (m : ℕ) :
    SpinAtlas.ref (low m) (Fin (extra m)) =
      EuclideanSpace.basisFun (Alphabet m) ℂ (index m none) := by
  classical
  rw [EuclideanSpace.basisFun_apply]
  refine PiLp.ext ?_
  rintro ⟨b,l⟩
  rw [PiLp.single_apply]
  rcases b with _|_ <;> cases l <;> simp [index] <;> rfl

end Gravity.TorusSpinBasis
