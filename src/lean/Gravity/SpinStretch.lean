module
public import Gravity.SpinCompact

noncomputable section
@[expose] public section
namespace Gravity.SpinStretch
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

/-! A squeeze followed by a shear. The unused conjugate variable
supplies exactly the correction needed off the encoded subspace. -/
open SpinMotion SpinCompact
variable {κ τ : Type} [Fintype κ] [Fintype τ]

abbrev Slots (κ τ : Type) := Option ((Bool × κ) ⊕ τ)
def pos (j : κ) : Slots κ τ := some (.inl (false,j))
def aux (j : κ) : Slots κ τ := some (.inl (true,j))
def spare (k : τ) : Slots κ τ := some (.inr k)

def q (a l : ℝ) (x y : ℂ) := Complex.mk (a * (x.re + l * y.im)) (x.im / a)
def p (l : ℝ) (x y : ℂ) := Complex.mk (y.re + l * x.im) y.im
def unq (a l : ℝ) (x y : ℂ) := Complex.mk (x.re / a - l * y.im) (a*x.im)
def unp (a l : ℝ) (x y : ℂ) := Complex.mk (y.re - l * (a*x.im)) y.im

theorem form (a l : ℝ) (h : a ≠ 0) (x y u v : ℂ) :
    (q a l u v * conj (q a l x y)).im + (p l u v * conj (p l x y)).im =
      (u * conj x).im + (v * conj y).im := by
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re,q,p]
  field_simp
  ring

variable (a l : κ → ℝ)

def forward : Row (Slots κ τ) →L[ℝ] Row (Slots κ τ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => match i with
      | none => z none
      | some (.inr k) => z (spare k)
      | some (.inl (false,j)) => q (a j) (l j) (z (pos j)) (z (aux j))
      | some (.inl (true,j)) => p (l j) (z (pos j)) (z (aux j))
    map_add' x y := by
      refine PiLp.ext fun i => ?_
      rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> first | rfl | apply Complex.ext <;> simp [q,p] <;> ring
    map_smul' c x := by
      refine PiLp.ext fun i => ?_
      rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> first | rfl | apply Complex.ext <;> simp [q,p] <;> ring }

def backward : Row (Slots κ τ) →L[ℝ] Row (Slots κ τ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => match i with
      | none => z none
      | some (.inr k) => z (spare k)
      | some (.inl (false,j)) => unq (a j) (l j) (z (pos j)) (z (aux j))
      | some (.inl (true,j)) => unp (a j) (l j) (z (pos j)) (z (aux j))
    map_add' x y := by
      refine PiLp.ext fun i => ?_
      rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> first | rfl | apply Complex.ext <;> simp [unq,unp] <;> ring
    map_smul' c x := by
      refine PiLp.ext fun i => ?_
      rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> first | rfl | apply Complex.ext <;> simp [unq,unp] <;> ring }

theorem sum (f : Slots κ τ → ℝ) : ∑ i, f i =
    f none + ((∑ j, (f (pos j) + f (aux j))) + ∑ k, f (spare k)) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Finset.sum_add_distrib,add_comm (∑ j, f (pos j))]
  rfl

def transform (h : ∀ j, a j ≠ 0) : Linear (Slots κ τ) where
  run := forward a l
  back := backward a l
  left z := by
    refine PiLp.ext fun i => ?_
    rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> try rfl
    · change unq _ _ (q _ _ _ _) (p _ _ _) = z (pos j)
      apply Complex.ext <;> simp [unq,q,p,h,mul_div_cancel₀]
    change unp _ _ (q _ _ _ _) (p _ _ _) = z (aux j)
    apply Complex.ext <;> simp [unp,q,p,h,mul_div_cancel₀]
  right z := by
    refine PiLp.ext fun i => ?_
    rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> try rfl
    · change q _ _ (unq _ _ _ _) (unp _ _ _ _) = z (pos j)
      apply Complex.ext <;> simp [q,unq,unp,h,mul_div_cancel₀]
    change p _ (unq _ _ _ _) (unp _ _ _ _) = z (aux j)
    apply Complex.ext <;> simp [p,unq,unp]
  form z v := by
    simp only [omega,PiLp.inner_apply,RCLike.inner_apply,Complex.im_sum,sum]
    have e (j : κ) := form (a j) (l j) (h j) (z (pos j)) (z (aux j)) (v (pos j)) (v (aux j))
    exact congrArg (fun t => 2 * ((v none * conj (z none)).im +
      (t + ∑ k, (v (spare k) * conj (z (spare k))).im)))
      (Finset.sum_congr rfl fun j _ => e j)

end Gravity.SpinStretch
