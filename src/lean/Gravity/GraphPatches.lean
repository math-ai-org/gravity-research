module
public import Gravity.GraphDirections

/-! Local decompositions carry an unnormalized smooth weight.
Adding the weighted identities glues them without making a
pointwise choice of directions. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphPatches
open GraphDirections Filter Set
open scoped Matrix.Norms.Operator
open scoped ContDiff Topology

structure Patch where
  L : Type
  [finite : Fintype L]
  dir : L → Z
  w : Space → L → ℝ
  a : Space → ℝ
  cw : ∀ i, ContDiff ℝ ∞ (fun M => w M i)
  ca : ContDiff ℝ ∞ a
  pw : ∀ M i, 0 ≤ w M i
  pa : ∀ M, 0 ≤ a M
  eq : ∀ M, M.IsSymm → (∑ i, w M i • outer (dir i)) = a M • M

attribute [instance] Patch.finite

def empty : Patch where
  L := Fin 0
  dir := Fin.elim0
  w := fun _ _ => 0
  a := fun _ => 0
  cw _ := contDiff_const
  ca := contDiff_const
  pw _ _ := le_rfl
  pa _ := le_rfl
  eq _ _ := by simp

def combine (A B : Patch) : Patch where
  L := A.L ⊕ B.L
  dir := Sum.elim A.dir B.dir
  w := fun M => Sum.elim (A.w M) (B.w M)
  a := A.a + B.a
  cw := by rintro (i|j); exact A.cw i; exact B.cw j
  ca := A.ca.add B.ca
  pw := by rintro M (i|j); exact A.pw _ _; exact B.pw _ _
  pa M := add_nonneg (A.pa M) (B.pa M)
  eq M h := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply,add_smul,A.eq M h,B.eq M h]

theorem one {M : Space} (h : M.PosDef) : ∃ P : Patch, 0 < P.a M := by
  obtain ⟨δ,m,v,n,hn,p⟩ := localWeights h
  let R := sample v n
  let c (X : Space) := adjust δ (X - R)
  let a (X : Space) := ∏ k, Real.smoothTransition (c X k)
  have sc (k : Fin 9) : ContDiff ℝ ∞ (fun X => c X k) :=
    (adjustSmooth δ k).comp (contDiff_id.sub contDiff_const)
  have sa : ContDiff ℝ ∞ a := contDiff_prod fun k _ =>
    Real.smoothTransition.contDiff.comp (sc k)
  have pa (X : Space) : 0 ≤ a X :=
    Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _
  let t := ((n:ℝ)^2)⁻¹
  let d : Fin 9 ⊕ Fin m → Z := Sum.elim base (fun i => grid n (v i))
  let w := fun X => Sum.elim (fun k => a X * c X k) (fun _ : Fin m => a X * t)
  refine ⟨⟨Fin 9 ⊕ Fin m,d,w,a,?_,sa,?_,pa,?_⟩,?_⟩
  · rintro (k|i)
    · exact sa.mul (sc k)
    · exact sa.mul contDiff_const
  · rintro X (k|i)
    · change 0 ≤ a X * c X k
      rcases le_total 0 (c X k) with b|b
      · exact mul_nonneg (pa X) b
      have e : a X = 0 := Finset.prod_eq_zero (Finset.mem_univ k)
        (Real.smoothTransition.zero_of_nonpos b)
      rw [e,zero_mul]
    · exact mul_nonneg (pa X) (by unfold t; positivity)
  · intro X s
    rw [Fintype.sum_sum_type]
    simp only [w,d,Sum.elim_inl,Sum.elim_inr,mul_smul,← Finset.smul_sum,← smul_add]
    have e : (∑ k, c X k • outer (base k)) = X - R :=
      correct δ (s.sub (symmSample v n))
    rw [e,Finset.smul_sum]
    change a X • (X - R + R) = _
    rw [sub_add_cancel]
  · exact Finset.prod_pos (s := Finset.univ) (f := fun k => Real.smoothTransition (c M k)) fun k _ => Real.smoothTransition.pos_of_pos (p k)

theorem cover {S : Set Space} (hs : IsCompact S) (p : ∀ X ∈ S, X.PosDef) :
    ∃ P : Patch, ∀ X ∈ S, 0 < P.a X := by
  apply hs.induction_on (p := fun A => ∃ P : Patch, ∀ X ∈ A, 0 < P.a X)
  · exact ⟨empty,fun _ h => h.elim⟩
  · rintro A B h ⟨P,u⟩
    exact ⟨P,fun X hx => u X (h hx)⟩
  · rintro A B ⟨P,u⟩ ⟨Q,v⟩
    refine ⟨combine P Q,?_⟩
    rintro X (hx|hx)
    · exact add_pos_of_pos_of_nonneg (u X hx) (Q.pa X)
    · exact add_pos_of_nonneg_of_pos (P.pa X) (v X hx)
  · intro X hx
    obtain ⟨P,h⟩ := one (p X hx)
    exact ⟨{Y | 0 < P.a Y},mem_nhdsWithin_of_mem_nhds
      (P.ca.continuous.continuousAt (lt_mem_nhds h)),P,fun _ hy => hy⟩


def rep (v : Z) := if Encodable.encode v ≤ Encodable.encode (-v) then v else -v

theorem outerRep (v : Z) : outer (rep v) = outer v := by
  unfold rep
  split
  · rfl
  ext i j
  simp [outer,Matrix.vecMulVec_apply,real]

theorem lower (v : Z) : Encodable.encode (rep v) ≤ Encodable.encode (-(rep v)) := by
  unfold rep
  split
  · assumption
  rw [neg_neg]; omega

def dirs (P : Patch) := (Finset.univ.image (fun i => rep (P.dir i))).erase 0

theorem separated (P : Patch) {v u : Z} (hv : v ∈ dirs P) (hu : u ∈ dirs P) :
    v ≠ 0 ∧ v ≠ -u := by
  have k (w : Z) (h : w ∈ dirs P) : Encodable.encode w ≤ Encodable.encode (-w) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
    exact lower _
  have n := (Finset.mem_erase.mp hv).1
  refine ⟨n,fun d => ?_⟩
  have a := k v hv
  have b := k u hu
  rw [← d,show u = -v by rw [d,neg_neg]] at b
  have e : v = -v := Encodable.encode_injective (le_antisymm a b)
  apply n
  funext i
  have c : v i = -(v i) := congrFun e i
  change v i = 0
  omega

def collect (P : Patch) (v : Z) (M : Space) :=
  ∑ i with rep (P.dir i) = v, P.w M i

theorem merge (P : Patch) {M : Space} (h : M.IsSymm) :
    ∑ v ∈ dirs P, collect P v M • outer v = P.a M • M := by
  let D := Finset.univ.image fun i => rep (P.dir i)
  let f (v : Z) := collect P v M • outer v
  have z : f 0 = 0 := by
    have a : outer 0 = 0 := by ext; simp [outer,real,Matrix.vecMulVec_apply]
    simp [f,a]
  have e : (∑ v ∈ D, f v) = ∑ i, P.w M i • outer (P.dir i) := by
    apply Finset.sum_image'
    intro i _
    simp only [f,collect,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2,outerRep]
  change (∑ v ∈ D.erase 0, f v) = _
  rw [← P.eq M h,← e]
  by_cases d : (0:Z) ∈ D
  · simpa only [z,add_zero] using Finset.sum_erase_add _ f d
  rw [Finset.erase_eq_of_notMem d]
end Gravity.GraphPatches
