module
public import Gravity.TorusCharacteristics

/-! Positivity of the spatial Schur complement for an arbitrary
timelike column of the inverse frame. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusElliptic
open TorusMaterial TorusCoordinates TorusWave HarmonicJets
open HarmonicCone (gram)
open HarmonicSymbol (squared)
open TorusParseval (Torus)
open scoped Matrix

abbrev Spatial := Axis → ℝ

theorem spatialPos {x : Vec} (hz : x 0 = 0) (hne : x ≠ 0) : 0 < squared x := by
  have e : ∃ i : Fin 3, x i.succ ≠ 0 := by
    by_contra! h
    exact hne (funext fun i => Fin.cases hz h i)
  obtain ⟨i,hi⟩ := e
  rw [squared,Fin.sum_univ_succ]
  simp only [hz,sign,Fin.succ_ne_zero,ite_false,one_mul,ne_eq,ite_true,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_add]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem nonzero {t : Vec} (ht : squared t < 0) : t 0 ≠ 0 := by
  intro h
  by_cases a : t = 0
  · simp [a,squared] at ht
  exact ht.not_ge (spatialPos h a).le

def combination (x : Axis → Vec) (u : Spatial) : Vec := fun a => ∑ i, x i a * u i

theorem independent (e : Tetrad) {u : Spatial} (hu : u ≠ 0) (r : ℝ) :
    combination (fun i a => e.E a i.succ) u - r • time e ≠ 0 := by
  let v : Vec := Fin.cons (-r) u
  have h : e.E *ᵥ v = combination (fun i a => e.E a i.succ) u - r • time e := by
    funext i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,v,combination,time]
    ring
  intro eq
  have hv := congrArg (fun y => e.R *ᵥ y) (h.trans eq)
  simp only [Matrix.mulVec_mulVec,e.left,Matrix.one_mulVec,Matrix.mulVec_zero] at hv
  exact hu (funext fun i => by simpa [v] using congrFun hv i.succ)

theorem schur {t : Vec} (ht : squared t < 0) (x : Vec) (h : ∀ r : ℝ, x - r • t ≠ 0) :
    0 < HarmonicCone.inverse t x x := by
  let r := x 0 / t 0
  have hz : (x - r • t) 0 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (nonzero ht)).symm
  have p := spatialPos hz (h r)
  have e : squared (x - r • t) = squared x - 2 * r * gram t x + r^2 * squared t := by
    simp only [squared,gram,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have a : HarmonicCone.inverse t x x - squared (x - r • t) =
      -(squared t) * (r - gram t x / squared t)^2 := by
    rw [HarmonicCone.inverse,HarmonicCone.square,e]
    have ne := ht.ne
    field_simp
    ring
  exact p.trans_le (sub_nonneg.mp (a.symm ▸ mul_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg _)))

def quadratic (q : Axis → Axis → ℝ) (u : Spatial) :=
  ∑ i, u i * ∑ j, q i j * u j

theorem quadraticValue (t : Vec) (x : Axis → Vec) (u : Spatial) :
    quadratic (fun i j => HarmonicCone.inverse t (x i) (x j)) u =
      HarmonicCone.inverse t (combination x u) (combination x u) := by
  have right (v : Vec) : gram v (combination x u) = ∑ j, gram v (x j) * u j := by
    simp only [gram,combination,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  have left (v : Vec) : gram (combination x u) v = ∑ i, u i * gram (x i) v := by
    simp only [gram,combination,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [quadratic,HarmonicCone.inverse,left,right,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem positive (c : Chart) (z : Torus) {u : Spatial} (hu : u ≠ 0) :
    0 < quadratic (fun i j => spatialField c i j z) u := by
  change 0 < quadratic (fun i j => HarmonicCone.inverse (time (c.e z))
    (column c i.succ z) (column c j.succ z)) u
  rw [quadraticValue (time (c.e z)) (fun i : Axis => column c i.succ z)]
  exact schur (c.timelike z) _ (independent (c.e z) hu)


def square (u : Spatial) := ∑ i, (u i)^2

theorem squarePos {u : Spatial} (h : u ≠ 0) : 0 < square u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem compact : IsCompact {u : Spatial | square u = 1} := by
  refine (isCompact_closedBall (0:Spatial) 1).of_isClosed_subset
    (isClosed_eq (by unfold square; fun_prop) continuous_const) ?_
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h : (u i)^2 ≤ square u :=
    Finset.single_le_sum (f := fun j => (u j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [show square u = 1 from hu] at h
  nlinarith [sq_abs (u i)]

theorem unit : {u : Spatial | square u = 1}.Nonempty := by
  refine ⟨![1,0,0],?_⟩
  simp [square,Fin.sum_univ_succ]

theorem normalize {u : Spatial} (hu : u ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ square (a • u) = 1 ∧ a^2 * square u = 1 := by
  have h := squarePos hu
  let a := (Real.sqrt (square u))⁻¹
  have eq : a^2 * square u = 1 := by unfold a; rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  refine ⟨a,inv_pos.mpr (Real.sqrt_pos.mpr h),?_,eq⟩
  simpa only [square,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum] using eq

theorem uniform {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (q : X → Axis → Axis → ℝ) (cont : ∀ i j, Continuous fun x => q x i j)
    (pos : ∀ x u, u ≠ 0 → 0 < quadratic (q x) u) :
    ∃ ell : ℝ, 0 < ell ∧ ell ≤ 1 ∧ ∀ x u, ell * square u ≤ quadratic (q x) u := by
  let f : X × Spatial → ℝ := fun p => quadratic (q p.1) p.2
  have cf : Continuous f := by
    have h (i j : Axis) : Continuous fun p : X × Spatial => q p.1 i j :=
      (cont i j).comp continuous_fst
    unfold f quadratic
    fun_prop
  obtain ⟨⟨x,u⟩,⟨_,hu⟩,small⟩ := (isCompact_univ.prod compact).exists_isMinOn
    (Set.univ_nonempty.prod unit) cf.continuousOn
  have ne : u ≠ 0 := by
    change square u = 1 at hu
    rintro rfl
    simp [square] at hu
  refine ⟨min (f (x,u)) 1,lt_min (pos x u ne) zero_lt_one,min_le_right _ _,?_⟩
  intro y v
  by_cases hv : v = 0
  · simp [hv,square,quadratic]
  obtain ⟨a,ha,hv',e⟩ := normalize hv
  have le : min (f (x,u)) 1 ≤ quadratic (q y) (a • v) :=
    (min_le_left _ _).trans (small (a := (y,a • v)) ⟨Set.mem_univ _,hv'⟩)
  have scale : quadratic (q y) (a • v) = a^2 * quadratic (q y) v := by
    simp only [quadratic,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [scale] at le
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [mul_left_comm,e,mul_one]
  exact le

end Gravity.TorusElliptic
