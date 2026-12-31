module
public import Gravity.GraphSites

/-! On a separated grid the value of an outgoing edge is read
without mixing it with an incoming edge. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphNetwork
open GraphDirections GraphStencil GraphSites GraphLog GraphProtocol
open scoped Matrix.Norms.Operator
open scoped ContDiff Topology

structure Grid (ι : Type) where
  step : ι → Z → ι
  back : ∀ i j v, step i v = j ↔ i = step j (-v)
  a : ℝ
  pos : 0 < a

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable (G : Grid ι) (F : Stencil)

def Fine : Prop := ∀ i v, v ∈ F.D → G.step i v ≠ i ∧
  ∀ u ∈ F.D, (G.step i u = G.step i v → u = v) ∧ G.step i u ≠ G.step i (-v)

def floor (G : Grid ι) := G.a^4 / size ι
def edge (q : Values ι) (i j : ι) (v : Z) :=
  if G.step i v = j then F.c v (inverse q i) / G.a^2 else 0

def weight (q : Values ι) : Mat ι := Matrix.of fun i j =>
  floor G + ∑ v ∈ F.D, (edge G F q i j v + edge G F q j i v)

def moment (A : Mat ι) (i : ι) := ∑ v ∈ F.D,
  (G.a^2 * (A i (G.step i v) - floor G)) • outer v

def unpack (A : Mat ι) : Values ι := fun i => six (moment G F A i.1)⁻¹ i.2

def net : Net ι (Axis ι) := ⟨weight G F,unpack G F⟩

theorem symmetric (q : Values ι) : (weight G F q).IsSymm := by
  ext i j
  simp only [weight,Matrix.transpose_apply,Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

omit [LinearOrder ι] in
theorem smoothMoment (A : Mat ι) (i : ι) :
    ContDiffAt ℝ ∞ (fun B => moment G F B i) A := by
  apply ContDiffAt.sum
  intro v _
  exact (contDiffAt_const.mul ((entry i (G.step i v)).contDiff.contDiffAt.sub
    contDiffAt_const)).smul contDiffAt_const

variable {F G} {q : Values ι}

theorem positive (G : Grid ι) (h : Regular F q) (i j : ι) : 0 < weight G F q i j := by
  let : Nonempty ι := ⟨i⟩
  have b : 0 < floor G := div_pos (pow_pos G.pos _) (by unfold size; positivity)
  have e (x y : ι) (v : Z) (hv : v ∈ F.D) : 0 ≤ edge G F q x y v := by
    unfold edge
    split
    · exact (div_pos ((h x).2.1 _ hv).1 (pow_pos G.pos _)).le
    · exact le_rfl
  exact add_pos_of_pos_of_nonneg b (Finset.sum_nonneg fun v hv =>
    add_nonneg (e i j v hv) (e j i v hv))

theorem smoothWeight (G : Grid ι) (h : Regular F q) :
    ContDiffAt ℝ ∞ (weight G F) q := by
  have e (i j : ι) (v : Z) (hv : v ∈ F.D) :
      ContDiffAt ℝ ∞ (fun x => edge G F x i j v) q := by
    by_cases a : G.step i v = j
    · simp only [edge,ite_eq_left a]
      exact (coeffSmooth h i hv).div_const _
    simp only [edge,a,ite_false]
    exact contDiffAt_const
  apply GraphCoordinates.matrix
  intro i j
  exact contDiffAt_const.add (ContDiffAt.sum fun v hv => (e i j v hv).add (e j i v hv))

theorem outgoing (d : Fine G F) (q : Values ι) (i : ι) {v : Z} (hv : v ∈ F.D) :
    weight G F q i (G.step i v) = floor G + F.c v (inverse q i) / G.a^2 := by
  rw [weight,Matrix.of_apply]
  congr 1
  have no (u : Z) (hu : u ∈ F.D) : G.step (G.step i v) u ≠ i := by
    intro e
    exact (d i u hu).2 v hv |>.2 ((G.back _ _ _).mp e)
  rw [Finset.sum_eq_single_of_mem v hv]
  · simp [edge,no v hv]
  intro u hu ne
  have m : G.step i u ≠ G.step i v := fun e => ne (((d i v hv).2 u hu).1 e)
  simp [edge,m,no u hu]

theorem exactMoment (d : Fine G F) (h : Regular F q) {A : Mat ι}
    (e : ∀ i j, i ≠ j → A i j = weight G F q i j) (i : ι) :
    moment G F A i = inverse q i := by
  refine Eq.trans ?_ ((h i).2.2 (GraphSites.symmetric _).inv)
  apply Finset.sum_congr rfl
  intro v hv
  rw [e i _ (d i v hv).1.symm,outgoing d q i hv,add_sub_cancel_left,
    mul_div_cancel₀ _ (pow_ne_zero 2 G.pos.ne')]

theorem correct (d : Fine G F) (h : Regular F q) : Correct (net G F) q := by
  refine ⟨smoothWeight G h,symmetric _ _ _,fun i j _ => positive G h i j,?_⟩
  intro A e
  have a := exactMoment d h e
  constructor
  · funext i
    change six (moment G F A i.1)⁻¹ i.2 = _
    rw [a,inverse,Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (h i.1).1),site,left]
  · have r (i : ι) : IsUnit (moment G F A i) := by
      rw [a,inverse,Matrix.isUnit_nonsing_inv_iff]
      exact (h i).1
    suffices ContDiffAt ℝ ∞ (unpack G F) A from this.differentiableAt (by simp)
    apply contDiffAt_pi.mpr
    intro i
    exact contDiffAt_pi.mp (sixSmooth.contDiffAt.comp A
      ((GraphRank.smoothInv (r i.1)).comp A (f := fun B => moment G F B i.1)
      (smoothMoment G F A i.1))) i.2


theorem row (G : Grid ι) (F : Stencil) (q : Values ι) (i : ι) (H : ι → ℝ) :
    ∑ j, weight G F q i j * H j =
      floor G * ∑ j, H j + ∑ v ∈ F.D,
        (F.c v (inverse q i) / G.a^2 * H (G.step i v) +
          F.c v (inverse q (G.step i (-v))) / G.a^2 * H (G.step i (-v))) := by
  simp only [weight,Matrix.of_apply,add_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := F.D)]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    simp [edge,ite_mul]
  · apply Finset.sum_congr rfl
    intro v _
    simp only [edge,G.back,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem fixed (d : Fine G F) (r : ι) {K : Set (Pair (Axis ι))} (k : IsCompact K)
    (h : ∀ z ∈ K, ∀ i, IsUnit (site z.1 i) ∧ ∀ᶠ M in 𝓝 (inverse z.1 i), Good F M) :
    ∃ s : Setting ι, ∀ z ∈ K, Ready (net G F) s z :=
  calibrate (net G F) r k fun z hz => (GraphSites.range (h z hz)).mono fun _ => correct d
end Gravity.GraphNetwork
