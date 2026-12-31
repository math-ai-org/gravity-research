module
public import Gravity.TorusElliptic

/-! Lift the uniform Schur bound to the energy of the eleven-component
system, before the change from momentum to normal velocity. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCoercive
open TorusModes TorusParseval TorusFrame TorusWave TorusGraph TorusPrincipal
open TorusMaterial TorusElliptic TorusCharacteristics MeasureTheory
open TorusMultiplication (operator action scalar commute)
open scoped RealInnerProductSpace

def dot (u v : Axis → H) (z : Torus) :=
  ∑ i, ∑ a, read 0 (u i) z a * read 0 (v i) z a

theorem parseval (u v : Axis → H) :
    Integrable (dot u v) volume48 ∧ ∑ i, ⟪u i,v i⟫ = ∫ z, dot u v z ∂volume48 := by
  have h (i : Axis) := TorusSynthesis.inner (u i) (v i)
  unfold dot
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem readSum (s : Finset Axis) (u : Axis → H) :
    ∀ᵐ z ∂volume48, read 0 (∑ i ∈ s, u i) z = ∑ i ∈ s, read 0 (u i) z := by
  induction s using Finset.induction_on with
  | empty => simpa using TorusSynthesis.scale 0 (0:H)
  | @insert i s hi ih =>
    filter_upwards [ih,readAdd 0 (u i) (∑ j ∈ s, u j)] with z a b
    rw [Finset.sum_insert hi,Finset.sum_insert hi,b,a]

variable (c : Chart)

def raised (u : Axis → H) (i : Axis) := ∑ j, operator (q c i j) (u j)

theorem raisedValue (u : Axis → H) (i : Axis) :
    ∀ᵐ z ∂volume48, ∀ a, read 0 (raised c u i) z a =
      ∑ j, spatialField c i j z * read 0 (u j) z a := by
  filter_upwards [readSum Finset.univ (fun j => operator (q c i j) (u j)),
    ae_all_iff.mpr (fun j => action (q c i j) (u j))] with z h e
  intro a
  rw [raised,h,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [e]; rfl

def Lower (ell : ℝ) :=
  ∀ z u, ell * square u ≤ quadratic (fun i j => spatialField c i j z) u

theorem lower {ell : ℝ} (h : Lower c ell) (u : Axis → H) :
    ell * ∑ i, ‖u i‖^2 ≤ ∑ i, ⟪u i,raised c u i⟫ := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [(parseval u u).2,(parseval u (raised c u)).2,← integral_const_mul]
  apply integral_mono_ae ((parseval u u).1.const_mul _) (parseval _ _).1
  filter_upwards [ae_all_iff.mpr (raisedValue c u)] with z hz
  unfold dot
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_comm (f := fun i a =>
    read 0 (u i) z a * read 0 (raised c u i) z a)]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [quadratic,square,hz,← sq] using h z (fun i => read 0 (u i) z a)

theorem regular {B : ℝ} (hB : B ≠ 0) {ell k : ℝ} (pos : 0 < ell) (le : ell ≤ 1)
    (bound : Lower c ell) (hk : 0 ≤ k)
    (inv : ‖TorusJacobian.backward (system c hB).D‖ ^ 2 ≤ k * ell) :
    Regular (wave (system c hB)) k ell := by
  refine ⟨pos,le,hk,inv,TorusMultiplication.symmetric (lapseField c),
    fun i => TorusMultiplication.symmetric (shiftField c i),?_,
    fun i j l => commute (shiftField c i) (q c j l),lower c bound⟩
  intro i j u v
  change ⟪operator (scalar (spatialField c i j)) u,v⟫ =
    ⟪u,operator (scalar (spatialField c j i)) v⟫
  rw [spatialSym c i j]
  exact TorusMultiplication.symmetric _ _ _

theorem uniform {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (a : X → Chart) (cont : ∀ i j, Continuous fun x => spatialField (a x) i j) :
    ∃ ell : ℝ, 0 < ell ∧ ell ≤ 1 ∧ ∀ x, Lower (a x) ell := by
  obtain ⟨ell,hp,hl,h⟩ := TorusElliptic.uniform
    (fun x : X × Torus => fun i j => spatialField (a x.1) i j x.2)
    (fun i j => ((cont i j).comp continuous_fst).eval continuous_snd)
    (fun x _ hu => positive (a x.1) x.2 hu)
  exact ⟨ell,hp,hl,fun x z => h (x,z)⟩

end Gravity.TorusCoercive
