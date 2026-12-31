module
public import Gravity.TorusEinstein

/-! The four normal projections set the remaining time derivatives
of the gauge covector. The homogeneous wave law then removes the
gauge correction from the full nonlinear metric equation. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPropagation
open HarmonicJets (Index Vec)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusFieldLimit Set

def harmonic (X : Field) := ∀ z : Torus, ∀ i, clock X i (0,z) = 0

def velocity (X : Field) (z : Torus) : Vec := fun i => diff 0 (clock X i) (0,z)

variable {X : Field} {I : Set ℝ} {B κ : ℝ} {T : Slab} {N β}

theorem spatial (s : Region I X) (t : (0:ℝ) ∈ I) (c : harmonic X)
    (z : Torus) (i : Index) (j : Fin 3) : diff j.succ (clock X i) (0,z) = 0 := by
  have u := (TorusUniform.clock s t i).smooth z
  rw [diffAlong u]
  have e : (fun r => clock X i (line (0,z) j.succ r)) = fun _ => 0 :=
    funext fun _ => c _ i
  rw [e,deriv_const]

theorem initial (cal : 2 * B * κ = 1) (s : Region I X) (t : (0:ℝ) ∈ I)
    (a : SplitField I X N β) (eq : Equations B X 0) (c : harmonic X)
    (h : constraints κ X (N 0) (β 0)) (z : Torus) (k : Index) :
    state (clock X k) (0,z) = 0 := by
  have e (i j : Index) : diff i (clock X j) (0,z) = if i = 0 then velocity X z j else 0 := by
    cases i using Fin.cases with
    | zero => simp [velocity]
    | succ i => simpa using spatial s t c z j i
  have v : residual κ X (0,z) = temporal (velocity X z) := by
    funext i j
    rw [reduced cal (eq.2 z),e,e,c,c,zero_mul,sub_zero,add_comm,temporal]
  have l := initialTime h z _ (a 0 t z) v
  exact Prod.ext (c z k) (funext fun i => by
    change diff i (clock X k) (0,z) = 0
    rw [e,l,ite_self])

theorem propagate (cal : 2 * B * κ = 1) (s : Region I X)
    (j : T.closed ⊆ I) (a : SplitField I X N β)
    (eq : ∀ t, t ∈ T.closed → Equations B X t)
    (c : harmonic X) (h : constraints κ X (N 0) (β 0)) (t : ℝ) (ht : t ∈ T.closed)
    (z : Torus) (k : Index) : state (clock X k) (t,z) = 0 := by
  have nz : B ≠ 0 := by intro b; simp [b] at cal
  have u : 0 ∈ T.closed := T.zero
  exact TorusUniqueness.uniqueness s a j (fun _ r => TorusUniform.clock s r k)
    (fun p r => TorusCarrier.wave s (p := p) (j (Set.Ioo_subset_Icc_self r))
      (TorusConstraintWave.interior nz s j eq p r) k)
    (fun y => initial cal s (j (u)) a (eq 0 u) c h y k) t ht z

theorem einstein (cal : 2 * B * κ = 1) (s : Region I X)
    (j : T.closed ⊆ I) (a : SplitField I X N β)
    (eq : ∀ t, t ∈ T.closed → Equations B X t)
    (c : harmonic X) (h : constraints κ X (N 0) (β 0)) (t : ℝ) (ht : t ∈ T.closed)
    (z : Torus) : Einstein κ X (t,z) := by
  have e := propagate cal s j a eq c h t ht z
  have b (k : Index) : clock X k (t,z) = 0 := congrArg Prod.fst (e k)
  have d (k i : Index) : diff i (clock X k) (t,z) = 0 :=
    congrFun (congrArg Prod.snd (e k)) i
  apply reverseZero
  intro i l
  rw [reduced cal ((eq t ht).2 z),b,b,d,d]
  norm_num

end Gravity.TorusPropagation
