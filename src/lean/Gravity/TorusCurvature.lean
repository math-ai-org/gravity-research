module
public import Gravity.TorusMatrixRules
import Mathlib.Tactic.NoncommRing

/-! Curvature as the commutator of covariant derivatives. The
cyclic identity and both metric skew symmetries are proved on
an open set, before any equation of motion is used. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCurvature
open TorusPartial TorusMatrixRules Filter
open TorusCoordinates (Mat)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

abbrev Family := Index → Event → Mat

def R (A : Family) (i j : Index) (p : Event) :=
  diff i (A j) p - diff j (A i) p + A i p * A j p - A j p * A i p

def exterior (A : Family) (i j k : Index) (p : Event) :=
  diff i (R A j k) p + A i p * R A j k p - R A j k p * A i p

def Compatible (G : Event → Mat) (A : Family) (p : Event) :=
  ∀ i, diff i G p = G p * A i p + (A i p)ᵀ * G p

variable {A : Family} {p : Event} {G : Event → Mat}

theorem antisym (A : Family) (i j : Index) : R A i j = fun p => -R A j i p := by
  funext p
  unfold R
  abel

theorem smoothR (a : ∀ i, smooth (A i) p) (i j : Index) : smooth (R A i j) p :=
  sub (add (sub ((a j).diff i) ((a i).diff j)) (mul (a i) (a j))) (mul (a j) (a i))

theorem derivative (a : ∀ i, smooth (A i) p) (i j k : Index) :
    diff i (R A j k) p = diff i (diff j (A k)) p - diff i (diff k (A j)) p +
      (diff i (A j) p * A k p + A j p * diff i (A k) p) -
      (diff i (A k) p * A j p + A k p * diff i (A j) p) := by
  unfold R
  rw [diffSub (add (sub ((a k).diff j) ((a j).diff k)) (mul (a j) (a k))) (mul (a k) (a j)),
    diffAdd (sub ((a k).diff j) ((a j).diff k)) (mul (a j) (a k)),
    diffSub ((a k).diff j) ((a j).diff k),diffMul (a j) (a k),diffMul (a k) (a j)]

theorem cyclic (a : ∀ i, smooth (A i) p) (i j k : Index) :
    exterior A i j k p + exterior A j k i p + exterior A k i j p = 0 := by
  simp only [exterior,derivative a,commute (a k) i j,commute (a j) i k,commute (a i) j k]
  unfold R
  noncomm_ring

theorem second (g : smooth G p) (a : ∀ i, smooth (A i) p)
    (c : ∀ᶠ q in 𝓝 p, Compatible G A q) (i j : Index) :
    diff i (diff j G) p =
      (G p * A i p + (A i p)ᵀ * G p) * A j p + G p * diff i (A j) p +
      ((diff i (A j) p)ᵀ * G p + (A j p)ᵀ * (G p * A i p + (A i p)ᵀ * G p)) := by
  have h : diff j G =ᶠ[𝓝 p] fun q => G q * A j q + (A j q)ᵀ * G q :=
    c.mono fun _ e => e j
  rw [TorusRules.congr h,diffAdd (mul g (a j)) (mul (trans (a j)) g),
    diffMul g (a j),diffMul (trans (a j)) g,diffTrans (a j),c.self_of_nhds i]

theorem skew (g : smooth G p) (a : ∀ i, smooth (A i) p)
    (c : ∀ᶠ q in 𝓝 p, Compatible G A q) (i j : Index) :
    G p * R A i j p + (R A i j p)ᵀ * G p = 0 := by
  have e := sub_eq_zero.mpr (commute g i j)
  rw [second g a c,second g a c] at e
  refine Eq.trans ?_ e
  simp only [R,Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_add]
  noncomm_ring


theorem exteriorSkew (g : smooth G p) (a : ∀ i, smooth (A i) p)
    (c : Compatible G A p) (i j k : Index)
    (s : ∀ᶠ q in 𝓝 p, G q * R A j k q + (R A j k q)ᵀ * G q = 0) :
    G p * exterior A i j k p + (exterior A i j k p)ᵀ * G p = 0 := by
  have r := smoothR a j k
  have m : diff i (fun q => G q * R A j k q + (R A j k q)ᵀ * G q) p = 0 :=
    (TorusRules.congr (show (fun q => G q * R A j k q + (R A j k q)ᵀ * G q)
      =ᶠ[𝓝 p] fun _ => 0 from s) i).trans (zero p i)
  rw [diffAdd (mul g r) (mul (trans r) g),diffMul g r,diffMul (trans r) g,diffTrans r,c i] at m
  have e := s.self_of_nhds
  calc
    _ = ((G p * A i p + (A i p)ᵀ * G p) * R A j k p + G p * diff i (R A j k) p +
        ((diff i (R A j k) p)ᵀ * G p + (R A j k p)ᵀ * (G p * A i p + (A i p)ᵀ * G p))) -
        (A i p)ᵀ * (G p * R A j k p + (R A j k p)ᵀ * G p) -
        (G p * R A j k p + (R A j k p)ᵀ * G p) * A i p := by
      simp only [exterior,Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_add]
      noncomm_ring
    _ = 0 := by rw [m,e,mul_zero,zero_mul,sub_zero,sub_zero]

theorem antiExterior (a : ∀ i, smooth (A i) p) (i j k : Index) :
    exterior A i j k p = -exterior A i k j p := by
  have e : diff i (R A j k) p = -diff i (R A k j) p := by
    have m := (along (smoothR a k j) i).neg.deriv
    rw [diffAlong (smoothR a j k),antisym A j k]
    exact m
  rw [exterior,exterior,e,antisym A j k,Matrix.mul_neg,Matrix.neg_mul]
  abel

theorem densitySkew {g Y : Mat} (n : g.det < 0) (t : TorusPivot.Symmetric g)
    (e : g * Y + Yᵀ * g = 0) (i j : Index) :
    (Y * TorusDensitized.H g) i j = -(Y * TorusDensitized.H g) j i := by
  have k := TorusDensitized.unit n
  have m := congrArg (fun Z : Mat => g⁻¹ * Z * g⁻¹) e
  simp only [mul_add,add_mul,mul_zero,zero_mul] at m
  rw [← mul_assoc,Matrix.nonsing_inv_mul _ k,one_mul,mul_assoc _ (Yᵀ * g),
    mul_assoc Yᵀ,Matrix.mul_nonsing_inv _ k,mul_one] at m
  have s := eq_neg_of_add_eq_zero_left m
  rw [← TorusConnection.transpose (TorusConnection.symInv t),← Matrix.transpose_mul,
    TorusConnection.transpose (TorusConnection.symInv t)] at s
  simp only [TorusDensitized.H,Matrix.mul_smul,Matrix.smul_apply]
  rw [show (Y * g⁻¹) i j = -(Y * g⁻¹) j i from
    congrArg (fun M : Mat => M i j) s,smul_neg]
end Gravity.TorusCurvature
