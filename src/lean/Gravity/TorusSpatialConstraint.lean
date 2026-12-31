module
public import Gravity.TorusEinsteinLimit

/-! The four constraints can be evaluated without a second time
derivative. The spatial curvature uses only the three spatial
connection matrices and their spatial derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSpatialConstraint
open HarmonicJets (Index Vec Two)
open TorusCoordinates (Mat)
open TorusContraction TorusEinstein TorusPivot TorusBianchi
open TorusCoordinateField TorusPartial
open TorusRicci (ricci)
open TorusSpacetime (Field)
open scoped Matrix

abbrev SpatialCurvature := Fin 3 → Fin 3 → Mat
def restrict (R : Curvature) : SpatialCurvature := fun i j => R i.succ j.succ

def spatial (S : Mat) (W : SpatialCurvature) : Vec :=
  Fin.cons (-(∑ i, ∑ j, (W i j * S) i.succ j.succ) / 2)
    (fun j => ∑ i, (W i j * S) i.succ 0)

def matter (S : Mat) (w : Vec) : Vec := fun j =>
  (S *ᵥ w) 0 * w j - (if j = 0 then w ⬝ᵥ S *ᵥ w else 0) / 2

def constraints (κ : ℝ) (S : Mat) (W : SpatialCurvature) (w : Vec) :=
  ∀ j, spatial S W j = κ * matter S w j

variable {S g : Mat} {R : Curvature}

theorem projected (s : Symmetric g) (h : IsUnit g.det) (U : Two)
    (u : ∀ i j, U i j = U j i) (j : Index) :
    projection (g⁻¹ 0) (reverse g U) j =
    (∑ b, U j b * g⁻¹ b 0) - (if j = 0 then trace g⁻¹ U else 0) / 2 := by
  have e : (∑ b, g⁻¹ 0 b * g b j) = if 0 = j then 1 else 0 := by
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ h,Matrix.one_apply]
  simp only [projection,reverse,mul_sub,mul_div_assoc',← mul_assoc,
    Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,e]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [TorusConnection.symInv s 0 i,u i j,mul_comm]
  · by_cases b : j = 0 <;> simp [b,Ne.symm]

theorem trace (s : Symmetric S) (R : Curvature) :
    TorusEinstein.trace S (fun i j => ric R i j) =
      ∑ i, ∑ j, (R i j * S) i j := by
  simp only [TorusEinstein.trace,ric,Matrix.of_apply,Finset.mul_sum,Matrix.mul_apply]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => by rw [s j a,mul_comm]

theorem split (r : Anti R) (a : Skew S R) :
    (∑ i, ∑ j, (R i j * S) i j) =
    2 * (∑ i : Fin 3, (R i.succ 0 * S) i.succ 0) +
      ∑ i : Fin 3, ∑ j : Fin 3, (R i.succ j.succ * S) i.succ j.succ := by
  have z : (R 0 0 * S) 0 0 = 0 := by linarith [a 0 0 0 0]
  have b (i : Fin 3) : (R 0 i.succ * S) 0 i.succ = (R i.succ 0 * S) i.succ 0 := by
    rw [a 0 i.succ 0 i.succ,r 0 i.succ,neg_mul,Matrix.neg_apply,neg_neg]
  simp only [Fin.sum_univ_succ (n := 3),z,zero_add,b,Finset.sum_add_distrib]
  ring

theorem spatialProjection (s : Symmetric g) (h : IsUnit g.det) (r : Anti R)
    (a : Skew g⁻¹ R) (u : Symmetric (ric R)) (j : Index) :
    projection (g⁻¹ 0) (reverse g (fun i j => ric R i j)) j =
      spatial g⁻¹ (restrict R) j := by
  have b : (∑ b, ric R j b * g⁻¹ b 0) = ∑ i, (R i j * g⁻¹) i 0 := by
    simp only [ric,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  have z : (R 0 j * g⁻¹) 0 0 = 0 := by linarith [a 0 j 0 0]
  rw [projected s h _ u,b,trace (TorusConnection.symInv s),split r a,Fin.sum_univ_succ (n := 3),
    z,zero_add]
  cases j using Fin.cases <;> simp [spatial,restrict]
  ring

theorem matterProjection (s : Symmetric g) (h : IsUnit g.det) (w : Vec) (j : Index) :
    projection (g⁻¹ 0) (reverse g (gradientSquare w)) j = matter g⁻¹ w j := by
  have t : TorusEinstein.trace g⁻¹ (gradientSquare w) = w ⬝ᵥ g⁻¹ *ᵥ w := by
    simp only [TorusEinstein.trace,gradientSquare,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [projected s h (gradientSquare w) (fun i j => mul_comm (w i) (w j)),t,matter]
  congr 1
  rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [TorusConnection.symInv s i 0,gradientSquare]; ring


open TorusADM (Shift)
open TorusParseval (Torus)

theorem normalProjection {N : ℝ} {β : Shift} (a : TorusADM.Split g N β) (s : Symmetric g)
    (U : Two) (j : Index) : projection (normal N β) U j = -N * projection (g⁻¹ 0) U j := by
  rw [projection,projection,Finset.mul_sum]
  have hn := a.lapse
  exact Finset.sum_congr rfl fun i _ => by
    rw [TorusADM.inverseTime a s,normal,Pi.smul_apply,smul_eq_mul]
    field_simp

theorem sufficient {X : Field} {I : Set ℝ} {κ : ℝ} {N : Torus → ℝ} {β : Torus → Shift}
    (s : Region I X) (t : (0:ℝ) ∈ I) (a : ∀ z, TorusADM.Split (G X (0,z)) (N z) (β z))
    (h : ∀ z, constraints κ (G X (0,z))⁻¹ (restrict (curvature X (0,z))) (w X (0,z))) :
    TorusEinstein.constraints κ X N β := by
  intro z j
  let p : Event := (0,z)
  have l : Symmetric (G X p) := TorusTetrad.symmetry _
  have b : IsUnit (G X p).det := TorusADM.invertible (a z) l
  have c : Skew (G X p)⁻¹ (curvature X p) := by
    intro i k r u
    have m := curvatureSkew s (p := p) t i k r u
    change (curvature X p i k * TorusDensitized.H (G X p)) r u =
      -(curvature X p i k * TorusDensitized.H (G X p)) u r at m
    simp only [TorusDensitized.H,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← mul_neg] at m
    exact mul_left_cancel₀ (TorusDensitized.positive (TorusJetDensity.regular (s.chart p t))).ne' m
  have v : Symmetric (ric (curvature X p)) := fun i k =>
    (ricciValue s (p := p) t i k).trans (contraction s t k i).symm
  have e : ricci X p = fun i k => ric (curvature X p) i k :=
    funext fun i => funext fun k => (ricciValue s (p := p) t i k).symm
  change projection (normal (N z) (β z)) (reverse (G X p) (ricci X p)) j =
    κ * projection (normal (N z) (β z)) (reverse (G X p) (gradientSquare (w X p))) j
  rw [normalProjection (a z) l,normalProjection (a z) l,e,spatialProjection l b (anti X p) c v,
    matterProjection l b,h z]
  ring
end Gravity.TorusSpatialConstraint
