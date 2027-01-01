module
public import Gravity.TorusUniqueness

/-! Metric, stress tensor and Einstein tensor of one solution. The
normal constraint uses the unit normal to the initial slice. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEinstein
open HarmonicJets (Index Two Vec)
open TorusCoordinates (Mat)
open TorusSpacetime (Field)
open TorusADM (Shift)
open TorusCoordinateField TorusPartial TorusRecovery TorusRicci
open TorusParseval (Torus)
open scoped Matrix

def gradientSquare (w : Vec) : Two := fun i j => w i * w j
def trace (K : Mat) (U : Two) := ∑ i, ∑ j, K i j * U i j
def reverse (G : Mat) (U : Two) : Two := fun i j => U i j - G i j * trace G⁻¹ U / 2
def einstein (X : Field) (p : Event) := reverse (G X p) (ricci X p)
def stress (X : Field) (p : Event) := reverse (G X p) (gradientSquare (w X p))
def residual (κ : ℝ) (X : Field) (p : Event) : Two :=
  fun i j => ricci X p i j - κ * w X p i * w X p j

def Einstein (κ : ℝ) (X : Field) (p : Event) :=
  ∀ i j, einstein X p i j = κ * stress X p i j

def normal (N : ℝ) (β : Shift) : Vec := N⁻¹ • TorusADM.normal β
def projection (v : Vec) (U : Two) (j : Index) := ∑ i, v i * U i j

def constraints (κ : ℝ) (X : Field) (N : Torus → ℝ) (β : Torus → Shift) :=
  ∀ z j, projection (normal (N z) (β z)) (einstein X (0,z)) j =
    κ * projection (normal (N z) (β z)) (stress X (0,z)) j

theorem difference (κ : ℝ) (X : Field) (p : Event) (i j : Index) :
    reverse (G X p) (residual κ X p) i j = einstein X p i j - κ * stress X p i j := by
  have e : trace (G X p)⁻¹ (residual κ X p) =
      trace (G X p)⁻¹ (ricci X p) - κ * trace (G X p)⁻¹ (gradientSquare (w X p)) := by
    simp only [trace,residual,gradientSquare,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [reverse,e,einstein,stress,reverse,reverse,residual,gradientSquare]
  ring

theorem reverseZero (κ : ℝ) (X : Field) (p : Event) (e : ∀ i j, residual κ X p i j = 0) :
    Einstein κ X p := by
  intro i j
  apply sub_eq_zero.mp
  rw [← difference]
  simp [reverse,e,trace]

theorem constrained {κ : ℝ} {X : Field} {N : Torus → ℝ} {β : Torus → Shift}
    (a : constraints κ X N β) (z : Torus) (j : Index) :
    projection (normal (N z) (β z)) (reverse (G X (0,z)) (residual κ X (0,z))) j = 0 := by
  have e := a z j
  simp only [projection,difference,mul_sub,Finset.sum_sub_distrib,← mul_assoc]
  rw [show (∑ i, normal (N z) (β z) i * κ * stress X (0,z) i j) =
      κ * projection (normal (N z) (β z)) (stress X (0,z)) j from by
    rw [projection,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  exact sub_eq_zero.mpr e

theorem reduced {B κ : ℝ} {X : Field} {p : Event}
    (cal : 2 * B * κ = 1) (eq : TorusReduced.equation B X p) (i j : Index) :
    residual κ X p i j = (diff j (clock X i) p + diff i (clock X j) p -
      clock X i p * clock X j p) / 2 := by
  have a := eq i j
  unfold TorusReduced.correction at a
  have nz : 2 * B ≠ 0 := left_ne_zero_of_mul_eq_one cal
  apply mul_left_cancel₀ nz
  unfold residual
  linear_combination 2 * a - w X p i * w X p j * cal


def temporal (b : Vec) : Two := fun i j =>
  ((if i = 0 then b j else 0) + (if j = 0 then b i else 0)) / 2

theorem temporalTrace {K : Mat} (s : TorusPivot.Symmetric K) (b : Vec) :
    trace K (temporal b) = ∑ i, K 0 i * b i := by
  simp only [trace,temporal,mul_div_assoc',mul_add,mul_ite,mul_zero,← Finset.sum_div,
    Finset.sum_add_distrib]
  simp [s _ 0,Finset.sum_ite_irrel]

theorem temporalProjection {g : Mat} (s : TorusPivot.Symmetric g) (h : IsUnit g.det)
    (b : Vec) (j : Index) :
    projection (g⁻¹ 0) (reverse g (temporal b)) j = g⁻¹ 0 0 * b j / 2 := by
  have k : (∑ i, g⁻¹ 0 i * g i j) = if 0 = j then 1 else 0 := by
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ h,Matrix.one_apply]
  simp only [projection,reverse,temporalTrace (TorusConnection.symInv s) b,
    temporal,mul_sub,mul_div_assoc',← mul_assoc,mul_add,mul_ite,mul_zero,
    Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,k]
  by_cases e : j = 0
  · subst j; simp; ring
  · simp [e,Ne.symm e]

theorem normalVelocity {g : Mat} {N : ℝ} {β : Shift} (b : Vec)
    (s : TorusPivot.Symmetric g) (h : TorusADM.Split g N β) (j : Index)
    (u : projection (normal N β) (reverse g (temporal b)) j = 0) : b j = 0 := by
  have n := h.lapse
  have v (i : Index) : g⁻¹ 0 i = -N⁻¹ * normal N β i := by
    rw [TorusADM.inverseTime h s,normal,Pi.smul_apply,smul_eq_mul]
    field_simp
  have k : g⁻¹ 0 0 ≠ 0 := by
    rw [v,normal,Pi.smul_apply,smul_eq_mul,TorusADM.normal,Fin.cons_zero,mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero n.ne')) (inv_ne_zero n.ne')
  have y := temporalProjection s (TorusADM.invertible h s) b j
  have l : projection (g⁻¹ 0) (reverse g (temporal b)) j =
      -N⁻¹ * projection (normal N β) (reverse g (temporal b)) j := by
    simp only [projection,v,Finset.mul_sum,mul_assoc]
  rw [l,u,mul_zero] at y
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp y.symm).resolve_right (by norm_num))).resolve_left k

theorem initialTime {κ : ℝ} {X : Field} {N : Torus → ℝ} {β : Torus → Shift}
    (a : constraints κ X N β) (z : Torus) (b : Vec)
    (h : TorusADM.Split (G X (0,z)) (N z) (β z))
    (e : residual κ X (0,z) = temporal b) (j : Index) : b j = 0 := by
  apply normalVelocity b (TorusTetrad.symmetry _) h j
  rw [← e]
  exact constrained a z j
end Gravity.TorusEinstein
