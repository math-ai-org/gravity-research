module
public import Gravity.ClockCurvedFrame

/-! The differential in the gradient and Hessian directions of a
metric and scalar variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff
variable (b c e : ℝ) (k : Matrix3) (v : ℝ)

def gradientJet (i : I) : I → ℝ := Pi.single i 1
def hessianJet (i j : I) : Matrix3 := Pi.single j (gradientJet i)

def dPotential (A : Matrix3) (w : Spatial) :=
  fderiv ℝ (fun p : Matrix3 × Spatial => potential b c e p.1 p.2) (A,w)

theorem direction (A : Matrix3) (w h : Spatial) :
    dPotential b c e A w (0,h) = deriv (fun t : ℝ => potential b c e A (w+t • h)) 0 := by
  have d := (smoothPotential b c e).differentiable (by simp) (A,w)
  rw [dPotential,← d.lineDeriv_eq_fderiv]
  simp [lineDeriv]

theorem highest (A : Matrix3) (w : Spatial) (h : Second) :
    dPotential b c e A w (0,0,h) = leading b e A h := by
  rw [direction]
  have eq : (fun t : ℝ => potential b c e A (w + t • ((0,h) : Spatial))) =
      fun t => potential b c e A w + t * leading b e A h := by
    funext t
    rw [← principalChange b c e A w h t]
    change potential b c e A (w.1 + t • (0 : First),w.2+t • h) = _
    simp
  rw [eq]
  simp

theorem inFrame (u n : I → ℝ) (H : Matrix3) (s : Second) :
    dPotential b c e unitMetric ((0,u),s) (0,firstJet k v n,secondJet k v H) =
      deriv (density b c e k v u n H) 0 := by
  rw [direction]
  simp_rw [backgroundPath]
  exact deriv_add_const _

def linearJet (k : Matrix3) (v : ℝ) (i : I) : Matrix3 × Spatial :=
  (0,firstJet k v (gradientJet i),0)

def quadraticJet (k : Matrix3) (v : ℝ) (i j : I) : Matrix3 × Spatial :=
  (0,0,secondJet k v (hessianJet i j))

theorem expand (n : I → ℝ) (H : Matrix3) :
    ((0,firstJet k v n,secondJet k v H) : Matrix3 × Spatial) =
      ∑ i, (n i • linearJet k v i + ∑ j, H j i • quadraticJet k v i j) := by
  ext <;> simp [linearJet,quadraticJet,firstJet,secondJet,hessianJet,gradientJet,
    Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,ite_apply,mul_ite] <;> ring

theorem components (A : Matrix3) (w : Spatial) (n : I → ℝ) (H : Matrix3) :
    dPotential b c e A w (0,firstJet k v n,secondJet k v H) =
    ∑ i, (dPotential b c e A w (linearJet k v i) * n i +
      ∑ j, leading b e A (secondJet k v (hessianJet i j)) * H j i) := by
  rw [expand]
  simp only [map_sum,map_add,map_smul,smul_eq_mul,quadraticJet,highest,mul_comm]

end Gravity.ClockKinetic.Jet
