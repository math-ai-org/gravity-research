module
public import Gravity.HarmonicDensity
public import Gravity.TorusCoordinates

/-! Polarize the rank-one identity of the harmonic density in the
derivative covectors. A time covector with negative norm determines
the lapse, shift and inverse spatial metric in these identities. -/
noncomputable section
@[expose] public section
namespace Gravity.HarmonicCone
open HarmonicJets HarmonicSymbol HarmonicDensity

def gram (x y : Vec) := ∑ i, sign i * x i * y i

theorem square (x : Vec) : gram x x = squared x := by
  simp [gram,squared,sq,mul_assoc]

theorem addition (x y : Vec) :
    squared (x+y) = squared x + squared y + 2 * gram x y := by
  simp only [squared,gram,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem directionAdd (x y : Vec) (u : Value) :
    direction (x+y) u = direction x u + direction y u := by
  apply Prod.ext
  · funext i j k; exact add_mul _ _ _
  · funext i; exact add_mul _ _ _

def block (B v : ℝ) (x y : Vec) (u w : Value) :=
  cross B v x (direction y u) w

theorem diagonal (B v : ℝ) (x : Vec) {u w : Value} (hu : Sym u) (hw : Sym w) :
    block B v x x u w =
      -v * squared x * (B / 2 * (contraction u.1 w.1 - tr u.1 * tr w.1 / 2) + u.2*w.2) := by
  have a := HarmonicDensity.derivative B v x 0 hu hw
  have b := HarmonicDensity.derivative B v x (direction x u) (u := 0) (fun _ _ => rfl) hw
  simp only [zero_add,map_add,map_smul] at a b
  have e := a.unique b
  have zero : cross B v x 0 w = 0 := by simp [cross]
  rw [zero,zero_add,pairing,pairing] at e
  simpa [block,HarmonicSymbol.contraction,tr] using e.symm

theorem expandBlock (B v : ℝ) (x y : Vec) (u w : Value) :
    block B v (x+y) (x+y) u w =
      block B v x x u w + block B v y y u w + block B v x y u w + block B v y x u w := by
  simp only [block,cross,LinearMap.comp_apply,directionAdd,map_add,LinearMap.add_apply]
  ring

theorem polarize (B v : ℝ) (x y : Vec) {u w : Value} (hu : Sym u) (hw : Sym w) :
    block B v x y u w + block B v y x u w =
      -2 * v * gram x y * (B / 2 * (contraction u.1 w.1 - tr u.1 * tr w.1 / 2) + u.2*w.2) := by
  have e := expandBlock B v x y u w
  rw [diagonal _ _ _ hu hw,diagonal _ _ _ hu hw,diagonal _ _ _ hu hw,addition] at e
  linear_combination -e

abbrev Axis := Fin 3

def lapse (t : Vec) := Real.sqrt (-1 / squared t)
def shift (t x : Vec) := -gram t x / squared t
def inverse (t x y : Vec) := gram x y - gram t x * gram t y / squared t

theorem lapsePos {t : Vec} (ht : squared t < 0) : 0 < lapse t :=
  Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (by norm_num) ht)

theorem timeSpace (B v : ℝ) {t : Vec} (ht : squared t < 0) (x : Vec)
    {u w : Value} (hu : Sym u) (hw : Sym w) :
    block B v t x u w + block B v x t u w = -2 * shift t x * block B v t t u w := by
  rw [polarize _ _ _ _ hu hw,diagonal _ _ _ hu hw,shift]
  have ne := ht.ne
  field_simp

theorem spaceSpace (B v : ℝ) {t : Vec} (ht : squared t < 0) (x y : Vec)
    {u w : Value} (hu : Sym u) (hw : Sym w) :
    block B v x y u w + block B v y x u w =
      2 * (shift t x * shift t y - lapse t ^ 2 * inverse t x y) * block B v t t u w := by
  rw [polarize _ _ _ _ hu hw,diagonal _ _ _ hu hw,shift,shift,lapse,inverse,
    Real.sq_sqrt (div_pos_of_neg_of_neg (by norm_num) ht).le]
  have ne := ht.ne
  field_simp
  ring

end Gravity.HarmonicCone
