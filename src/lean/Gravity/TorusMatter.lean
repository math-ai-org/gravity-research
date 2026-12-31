module
public import Gravity.TorusADM

/-! Separate the scalar component of the gauge-fixed Lagrangian and
its canonical momentum, prior to any equation of motion. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMatter
open HarmonicDensity HarmonicJets TorusCoordinates TorusFrame
open HarmonicCone (gram)
open HarmonicSymbol (squared)

theorem symmetry (u v : Vec) : gram u v = gram v u :=
  Finset.sum_congr rfl fun i _ => by ring

theorem add (u v w : Vec) : gram u (v+w) = gram u v + gram u w := by
  simp [gram,mul_add,Finset.sum_add_distrib]

theorem scale (u v : Vec) (a : ℝ) : gram u (a • v) = a * gram u v := by
  simp only [gram,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem square (u v : Vec) (a : ℝ) :
    gram (u + a • v) (u + a • v) = gram u u + 2*a*gram v u + a^2*gram v v := by
  rw [add,scale,symmetry _ u,add,scale,symmetry u v,symmetry _ v,add,scale]
  ring

theorem gravitational (B v : ℝ) (x y : Data) :
    form B v x y =
      form B v (x.1,0) (y.1,0) - v/2 * gram x.2 y.2 := by
  have a : (curvature - HarmonicDensity.gauge) x y = (curvature - HarmonicDensity.gauge) (x.1,0) (y.1,0) := by
    simp only [curvature,HarmonicDensity.gauge,product,connection,jet,clock,trace,LinearMap.sum_apply,
      LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk]
  have b (u w : Data) : scalar u w = gram u.2 w.2 := by
    simp only [scalar,product,field,gram,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,mul_assoc]
  have e : gram 0 0 = 0 := by simp [gram]
  change v * (B * (curvature - HarmonicDensity.gauge) x y - (1/2:ℝ) * scalar x y) =
    v * (B * (curvature - HarmonicDensity.gauge) (x.1,0) (y.1,0) - (1/2:ℝ) * scalar (x.1,0) (y.1,0)) - _
  rw [a,b,b,e]
  ring

theorem crossValue (B v : ℝ) (t : Vec) (x : Data) (u : Value) :
    cross B v t x u = cross B v t (x.1,0) u - v * gram t x.2 * u.2 := by
  have e : (direction t u).2 = u.2 • t := funext fun i => mul_comm _ _
  have z (y : Vec) : gram y 0 = 0 := by simp [gram]
  change form B v x (direction t u) + form B v (direction t u) x =
    form B v (x.1,0) (direction t u) + form B v (direction t u) (x.1,0) - _
  rw [gravitational B v x,gravitational B v (direction t u) x,
    gravitational B v (x.1,0) (direction t u),gravitational B v (direction t u) (x.1,0),e]
  simp only [z,symmetry 0,scale,symmetry x.2 t,symmetry (u.2 • t)]
  ring

theorem offsetValue (B v : ℝ) (t : Vec) (x : Data) :
    offset B v t x = ((offset B v t (x.1,0)).1,-v * gram t x.2) := by
  apply Prod.ext
  · funext i j
    simp only [offset,represent,HarmonicDensity.coefficient]
    rw [crossValue B v t x,crossValue B v t x]
    simp [dyad]
  · change cross B v t x (0,1) = _
    rw [crossValue]
    have zero : (direction t (0,1)).1 = 0 := by
      funext i j k
      change t i * (0 : Two) j k = _
      simp
    have e : cross B v t (x.1,0) (0,1) = 0 := by
      change form B v (x.1,0) (direction t (0,1)) + form B v (direction t (0,1)) (x.1,0) = _
      rw [gravitational B v (x.1,0),gravitational B v (direction t (0,1)),zero]
      simp [gram,show ((0,0):Data) = 0 from rfl]
    rw [e]
    simp


def energy (B v : ℝ) (t : Vec) (x : Data) (p : Value) :=
  let u := HarmonicSymbol.velocity B v t (offset B v t x) p
  HarmonicSymbol.dual p u.1 u.2 - density B v (x + direction t u)

def scalarEnergy (v : ℝ) (t y : Vec) (b : ℝ) :=
  (b + v * gram t y)^2 / (2 * (-v * squared t)) + v/2 * gram y y

theorem critical (v : ℝ) (t y : Vec) (b : ℝ) (hv : 0 < v) (ht : squared t < 0) :
    let u := (-v * squared t)⁻¹ * (b - -v * gram t y)
    b * u + v/2 * gram (y + u • t) (y + u • t) = scalarEnergy v t y b := by
  dsimp only
  rw [square,HarmonicCone.square t,scalarEnergy]
  have k := ht.ne
  field_simp
  ring

def gravity (B v : ℝ) (t : Vec) (x : Three) (p : Two) :=
  let u := HarmonicSymbol.velocity B v t (offset B v t (x,0)) (p,0)
  HarmonicSymbol.contraction p u.1 -
    density B v (x + (direction t u).1,0)

theorem split (B v : ℝ) (t : Vec) (x : Data) (p : Value) (hv : 0 < v) (ht : squared t < 0) :
    energy B v t x p = gravity B v t x.1 p.1 + scalarEnergy v t x.2 p.2 := by
  let u := HarmonicSymbol.velocity B v t (offset B v t x) p
  let w := HarmonicSymbol.velocity B v t (offset B v t (x.1,0)) (p.1,0)
  have e : u.1 = w.1 := by unfold u; rw [offsetValue]; rfl
  have c : (direction t u).1 = (direction t w).1 := by
    change (fun a i j => t a * u.1 i j) = (fun a i j => t a * w.1 i j)
    rw [e]
  have f : (direction t u).2 = u.2 • t := funext fun i => mul_comm _ _
  have k : p.2 * u.2 + v/2 * gram (x.2 + u.2 • t) (x.2 + u.2 • t) =
      scalarEnergy v t x.2 p.2 := by
    unfold u
    rw [offsetValue]
    exact critical v t x.2 p.2 hv ht
  change HarmonicSymbol.contraction p.1 u.1 + p.2 * u.2 -
    form B v (x + direction t u) (x + direction t u) =
    HarmonicSymbol.contraction p.1 w.1 -
      form B v (x.1 + (direction t w).1,0) (x.1 + (direction t w).1,0) + _
  rw [gravitational B v (x + direction t u),Prod.fst_add,Prod.snd_add,c,f,e,← k]
  ring
end Gravity.TorusMatter
