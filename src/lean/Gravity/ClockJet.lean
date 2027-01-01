module
public import Gravity.ClockShift

/-! The derivative part of the configuration variation in normal
coordinates. The metric variation is 2 K η and the scalar variation V η.
Here η vanishes at the base point. Its first and second derivatives can
be varied independently. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Jet

def conn (k : Matrix3) (n : I → ℝ) (a i j : I) :=
  k a j*n i + k a i*n j - k i j*n a

/-- The derivative of the inverse metric in the connection contributes
the quadratic term. Background second derivatives never multiply η' or η''. -/
def dConn (k : Matrix3) (n : I → ℝ) (H : Matrix3) (t : ℝ) (l a i j : I) :=
  t*conn k (H l) a i j -
    ∑ b, (2*t*k a b*n l) * (t*conn k n b i j)

def ricci (k : Matrix3) (n : I → ℝ) (H : Matrix3) (t : ℝ) :=
  ∑ i, ∑ a, (dConn k n H t a a i i - dConn k n H t i a i a +
    ∑ b, (t*conn k n a i i*(t*conn k n b a b) -
      t*conn k n a i b*(t*conn k n b i a)))

def lap (k : Matrix3) (v : ℝ) (u n : I → ℝ) (H : Matrix3) (t : ℝ) :=
  ∑ i, (t*v*H i i - ∑ a, t*conn k n a i i * (u a+t*v*n a))

def square (v : ℝ) (u n : I → ℝ) (t : ℝ) := ∑ i, (u i + t*v*n i)^2

def density (b c e : ℝ) (k : Matrix3) (v : ℝ) (u n : I → ℝ) (H : Matrix3) (t : ℝ) :=
  -b*ricci k n H t - e*lap k v u n H t - c*square v u n t

theorem quadratic (r s : ℝ) : HasDerivAt (fun t : ℝ => t*r*(t*s)) 0 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  simpa using (d.mul_const r).fun_mul (d.mul_const s)

theorem dConnD (k : Matrix3) (n : I → ℝ) (H : Matrix3) (l a i j : I) :
    HasDerivAt (fun t => dConn k n H t l a i j) (conn k (H l) a i j) 0 := by
  have z (b : I) : HasDerivAt (fun t : ℝ => 2*t*k a b*n l*(t*conn k n b i j)) 0 0 := by
    simpa using (((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (k a b)).mul_const
      (n l)).fun_mul ((hasDerivAt_id' _).mul_const (conn k n b i j)))
  simpa [dConn] using ((hasDerivAt_id' (0:ℝ)).mul_const (conn k (H l) a i j)).fun_sub
    (HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => z b))

theorem ricciD (k : Matrix3) (n : I → ℝ) (H : Matrix3) :
    HasDerivAt (ricci k n H)
      (∑ i, ∑ a, (conn k (H a) a i i - conn k (H i) a i a)) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro a _
  simpa using ((dConnD k n H a a i i).fun_sub (dConnD k n H i a i a)).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      (quadratic (conn k n a i i) (conn k n b a b)).fun_sub
        (quadratic (conn k n a i b) (conn k n b i a))))

theorem lapD (k : Matrix3) (v : ℝ) (u n : I → ℝ) (H : Matrix3) :
    HasDerivAt (lap k v u n H) (∑ i, (v*H i i - ∑ a, conn k n a i i * u a)) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sub
  · simpa using (t.mul_const v).mul_const (H i i)
  apply HasDerivAt.fun_sum
  intro a _
  simpa using (t.mul_const (conn k n a i i)).fun_mul
    (((t.mul_const v).mul_const (n a)).const_add (u a))

theorem squareD (v : ℝ) (u n : I → ℝ) :
    HasDerivAt (square v u n) (∑ i, 2*u i*(v*n i)) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const v).mul_const (n i)).const_add (u i)).fun_pow 2

def velocity (f : X → ℝ) (x : X) (i j : I) := K f i j x

/-- The formal adjoint negates the first lapse derivative and retains
the second. The principal coefficients of curvature and the Laplacian
have zero spatial derivative at the origin of a normal chart. -/
theorem variation (f : X → ℝ) (b c e : ℝ) (x : X) (u n : I → ℝ) (H : Matrix3) :
    deriv (density b c e (velocity f x) (V f x) u (-n) H) 0 =
      force f b c e x u n H := by
  let k := velocity f x
  let v := V f x
  have d := (((ricciD k (-n) H).const_mul (-b)).fun_sub
    ((lapD k v u (-n) H).const_mul e)).fun_sub ((squareD v u (-n)).const_mul c)
  change deriv (fun t => -b * ricci k (-n) H t - e * lap k v u (-n) H t -
    c * square v u (-n) t) 0 = _
  rw [d.deriv]
  norm_num [force,metricGrad,scalarGrad,trace,dot,k,v,conn,velocity,Fin.sum_univ_three,K,slot]
  ring

end Jet
end Gravity.ClockKinetic
