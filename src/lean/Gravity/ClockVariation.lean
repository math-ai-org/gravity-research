module
public import Gravity.NormalVariation
public import Gravity.HarmonicFlow

/-! First-order variation of the harmonic gauge density. The background
connection is fixed. Its difference from the metric connection is a
tensor even in a normal frame for the latter. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockVariation
open HarmonicJets HarmonicFlow NormalVariation

def normSq (c : Vec) := ∑ k, sign k * (c k)^2

/-- δΓ enters independently of the contraction against δg. -/
def traceChange (A : Three) (k : Index) := ∑ a, sign a * A k a a

def lower (c : Vec) (G : Three) (i j k : Index) :=
  G k i j - η i j * sign k * c k / 4 - (if k = i then c j / 2 else 0)

structure Background (z : Jet) where
  diff : Three
  symmetric : ∀ k a b, diff k a b = diff k b a
  trace : ∀ k, traceChange diff k = sign k * z.C k
  coefficients : ∀ i j k, z.lower i j k = lower z.C diff i j k

variable {z : Jet} (G : Background z)

theorem lowerSum (i j : Index) :
    ∑ k, z.lower i j k * z.C k =
      (∑ k, G.diff k i j * z.C k) - η i j * normSq z.C / 4 - z.C i * z.C j / 2 := by
  simp only [G.coefficients,lower,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have e : (∑ k, η i j * sign k * z.C k / 4 * z.C k) = η i j * normSq z.C / 4 := by
    simp only [normSq, Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  ring

/-- With δg^{ij} a symmetric dyad, δg_{ab} C^a C^b is -φ C_i C_j.
Only the first jet in the variation parameter is used. -/
def changeNorm (A : Three) (i j : Index) (φ s : ℝ) :=
  (∑ k, sign k * (sign k * z.C k + s * (φ * G.diff k i j + traceChange A k))^2) -
    s * (φ * (z.C i * z.C j))

theorem base (A : Three) (i j : Index) (φ : ℝ) : changeNorm G A i j φ 0 = normSq z.C := by
  simp only [changeNorm,zero_mul,add_zero,sub_zero,mul_pow,show ∀ k, sign k ^ 2 = 1 from
    fun k => by rw [sq,signature],one_mul,normSq]

theorem normDerivative (A : Three) (i j : Index) (φ : ℝ) :
    HasDerivAt (changeNorm G A i j φ)
      (2 * (φ * ∑ k, G.diff k i j * z.C k) + 2 * (∑ k, traceChange A k * z.C k) -
        φ * (z.C i * z.C j)) 0 := by
  have h (k : Index) :
      HasDerivAt (fun s => sign k * (sign k * z.C k + s * (φ * G.diff k i j + traceChange A k))^2)
        (2 * (φ * (G.diff k i j * z.C k)) + 2 * (traceChange A k * z.C k)) 0 := by
    have v := (((((hasDerivAt_id' (0:ℝ)).mul_const (φ * G.diff k i j + traceChange A k)).const_add
      (sign k * z.C k)).pow 2).const_mul (sign k))
    simp only [zero_mul,add_zero,Nat.cast_ofNat,one_mul, Nat.reduceSub,pow_one] at v
    convert v using 1
    linear_combination -2 * z.C k * (φ * G.diff k i j + traceChange A k) * signature k
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have m := (hasDerivAt_id' (0:ℝ)).mul_const (φ * (z.C i * z.C j))
  rw [one_mul] at m
  exact (HasDerivAt.fun_sum fun i _ => h i).fun_sub m

def term (B d : ℝ) (A : Three) (i j : Index) (φ : ℝ) :=
  deriv (fun s => -B/2 * (Real.sqrt (determinant d i j φ s))⁻¹ * changeNorm G A i j φ s) 0

/-- Product rule for the divergence of the contraction of C with
the trace-reversed metric test. -/
def flux (z : Jet) (A : Three) (i j : Index) (φ : ℝ) :=
  φ * (HarmonicJets.gauge z.D i j) - ∑ k, traceChange A k * z.C k

theorem parts (B d : ℝ) (A : Three) (i j : Index) (φ : ℝ) (pos : 0 < d) :
    term G B d A i j φ =
      B * (Real.sqrt d)⁻¹ * (flux z A i j φ - φ * correction z i j) := by
  have h₀ : 0 < determinant d i j φ 0 := by rw [detBase]; exact pos
  have h := ((detDerivative d i j φ).sqrt h₀.ne').inv (Real.sqrt_pos.mpr h₀).ne'
  have r := (h.const_mul (-B/2)).fun_mul (normDerivative G A i j φ)
  refine r.deriv.trans ?_
  rw [base,correction,lowerSum G]
  simp only [Pi.inv_apply,detBase,flux]
  have n := Real.sqrt_pos.mpr pos
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

end Gravity.ClockVariation
