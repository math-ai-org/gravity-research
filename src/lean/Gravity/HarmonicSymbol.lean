module
public import Gravity.HarmonicJets
public import Gravity.ScalarVariation

/-! The derivative quadratic form of §2.4 in a Lorentz orthonormal
frame. No field equations or gauge constraints are used. -/
noncomputable section
@[expose] public section
namespace Gravity.HarmonicSymbol
open HarmonicJets

def squared (x : Vec) := ∑ a, sign a * (x a)^2
def contraction (h k : Two) := ∑ a, ∑ b, sign a * sign b * h a b * k a b
def product (h : Two) (x : Vec) (a : Index) := ∑ b, sign b * h a b * x b

/-- All three connection indices are lowered. -/
def gamma (x : Vec) (h : Two) (a b c : Index) :=
  (x b*h a c + x c*h a b - x a*h b c)/2
def clock (x : Vec) (h : Two) (a : Index) := ∑ b, sign b * gamma x h a b b
def contracted (x : Vec) (h : Two) (a : Index) := ∑ b, sign b * gamma x h b a b

def total (F : Three) := ∑ a, ∑ c, ∑ d, F a c d

def connection (x : Vec) (h : Two) := total fun a c d =>
  sign a * sign c * sign d * gamma x h c a d * gamma x h d a c

def gauge (x : Vec) (h : Two) := ∑ a, sign a *
  (clock x h a * contracted x h a + (clock x h a)^2/2)

def density (B v : ℝ) (x : Vec) (h : Two) (u : ℝ) :=
  v * (B * (connection x h - gauge x h) - squared (fun i => x i * u)/2)

theorem rotate (F : Three) : total (fun a b c => F b c a) = total F := by
  unfold total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem clockLaw (x : Vec) (h : Two) (a : Index) :
    clock x h a = product h x a - x a * tr h / 2 := by
  simp only [clock,product,tr,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold gamma
  ring

theorem contractedLaw (x : Vec) (h : Two) (sym : ∀ a b, h a b = h b a) (a : Index) :
    contracted x h a = x a * tr h / 2 := by
  simp only [contracted,tr,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold gamma
  rw [sym b a]
  ring

theorem gaugeLaw (x : Vec) (h : Two) (sym : ∀ a b, h a b = h b a) :
    gauge x h = squared (product h x) / 2 - squared x * (tr h)^2 / 8 := by
  simp only [gauge,squared,clockLaw,contractedLaw x h sym,Finset.sum_mul,Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem connectionLaw (x : Vec) (h : Two) (sym : ∀ a b, h a b = h b a) :
    connection x h = squared (product h x) / 2 - squared x * contraction h h / 4 := by
  let F : Three := fun a b c => sign a*sign b*sign c*(x a)^2*(h b c)^2
  let P : Three := fun a b c => sign a*sign b*sign c*x b*h a b*x c*h a c
  have f : total F = squared x * contraction h h := by
    unfold total squared contraction
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold F
    ring
  have p : total P = squared (product h x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold product
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold P
    ring
  have eq : 4 * connection x h =
      total F - total (fun a b c => F b c a) - total (fun a b c => F c a b) + 2 * total P := by
    unfold connection total
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    unfold F P gamma
    rw [sym b a, sym c a, sym c b]
    ring
  have r := rotate (fun a b c => F b c a)
  rw [r, rotate F, f,p] at eq
  linarith

theorem principal (B v : ℝ) (x : Vec) (h : Two) (u : ℝ) (sym : ∀ a b, h a b = h b a) :
    density B v x h u =
      -v * squared x * (B/4 * (contraction h h - (tr h)^2/2) + u^2/2) := by
  have eq : squared (fun i => x i * u) = squared x * u^2 := by
    simp only [squared,Finset.sum_mul,mul_pow,mul_assoc]
  rw [density,connectionLaw _ _ sym,gaugeLaw _ _ sym,eq]
  ring


theorem traceReverse (h : Two) : tr (HarmonicJets.reverse h) = -tr h := by
  unfold tr
  simp only [HarmonicJets.reverse,η,ite_true, mul_sub,← mul_div_assoc,← mul_assoc,
    signature,one_mul,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold tr
  ring

theorem involution (h : Two) : HarmonicJets.reverse (HarmonicJets.reverse h) = h := by
  funext i j
  rw [HarmonicJets.reverse,traceReverse,HarmonicJets.reverse]
  ring

theorem raise (h k : Two) :
    contraction (HarmonicJets.reverse h) k = contraction h k - tr h * tr k / 2 := by
  have eq : contraction η k = tr k := by
    unfold contraction tr
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [η,signature]
    · intro j _ ne; simp [η,Ne.symm ne]
    · simp
  rw [← eq]
  unfold contraction
  simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold HarmonicJets.reverse
  ring

theorem expand (h k : Two) (s : ℝ) :
    contraction (h + s • k) (h + s • k) =
      contraction h h + 2*s*contraction h k + s^2 * contraction k k := by
  simp only [contraction,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem traceLine (h k : Two) (s : ℝ) : tr (h + s • k) = tr h + s * tr k := by
  simp only [tr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def momentum (B v : ℝ) (x : Vec) (h : Two) (u : ℝ) : Two × ℝ :=
  ((-v * squared x * B / 2) • HarmonicJets.reverse h, -v * squared x * u)

def dual (p : Two × ℝ) (k : Two) (w : ℝ) := contraction p.1 k + p.2 * w

theorem pairing (B v : ℝ) (x : Vec) (h k : Two) (u w : ℝ) :
    dual (momentum B v x h u) k w =
      -v * squared x * (B / 2 * (contraction h k - tr h * tr k / 2) + u*w) := by
  have mul (a : ℝ) (H : Two) : contraction (a • H) k = a * contraction H k := by
    simp only [contraction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [dual,momentum,mul,raise]
  ring

theorem derivative (B v : ℝ) (x : Vec) (h k : Two) (u w : ℝ)
    (sym : ∀ i j, h i j = h j i) (test : ∀ i j, k i j = k j i) :
    HasDerivAt (fun s : ℝ => density B v x (h + s • k) (u + s*w))
      (dual (momentum B v x h u) k w) 0 := by
  have eq : (fun s : ℝ => density B v x (h + s • k) (u+s*w)) =
      fun s => density B v x h u + s * dual (momentum B v x h u) k w + s^2 * density B v x k w := by
    funext s
    have both (i j : Index) : (h + s • k) i j = (h + s • k) j i := by
      simp only [Pi.add_apply,Pi.smul_apply,sym i j,test i j]
    rw [principal _ _ _ _ _ both,principal _ _ _ _ _ sym,principal _ _ _ _ _ test,
      pairing,expand,traceLine]
    ring
  rw [eq]
  have l := ((hasDerivAt_id' (0:ℝ)).mul_const (dual (momentum B v x h u) k w)).const_add
    (density B v x h u)
  simpa using! l.fun_add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (density B v x k w))

/-- The offset is the velocity derivative at zero. No sign condition
on the full Hamiltonian is needed. -/
def velocity (B v : ℝ) (x : Vec) (offset p : Two × ℝ) : Two × ℝ :=
  (HarmonicJets.reverse ((-v * squared x * B / 2)⁻¹ • (p.1 - offset.1)),
    (-v * squared x)⁻¹ * (p.2 - offset.2))

theorem inverse {B v : ℝ} {x : Vec} (coupling : B ≠ 0) (vol : 0 < v) (time : squared x < 0)
    (offset : Two × ℝ) :
    (∀ h u, velocity B v x offset (offset + momentum B v x h u) = (h,u)) ∧
    (∀ p, offset + momentum B v x (velocity B v x offset p).1 (velocity B v x offset p).2 = p) := by
  have nonzero : -v * squared x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr vol.ne') time.ne
  have m : -v * squared x * B / 2 ≠ 0 := by positivity
  constructor
  · intro h u
    simp only [velocity, momentum, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ m, one_smul, involution,← mul_assoc, inv_mul_cancel₀ nonzero,one_mul]
  · intro p
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,velocity,momentum,involution,
      smul_smul,mul_inv_cancel₀ m,one_smul,← mul_assoc,mul_inv_cancel₀ nonzero,
      one_mul,add_sub_cancel]


theorem inverseSymmetric (B v : ℝ) (x : Vec) (offset p : Two × ℝ)
    (a : ∀ i j, offset.1 i j = offset.1 j i) (b : ∀ i j, p.1 i j = p.1 j i) (i j : Index) :
    (velocity B v x offset p).1 i j = (velocity B v x offset p).1 j i := by
  have e : η i j = η j i := by
    by_cases h : i = j
    · rw [h]
    · simp [η,h,Ne.symm h]
  simp only [velocity,HarmonicJets.reverse,Pi.smul_apply,Pi.sub_apply,a i j,b i j,e]

end Gravity.HarmonicSymbol
