module
public import Gravity.TorusLegendre

/-! Equations for the unfiltered coefficients. Both filters come from the
finite Hamiltonian by the chain rule. The reference curve is absent. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEquation
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusScheme SpinRealization LegendreFlow Realization
open scoped Topology ContDiff RealInnerProductSpace

def basis (j : Label) : H := lp.single 2 j 1

def δq (j : Label) : Phase := WithLp.toLp 2 (basis j,0)
def δp (j : Label) : Phase := WithLp.toLp 2 (0,basis j)

theorem mulBasis (c : Label → ℝ) (b : ∀ j, |c j| ≤ 1) (i : Label) :
    multiplier c b (basis i) = c i • basis i := by
  refine lp.ext (funext fun j => ?_)
  by_cases e : j = i
  · subst j; rfl
  · simp [basis,applyMul,lp.single_apply_ne _ _ _ e]

theorem commute (c : Label → ℝ) (b : ∀ j, |c j| ≤ 1) (s : ℕ) (x : H) :
    lower s (multiplier c b x) = multiplier c b (lower s x) := by
  refine lp.ext (funext fun j => ?_)
  simp only [lower,applyMul,mul_left_comm]

theorem adjoint (s m : ℕ) (x y : Phase) :
    symplectic s (TorusModes.filter m x) y = symplectic s x (TorusModes.filter m y) := by
  have e (a b : H) : pair s (cut m a) (lower 1 b) = pair s a (lower 1 (cut m b)) := by
    change ⟪lower (2*s) (cut m a),lower 1 b⟫ = ⟪lower (2*s) a,lower 1 (cut m b)⟫
    rw [cut,commute,commute]
    exact symmetric _ _ _
  exact congrArg₂ (· - ·) (e y.snd x.fst).symm (e x.snd y.fst)

theorem onLow (m : ℕ) (j : low m) :
    hard m (δq j) = δq j ∧ hard m (δp j) = δp j := by
  let P := multiplier (mask m) (maskBound m)
  have e : P (basis j) = basis j := by simp [P,mulBasis,mask,j.prop]
  constructor
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext e (map_zero P))
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext (map_zero P) e)

theorem one (s : ℕ) (j : Label) (x : H) :
    pair s (basis j) x = (factor (2*s) j)⁻¹ * x j := by
  change ⟪lower (2*s) (basis j),x⟫ = _
  rw [lower,mulBasis,real_inner_smul_left,basis,lp.inner_single_left,Real.inner_apply,one_mul]

theorem two (s : ℕ) (j : Label) (x : H) :
    pair s x (lower 1 (basis j)) =
      (factor 1 j)⁻¹ * ((factor (2*s) j)⁻¹ * x j) := by
  change ⟪lower (2*s) x,lower 1 (basis j)⟫ = _
  unfold lower
  rw [mulBasis,real_inner_smul_right,basis,lp.inner_single_right,Real.inner_apply,
    mul_one,applyMul]

variable (s : ℕ) (v : Phase → H) (l : H × H → ℝ)

def force (x : Phase) (j : Label) := variation (model s v l) x (basis j,0)

def drift (m : ℕ) (y : Phase) : Phase :=
  let x := TorusModes.filter m y
  WithLp.toLp 2
    (extend m (fun i => symbol m i.val * factor 1 i.val * v x i.val),
     extend m (fun i => symbol m i.val * factor 1 i.val * factor (2*s) i.val * force s v l x i.val))

theorem weak {m : ℕ} {z u : Modes m} (hz : z ∈ domain (model s v l) s m)
    (ham : ∀ w, (inner ℂ u w).im =
      fderiv ℝ (energy (model s v l) ∘ filtered s m) z w) (y : Phase) (hy : hard m y = y) :
    symplectic s (embed s m u) y =
      pair s (cut m y.snd) (v (filtered s m z)) -
      variation (model s v l) (filtered s m z) (cut m y.fst,0) := by
  let L := model s v l
  have good : ContDiffAt ℝ ∞ (energy L) (filtered s m z) ∧ Regular L (filtered s m z) :=
    interior_subset (inside L m hz.2)
  have dH := (good.1.differentiableAt (by simp)).hasFDerivAt.comp z (filtered s m).hasFDerivAt
  have e := ham (project s m y)
  change (inner ℂ u (project s m y)).im = fderiv ℝ (energy L ∘ filtered s m) z _ at e
  rw [← form,partialSum,hy,dH.fderiv,ContinuousLinearMap.comp_apply,
    filtered,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,partialSum,hy] at e
  exact e.trans (LegendreFlow.derivative L good.2 (TorusModes.filter m y))


theorem coefficients {m : ℕ} {z u : Modes m} (hz : z ∈ domain (model s v l) s m)
    (ham : ∀ w, (inner ℂ u w).im =
      fderiv ℝ (energy (model s v l) ∘ filtered s m) z w) (i : low m) :
    (embed s m u).fst i.val = symbol m i.val * factor 1 i.val * v (filtered s m z) i.val ∧
    (embed s m u).snd i.val = symbol m i.val * factor 1 i.val * factor (2*s) i.val *
      force s v l (filtered s m z) i.val := by
  let x := filtered s m z
  let b := basis i
  let p := embed s m u
  have h₁ := pos 1 i.val
  have h₂ := pos (2*s) i.val
  constructor
  · have e := weak s v l hz ham (δp i) (onLow m i).2
    change pair s b (lower 1 p.fst) - pair s p.snd (lower 1 0) =
      pair s (cut m b) (v x) - variation (model s v l) x (cut m 0,0) at e
    unfold b at e
    rw [map_zero,map_zero,sub_zero,map_zero,show ((0:H),(0:H)) = (0:H × H) from rfl,
      map_zero,sub_zero,cut,mulBasis,map_smul,show ∀ r : ℝ, ∀ f : H →L[ℝ] ℝ, (r • f) (v x) = r * f (v x) from fun _ _ => rfl,
      one,one,lower,applyMul] at e
    field_simp at e
    change p.fst _ = _ * _ * v x _
    rw [e]
    ring
  · have e := weak s v l hz ham (δq i) (onLow m i).1
    change pair s 0 (lower 1 p.fst) - pair s p.snd (lower 1 b) =
      pair s (cut m 0) (v x) - variation (model s v l) x (cut m b,0) at e
    unfold b at e
    rw [map_zero,map_zero,map_zero,cut,mulBasis,show (symbol m i.val • basis i.val, (0:H)) =
      symbol m i.val • (basis i.val,(0:H)) by simp,
      map_smul,smul_eq_mul,two] at e
    change 0 - _ = 0 - _ at e
    replace e := sub_right_injective e
    field_simp at e
    unfold force
    rw [show (embed s m u).snd i.val = p.snd i.val from rfl,e]
    ring

theorem equation {m : ℕ} {z u : Modes m} (hz : z ∈ domain (model s v l) s m)
    (ham : ∀ w, (inner ℂ u w).im =
      fderiv ℝ (energy (model s v l) ∘ filtered s m) z w) :
    embed s m u = drift s v l m (embed s m z) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  apply Prod.ext
  · apply extH m
    · intro i
      exact (coefficients s v l hz ham i).1.trans
        (get m (fun k => symbol m k.val * factor 1 k.val * v (filtered s m z) k.val) i).symm
    · intro j hj
      exact (outside _ _ _ hj).trans (outside _ _ _ hj).symm
  · apply extH m
    · intro i
      exact (coefficients s v l hz ham i).2.trans
        (get m (fun k => symbol m k.val * factor 1 k.val * factor (2*s) k.val *
          force s v l (filtered s m z) k.val) i).symm
    · intro j hj
      exact (outside _ _ _ hj).trans (outside _ _ _ hj).symm

theorem evolution {m : ℕ} {Z : ℝ → Modes m} {T : Slab} {t : ℝ}
    (path : Trajectory (chart m) (domain (model s v l) s m)
      (restricted (scheme s v l) m) Z T) (ht : t ∈ T.closed) :
    HasDerivAt (fun a => embed s m (Z a)) (drift s v l m (embed s m (Z t))) t := by
  obtain ⟨inside,u,dev,ham⟩ := path t ht
  exact ((embed s m).hasFDerivAt.comp_hasDerivAt t dev).congr_deriv (equation s v l inside ham)
end Gravity.TorusEquation
