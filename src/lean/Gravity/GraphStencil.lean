module
public import Gravity.GraphPatches

/-! A common positive stencil on a neighbourhood of a compact
set. Subtract the contribution of a small positive floor before
normalizing the patch weights, then add the floor to each coefficient. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphStencil
open GraphDirections GraphPatches Set Filter
open scoped Matrix.Norms.Operator
open scoped ContDiff Topology

structure Stencil where
  D : Finset Z
  c : Z → Space → ℝ
  separate : ∀ {u v}, u ∈ D → v ∈ D → u ≠ 0 ∧ u ≠ -v

def Good (F : Stencil) (X : Space) : Prop :=
  (∀ v ∈ F.D, 0 < F.c v X ∧ ContDiffAt ℝ ∞ (F.c v) X) ∧
  (X.IsSymm → ∑ v ∈ F.D, F.c v X • outer v = X)

def background (P : Patch) := ∑ v ∈ dirs P, outer v
def residual (P : Patch) (t : ℝ) (M : Space) := M - t • background P

theorem symm (P : Patch) : (background P).IsSymm := by
  ext i j
  simp only [background,Matrix.transpose_apply,Matrix.sum_apply,outer,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intros
  exact mul_comm _ _

theorem threshold (P : Patch) {K : Set Space} (h : IsCompact K) (p : ∀ M ∈ K, 0 < P.a M) :
    ∃ t : ℝ, 0 < t ∧ ∀ M ∈ K, 0 < P.a (residual P t M) := by
  let f : ℝ × Space → ℝ := fun x => P.a (residual P x.1 x.2)
  have c : Continuous f := P.ca.continuous.comp (continuous_snd.sub
    (continuous_fst.smul continuous_const))
  have d : ({0} : Set ℝ) ×ˢ K ⊆ {x | 0 < f x} := by
    rintro ⟨t,M⟩ ⟨rfl : t = 0,hM⟩
    simpa [f,residual] using p M hM
  obtain ⟨u,v,o,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton h
    (isOpen_lt continuous_const c) d
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ u := mem_nhdsWithin_of_mem_nhds (o.mem_nhds (i rfl))
  obtain ⟨t,q,y⟩ := (eventually_mem_nhdsWithin.and e).exists
  exact ⟨t,q,fun M hm => k (a := (t,M)) ⟨y,j hm⟩⟩

def build (P : Patch) (t : ℝ) : Stencil where
  D := dirs P
  c v M := t + (P.a (residual P t M))⁻¹ * collect P v (residual P t M)
  separate := separated P

theorem regular (P : Patch) {t : ℝ} (pt : 0 < t) {M : Space}
    (p : 0 < P.a (residual P t M)) : Good (build P t) M := by
  constructor
  · intro v _
    have c : ContDiff ℝ ∞ (residual P t) := contDiff_id.sub contDiff_const
    have d : ContDiff ℝ ∞ (collect P v) := ContDiff.sum fun i _ => P.cw i
    exact ⟨add_pos_of_pos_of_nonneg pt (mul_nonneg (inv_pos.mpr p).le
      (Finset.sum_nonneg fun i _ => P.pw _ _)),
      contDiffAt_const.add ((((P.ca.comp c).contDiffAt.inv p.ne').mul (d.comp c).contDiffAt))⟩
  intro h
  have a := merge P (h.sub ((symm P).smul t))
  change (∑ v ∈ dirs P, (t + (P.a (residual P t M))⁻¹ * collect P v (residual P t M)) •
    outer v) = M
  simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  change (∑ v ∈ dirs P, collect P v (residual P t M) • outer v) =
    P.a (residual P t M) • residual P t M at a
  rw [a,inv_smul_smul₀ p.ne']
  exact add_sub_cancel _ _

theorem make {K : Set Space} (h : IsCompact K) (p : ∀ M ∈ K, M.PosDef) :
    ∃ F : Stencil, ∀ M ∈ K, ∀ᶠ X in 𝓝 M, Good F X := by
  obtain ⟨P,u⟩ := cover h p
  obtain ⟨t,pt,d⟩ := threshold P h u
  refine ⟨build P t,fun M hm => ?_⟩
  have c : Continuous (fun X => P.a (residual P t X)) :=
    P.ca.continuous.comp (continuous_id.sub continuous_const)
  filter_upwards [c.continuousAt (lt_mem_nhds (d M hm))] with X hx using regular P pt hx

end Gravity.GraphStencil
