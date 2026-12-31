module
public import Gravity.TorusScheme

/-! Inversion of a velocity quadratic form with a possibly indefinite
kinetic operator. All three coefficients can depend nonlinearly and
nonlocally on the position. The pairing is the unweighted L² pairing. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusLegendre
open Filter Set TorusModes TorusScheme LegendreFlow
open scoped Topology ContDiff

structure Coefficients where
  kinetic : H → H →L[ℝ] H
  mixed : H → H
  static : H → ℝ

variable (s : ℕ) (C : Coefficients)

def action (y : H × H) : ℝ :=
  pair s (C.kinetic y.1 y.2) y.2 / 2 + pair s (C.mixed y.1) y.2 + C.static y.1

def velocity (x : Phase) := (C.kinetic x.fst).inverse (x.snd - C.mixed x.fst)

def system := model s (velocity C) (action s C)

def admissible (q : H) := ContDiffAt ℝ ∞ C.kinetic q ∧ ContDiffAt ℝ ∞ C.mixed q ∧
  ContDiffAt ℝ ∞ C.static q ∧ (C.kinetic q).IsInvertible ∧
    ∀ u w, pair s (C.kinetic q u) w = pair s (C.kinetic q w) u

def chartRegion := interior {q | admissible s C q}

theorem solve {x : Phase} (inv : (C.kinetic x.fst).IsInvertible) (u : H) :
    velocity C x = u ↔ x.snd = C.kinetic x.fst u + C.mixed x.fst := by
  rw [velocity,inv.inverse_apply_eq,sub_eq_iff_eq_add]

theorem smoothAction {q : H} (h : admissible s C q) (u : H) :
    ContDiffAt ℝ ∞ (action s C) (q,u) := by
  have a := h.1.comp (q,u) contDiffAt_fst
  have b := h.2.1.comp (q,u) contDiffAt_fst
  have c := h.2.2.1.comp (q,u) contDiffAt_fst
  have k := (pair s).contDiff.contDiffAt.comp (q,u) (a.clm_apply contDiffAt_snd)
  have m := (pair s).contDiff.contDiffAt.comp (q,u) b
  exact (((k.clm_apply contDiffAt_snd).div_const 2).add (m.clm_apply contDiffAt_snd)).add c

theorem smoothVelocity {x : Phase} (h : admissible s C x.fst) :
    ContDiffAt ℝ ∞ (velocity C) x := by
  have p := (WithLp.fstL 2 ℝ H H).contDiff.contDiffAt (x := x) (n := ∞)
  have m := (WithLp.sndL 2 ℝ H H).contDiff.contDiffAt (x := x) (n := ∞)
  have a := h.1.comp x p
  have b := h.2.1.comp x p
  exact (h.2.2.2.1.contDiffAt_map_inverse.comp x a).clm_apply (m.sub b)

theorem momentum {q : H} (h : admissible s C q) (u w : H) :
    fderiv ℝ (action s C) (q,u) (0,w) = pair s (C.kinetic q u + C.mixed q) w := by
  let z := fun t : ℝ => u + t • w
  have dz : HasDerivAt z w 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u
  have z0 : z 0 = u := by simp [z]
  have da : DifferentiableAt ℝ (action s C) (q,z 0) := by
    rw [z0]
    exact (smoothAction s C h u).differentiableAt (by simp)
  have first := da.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) q).prodMk dz)
  have dk := ((pair s).comp (C.kinetic q)).hasFDerivAt.comp_hasDerivAt 0 dz
  have dm := (pair s (C.mixed q)).hasFDerivAt.comp_hasDerivAt 0 dz
  have e := first.unique ((((dk.clm_apply dz).div_const 2).add dm).add_const (C.static q))
  change fderiv ℝ (action s C) (q,z 0) (0,w) =
    (pair s (C.kinetic q w) (z 0) + pair s (C.kinetic q (z 0)) w) / 2 +
      pair s (C.mixed q) w at e
  rw [z0,h.2.2.2.2 w u] at e
  rw [e,map_add,show ∀ f g : H →L[ℝ] ℝ, (f+g) w = f w + g w from fun _ _ => rfl]
  ring

theorem regular {x : Phase} (h : admissible s C x.fst) : Regular (system s C) x := by
  refine ⟨(smoothVelocity s C h).differentiableAt (by simp),
    (smoothAction s C h (velocity C x)).differentiableAt (by simp),fun w => ?_⟩
  change fderiv ℝ (action s C) (x.fst,velocity C x) (0,w) = pair s x.snd w
  rw [momentum s C h,← (solve C h.2.2.2.1 _).mp rfl]

theorem smoothEnergy {x : Phase} (h : admissible s C x.fst) :
    ContDiffAt ℝ ∞ (energy (system s C)) x := by
  have a := (WithLp.fstL 2 ℝ H H).contDiff.contDiffAt (x := x) (n := ∞)
  have b := (WithLp.sndL 2 ℝ H H).contDiff.contDiffAt (x := x) (n := ∞)
  have dv := smoothVelocity s C h
  exact (((pair s).contDiff.contDiffAt.comp x b).clm_apply dv).sub
    ((smoothAction s C h _).comp x (a.prodMk dv))

theorem inside {x : Phase} (h : x.fst ∈ chartRegion s C) :
    x ∈ region (system s C) := by
  apply mem_interior_iff_mem_nhds.mpr
  have near : ∀ᶠ y in 𝓝 x, y.fst ∈ chartRegion s C :=
    (WithLp.fstL 2 ℝ H H).continuous.continuousAt (isOpen_interior.mem_nhds h)
  filter_upwards [near] with y hy
  exact ⟨smoothEnergy s C (interior_subset hy),regular s C (interior_subset hy)⟩

theorem energyFormula {x : Phase} (inv : (C.kinetic x.fst).IsInvertible) :
    energy (system s C) x =
      pair s (x.snd - C.mixed x.fst) (velocity C x) / 2 - C.static x.fst := by
  have e := (solve C inv _).mp (rfl : velocity C x = _)
  change pair s x.snd (velocity C x) - (pair s (C.kinetic x.fst (velocity C x))
    (velocity C x) / 2 + pair s (C.mixed x.fst) (velocity C x) + C.static x.fst) = _
  rw [← sub_eq_iff_eq_add.mpr e,map_sub,show ∀ f g : H →L[ℝ] ℝ, (f-g) (velocity C x) = f (velocity C x) - g (velocity C x) from fun _ _ => rfl]
  ring

end Gravity.TorusLegendre
