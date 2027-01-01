module
public import Gravity.ClockCurvedTranspose
public import Gravity.ClockCurvedPath

/-! The smeared functional on a coordinate patch and its first variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Background
variable (p : Background)
variable (b c e : ℝ) (k : Matrix3) (v : ℝ)
variable {p} (a : Fiber p)

def variationJet (η : Patch → ℝ) (x : Patch) : ℝ × Spatial :=
  (η x, firstJet k v (partialGrad η x), secondJet k v (partialHess η x))

def along (η : Patch → ℝ) (z : ℝ × Patch) :=
  integrand b c e a z.2 (z.1 • variationJet k v η z.2)

def smeared (N η : Patch → ℝ) (t : ℝ) := ∫ x, N x * along b c e k v a η (t,x)

variable {η N : Patch → ℝ}

theorem smoothJet (d : smooth η) : ContDiff ℝ ∞ (variationJet k v η) := by
  have g : ContDiff ℝ ∞ (partialGrad η) := contDiff_pi.mpr fun i => pd d i
  have s : ContDiff ℝ ∞ (partialHess η) :=
    contDiff_pi.mpr fun j => contDiff_pi.mpr fun i => pd (pd d i) j
  unfold variationJet firstJet secondJet
  have h : ContDiff ℝ ∞ η := d
  fun_prop

theorem smoothAlong (d : smooth η) (x : Patch) :
    ContDiffAt ℝ 1 (along b c e k v a η) (0,x) := by
  let z := fun y : ℝ × Patch => y.1 • variationJet k v η y.2
  have l : ContDiff ℝ 1 z := contDiff_fst.smul (((smoothJet k v d).comp contDiff_snd).of_le (by simp))
  have u : ContDiffAt ℝ 1 (fun y : ℝ × Patch => a.atValue ((z y).1,y.2)) (0,x) := by
    have h : ContDiffAt ℝ 1 a.atValue ((z (0,x)).1,x) := by simpa [z] using a.regular x
    exact h.comp (f := fun y : ℝ × Patch => ((z y).1,y.2)) (0,x)
      (l.fst.prodMk contDiff_snd).contDiffAt
  have w := (((p.fields.comp (contDiff_snd (E := ℝ))).of_le (show 1 ≤ ∞ by simp)).add l.snd)
  exact u.fst.mul (u.snd.fst.add (((smoothPotential b c e).of_le (show 1 ≤ ∞ by simp)).contDiffAt.comp
    (0,x) (u.snd.snd.prodMk w.contDiffAt)))

def eulerDensity (N : Patch → ℝ) (x : Patch) :=
  N x * zeroth b c e a x + adjoint (p.L b c e k v) (p.Q b e k v) N x

theorem variation (n : smooth N) (nc : HasCompactSupport N) (d : smooth η) (h : HasCompactSupport η) :
    HasDerivAt (smeared b c e k v a N η)
      (∫ x, eulerDensity b c e k v a N x * η x) 0 := by
  let L := p.L b c e k v
  let Q := p.Q b e k v
  let T := fun x => evaluate L Q x (partialGrad η x) (partialHess η x)
  let D := fun x => zeroth b c e a x * η x + T x
  have der (x : Patch) : HasDerivAt (fun t => along b c e k v a η (t,x)) (D x) 0 := by
    dsimp only [D,T,L,Q]
    rw [p.differentialAt]
    exact derivative b c e a x (η x)
      (firstJet k v (partialGrad η x),secondJet k v (partialHess η x))
  obtain ⟨id,hs⟩ := smearDerivative (s := 0) n nc (along b c e k v a η) (fun x _ => smoothAlong b c e k v a d x) D (fun x _ => der x)
  obtain ⟨it,eq⟩ := integrateEvaluation (p.regularL b c e k v) (p.regularQ b e k v) n nc d h
  have iz : Integrable (fun x => N x * zeroth b c e a x * η x) := by
    convert id.sub it using 1
    funext x
    change _ = N x * (zeroth b c e a x * η x + T x) - N x * T x
    ring
  have ia : Integrable (fun x => adjoint L Q N x * η x) := by
    have r : Continuous (adjoint L Q N) := by
      have l (i : I) : smooth (L i * N) := (p.regularL b c e k v i).mul n
      have q (i j : I) : smooth (Q i j * N) := (p.regularQ b e k v i j).mul n
      exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
        (pd (pd (q i j) i) j).continuous).sub (pd (l i) i).continuous
    exact (r.mul d.continuous).integrable_of_hasCompactSupport h.mul_left
  have e1 : (∫ x, eulerDensity b c e k v a N x * η x) = ∫ x, N x * D x := by
    simp only [eulerDensity,add_mul]
    rw [integral_add iz ia,← eq,← integral_add iz it]
    apply integral_congr_ae
    filter_upwards with x
    change N x * zeroth b c e a x * η x + N x * T x = N x * (zeroth b c e a x * η x + T x)
    ring
  rw [e1]
  exact hs

end Background
end Gravity.ClockKinetic.Jet
