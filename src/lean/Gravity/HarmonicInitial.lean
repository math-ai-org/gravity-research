module
public import Gravity.GaugeVariation

/-! Initial harmonic coordinates from the densitized inverse metric.
The spatial divergence and the time derivative of the volume density
are fixed before solving for the lapse and shift velocities. -/
noncomputable section
@[expose] public section
namespace Gravity.HarmonicInitial
open HarmonicJets HarmonicFlow GaugeVariation

structure Slice where
  r : ℝ
  N : ℝ
  β : Fin 3 → ℝ
  dr : ℝ
  spatial : Vec
  volume : 0 < r
  lapse : 0 < N

abbrev Speed := ℝ × (Fin 3 → ℝ)

def timeRow (r N : ℝ) (β : Fin 3 → ℝ) : Vec :=
  Fin.cons (-(r / N)) (fun i => r / N * β i)

def slope (a : Slice) (u : Speed) : ℝ :=
  (a.dr * a.N - a.r * u.1) / a.N^2

def change (a : Slice) (u : Speed) : Vec :=
  Fin.cons (-(slope a u)) (fun i => slope a u * a.β i + a.r / a.N * u.2 i)

theorem derivative (a : Slice) (u : Speed) {r N : ℝ → ℝ} {β : ℝ → Fin 3 → ℝ}
    (hr : r 0 = a.r) (hn : N 0 = a.N) (hb : β 0 = a.β)
    (dr : HasDerivAt r a.dr 0) (dn : HasDerivAt N u.1 0)
    (db : ∀ i, HasDerivAt (fun t => β t i) (u.2 i) 0) (j : Index) :
    HasDerivAt (fun t => timeRow (r t) (N t) (β t) j) (change a u j) 0 := by
  have d := dr.div dn (hn.symm ▸ a.lapse.ne')
  rw [hr,hn] at d
  cases j using Fin.cases with
  | zero => exact d.neg
  | succ i =>
    have e := d.fun_mul (db i)
    simp only [hr,hn,hb,Pi.div_apply] at e
    exact e

def solve (a : Slice) : Speed :=
  ((a.dr*a.N - a.spatial 0*a.N^2) / a.r,
    fun i => -(a.spatial i.succ + a.spatial 0*a.β i) * a.N / a.r)

def coordinate (a : Slice) (u : Speed) : Vec :=
  fun j => -(change a u j + a.spatial j) / (a.N*a.r)

theorem unique (a : Slice) (u : Speed) : coordinate a u = 0 ↔ u = solve a := by
  have hr := a.volume.ne'
  have hn := a.lapse.ne'
  have nz := mul_ne_zero hn hr
  have zero : coordinate a u = 0 ↔ ∀ j, change a u j + a.spatial j = 0 := by
    simp only [funext_iff,coordinate,Pi.zero_apply,div_eq_zero_iff,nz,or_false,neg_eq_zero]
  rw [zero]
  constructor
  · intro eq
    have e : -(slope a u) + a.spatial 0 = 0 := eq 0
    have d : slope a u = a.spatial 0 := by linarith
    apply Prod.ext
    · change u.1 = (a.dr*a.N - a.spatial 0*a.N^2) / a.r
      rw [slope,div_eq_iff (pow_ne_zero 2 hn)] at d
      rw [eq_div_iff hr]
      linarith
    · funext i
      have s : slope a u * a.β i + a.r / a.N * u.2 i + a.spatial i.succ = 0 := eq i.succ
      rw [d] at s
      change u.2 i = -(a.spatial i.succ + a.spatial 0*a.β i) * a.N / a.r
      rw [eq_div_iff hr]
      field_simp at s
      linarith
  · rintro rfl j
    have d : slope a (solve a) = a.spatial 0 := by
      simp only [slope,solve]
      field_simp
      ring
    cases j using Fin.cases with
    | zero => simp [change,d]
    | succ i =>
      simp only [change,Fin.cons_succ,d]
      simp only [solve]
      field_simp
      ring

structure History (a : Slice) (u : Speed) where
  r : ℝ → ℝ
  N : ℝ → ℝ
  β : ℝ → Fin 3 → ℝ
  hr : r 0 = a.r
  hn : N 0 = a.N
  hb : β 0 = a.β
  dr : HasDerivAt r a.dr 0
  dn : HasDerivAt N u.1 0
  db : ∀ i, HasDerivAt (fun t => β t i) (u.2 i) 0

def affine (a : Slice) (u : Speed) : History a u where
  r t := a.r + t * a.dr
  N t := a.N + t * u.1
  β t i := a.β i + t * u.2 i
  hr := by simp
  hn := by simp
  hb := by funext i; simp
  dr := by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const a.dr).const_add a.r)
  dn := by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const u.1).const_add a.N)
  db i := by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (u.2 i)).const_add (a.β i))

def divergence (a : Slice) {u : Speed} (h : History a u) : Vec := fun j =>
  -(deriv (fun t => timeRow (h.r t) (h.N t) (h.β t) j) 0 + a.spatial j) / (a.N * a.r)

theorem harmonic (a : Slice) (u : Speed) (h : History a u) :
    divergence a h = 0 ↔ u = solve a := by
  have e : divergence a h = coordinate a u := by
    funext j
    rw [divergence,(derivative a u h.hr h.hn h.hb h.dr h.dn h.db j).deriv]
    rfl
  exact e ▸ unique a u

/-- The normal frame is related to the coordinate components by an
invertible linear map. The tangential derivatives are covariant
derivatives along curves in the initial slice. -/
structure Data (z : ℝ → Patch → Jet) (g : ℝ) where
  slice : Patch → Slice
  frame : Patch → Vec ≃ₗ[ℝ] Vec
  trial : Patch → Speed → Vec
  identify : ∀ x u, trial x u = frame x (divergence (slice x) (affine (slice x) u))
  prepared : ∀ x, (z 0 x).C = trial x (solve (slice x))
  tangent : ∀ x i, i ≠ 0 → ∃ γ : ℝ → Patch, ∃ Γ : Two, γ 0 = x ∧
    ∀ j, HasDerivAt (fun s => (z 0 (γ s)).C j)
      ((z 0 x).D i j + ∑ k, Γ j k * (z 0 x).C k) 0
  constraints : ∀ x b, reverse (ricci (z 0 x).metric₂) 0 b = g^2 * stress (z 0 x).p 0 b

theorem trialZero {z : ℝ → Patch → Jet} {g : ℝ} (d : Data z g) (x : Patch) (u : Speed) :
    d.trial x u = 0 ↔ u = solve (d.slice x) := by
  rw [d.identify,map_eq_zero_iff _ (d.frame x).injective]
  exact harmonic _ _ _

theorem initial {z : ℝ → Patch → Jet} {g : ℝ} (d : Data z g) : Initial z g := by
  have h (x : Patch) : (z 0 x).C = 0 := by
    rw [d.prepared,(trialZero d x _).mpr rfl]
  refine ⟨h,fun x i hi j => ?_,d.constraints⟩
  obtain ⟨γ,Γ,_,e⟩ := d.tangent x i hi
  have a := e j
  simp only [h,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at a
  exact a.unique (hasDerivAt_const _ _)

end Gravity.HarmonicInitial
