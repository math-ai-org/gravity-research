module
public import Gravity.TorusLocal

/-! Pointwise products with different Sobolev orders. Start with
a continuous factor multiplying a square-integrable factor. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusProduct
open TorusModes TorusGradient TorusFrame TorusContinuous TorusParseval
open TorusTranslation TorusWave TorusFlux TorusGenerator TorusMultiplication MeasureTheory
open ScalarLocalization (Patch)

abbrev Bilinear := Components →L[ℝ] Components →L[ℝ] Components
abbrev Product := H →L[ℝ] H →L[ℝ] H

theorem rotateLower (w : Patch) (s : ℕ) (x : H) : rotate w (lower s x) = lower s (rotate w x) := by
  refine lp.ext (funext fun j => ?_)
  simp only [TorusTranslation.value,lower,applyMul,TorusBessel.reflectFactor]
  ring

theorem shiftRead (w : Patch) (s : ℕ) (x : H) :
    ∀ᵐ z ∂volume48, read s (rotate w x) z = read s x (z + TorusShift.displacement w) := by
  rw [asZero s,asZero s,← rotateLower]
  exact TorusShift.shiftRead w _

theorem shiftRealize {s : ℕ} (hs : 3 ≤ s) (w : Patch) (x : H) (z : Torus) :
    realize hs (rotate w x) z = realize hs x (z + TorusShift.displacement w) := by
  let f : TorusContinuous.Fields := ⟨fun y => realize hs x (y + TorusShift.displacement w),by fun_prop⟩
  have a : Measure.IsAddRightInvariant volume48 := by
    let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let _ : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
    let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
    exact inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure Torus))
  have eq : realize hs (rotate w x) = f := by
    apply TorusContinuous.unique
    filter_upwards [represents hs (rotate w x),shiftRead w s x,
      (measurePreserving_add_right volume48 (TorusShift.displacement w)).quasiMeasurePreserving.ae
        (represents hs x)] with y e b c
    exact e.trans (b.trans c.symm)
  rw [eq]
  rfl

def Acts (m n k : ℕ) (B : Bilinear) (P : Product) :=
  ∀ u v, ∀ᵐ z ∂volume48, read k (P u v) z = B (read m u z) (read n v z)

theorem unique {k : ℕ} {u v : H} (h : read k u =ᵐ[volume48] read k v) : u = v := by
  rw [asZero k,asZero k] at h
  exact TorusBessel.injective k (TorusSynthesis.unique h)

def left {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (B : Bilinear) : Product :=
  ((ContinuousLinearMap.compL ℝ H H H).flip (lower n)).comp
    (operator.comp ((B.compLeftContinuous ℝ Torus).comp (realize hm)))

theorem leftActs {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (B : Bilinear) :
    Acts m n 0 B (left hm n B) := by
  intro u v
  filter_upwards [action (B.compLeftContinuous ℝ Torus (realize hm u)) (lower n v),
    represents hm u] with z e a
  rw [asZero n v]
  exact e.trans (congrArg (fun x => B x (read 0 (lower n v) z)) a)

theorem flip {m n k : ℕ} {B : Bilinear} {P : Product} (h : Acts m n k B P) :
    Acts n m k B.flip P.flip := fun u v => h v u

theorem rotateLeft {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (B : Bilinear) (u v : H) (w : Patch) :
    rotate w (left hm n B u v) = left hm n B (rotate w u) (rotate w v) := by
  let A := fun u => (B.compLeftContinuous ℝ Torus) (realize hm u)
  have e : TorusShift.move w (A u) = A (rotate w u) := by
    apply ContinuousMap.ext
    intro z
    exact congrArg B (shiftRealize hm w u z).symm
  change rotate w (operator (A u) (lower n v)) = operator (A (rotate w u)) (lower n (rotate w v))
  rw [TorusShift.transport,e,rotateLower]

theorem leibniz {m n : ℕ} (hm : 3 ≤ m) (B : Bilinear) (u v : H) (i : Axis) :
    Derivative i (left hm (n+1) B (lower 1 u) v)
      (left hm (n+1) B (gradient i u) v + left hm n B (lower 1 u) (gradient i v)) := by
  have du := TorusGenerator.derivative.mp (TorusBessel.derive i u)
  have dv := TorusGenerator.derivative.mp (TorusBessel.derive i v)
  have h := ((left hm n B).hasFDerivAt.comp_hasDerivAt 0 du).clm_apply dv
  have e (x y : H) : left hm n B x (lower 1 y) = left hm (n+1) B x y :=
    congrArg (operator ((B.compLeftContinuous ℝ Torus) (realize hm x))) (TorusBessel.add n 1 y)
  have p : (fun r => left hm n B (path i (lower 1 u) r) (path i (lower 1 v) r)) =
      path i (left hm (n+1) B (lower 1 u) v) := by
    funext r
    rw [path,path,path,← rotateLeft,e]
  change HasDerivAt (fun r => left hm n B (path i (lower 1 u) r) (path i (lower 1 v) r))
    (left hm n B (gradient i u) (path i (lower 1 v) 0) +
      left hm n B (path i (lower 1 u) 0) (gradient i v)) 0 at h
  rw [p,show ∀ x, path i x 0 = x from fun x => by rw [path,zero_smul,TorusShift.rotateZero],
    show path i (lower 1 u) 0 = lower 1 u from by rw [path,zero_smul,TorusShift.rotateZero],e] at h
  exact TorusGenerator.derivative.mpr h


theorem readLower (s r : ℕ) (u : H) : read s (lower r u) = read (s+r) u := by
  rw [asZero s,asZero (s+r),TorusBessel.add]

theorem unweight (s : ℕ) (i : Axis) (x y : H)
    (h : Derivative i (lower s x) (lower s y)) : Derivative i x y := by
  intro j
  have e := h j
  rw [lower,applyMul,applyMul,TorusBessel.reflectFactor,mul_left_comm] at e
  exact mul_left_cancel₀ (inv_ne_zero (pos _ _).ne') e

def restore (x : H) (d : Axis → H) := lower 1 x - ∑ i, gradient i (d i)

theorem recover (x : H) (d : Axis → H) (h : ∀ i, Derivative i x (d i)) :
    lower 1 (restore x d) = x ∧ ∀ i, gradient i (restore x d) = d i := by
  obtain ⟨q,a,b⟩ := TorusSymbol.assemble x d h
  have e : restore x d = q := by
    unfold restore
    rw [← a,← funext b,TorusBessel.add]
    exact TorusBessel.laplacian q
  rw [e]
  exact ⟨a,b⟩

theorem lowEq {m n k : ℕ} {B : Bilinear} {P : Product} (h : Acts (m+1) n k B P)
    (hm : 3 ≤ m) (x y : H) :
    lower k (P x y) = left hm n B (lower 1 x) y := by
  apply unique (k := 0)
  rw [readLower,zero_add]
  have e := leftActs hm n B (lower 1 x) y
  rw [readLower] at e
  filter_upwards [h x y,e] with z a b
  exact a.trans b.symm

theorem zeroEq {m n k : ℕ} {B : Bilinear} {P : Product} (h : Acts m n k B P)
    (hm : 3 ≤ m) (x y : H) :
    lower k (P x y) = left hm n B x y := by
  apply unique (k := 0)
  rw [readLower,zero_add]
  filter_upwards [h x y,leftActs hm n B x y] with z a b
  exact a.trans b.symm


def post (D : H →L[ℝ] H) (P : Product) : Product := ((ContinuousLinearMap.compL ℝ H H H) D).comp P

def first (Q R : Product) (i : Axis) : Product :=
  Q.comp (gradient i) + ((ContinuousLinearMap.compL ℝ H H H).flip (gradient i)).comp R

def successor (P Q R : Product) : Product :=
  post (lower 1) P - ∑ i, post (gradient i) (first Q R i)

theorem successorValue (P Q R : Product) (x y : H) :
    successor P Q R x y = restore (P x y) (fun i => Q (gradient i x) y + R x (gradient i y)) := by
  change lower 1 (P x y) - (∑ i, post (gradient i) (first Q R i)) x y = _
  rw [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_sum,Finset.sum_apply]
  rfl

theorem step {m n k : ℕ} {B : Bilinear} {P Q R : Product} (hm : 3 ≤ m)
    (p : Acts (m+1) (n+1) k B P) (q : Acts m (n+1) k B Q) (r : Acts (m+1) n k B R) :
    Acts (m+1) (n+1) (k+1) B (successor P Q R) := by
  intro x y
  have e (i : Axis) : Derivative i (P x y) (Q (gradient i x) y + R x (gradient i y)) := by
    apply unweight k
    rw [map_add,lowEq p hm,zeroEq q hm,lowEq r hm]
    exact leibniz hm B x y i
  rw [successorValue,← readLower k 1,(recover _ _ e).1]
  exact p x y


theorem swapped {m n k : ℕ} {B : Bilinear} {P : Product} (h : Acts n m k B.flip P) :
    Acts m n k B P.flip := by
  have eq : B.flip.flip = B := by ext; rfl
  have e := flip h
  rwa [eq] at e

theorem existsProduct (B : Bilinear) (m n k : ℕ) (hm : k ≤ m) (hn : k ≤ n)
    (hs : k+6 ≤ m+n) : ∃ P, Acts m n k B P := by
  induction k generalizing m n B with
  | zero =>
    by_cases h : 3 ≤ m
    · exact ⟨_,leftActs h n B⟩
    · exact ⟨_,swapped (B := B) (leftActs (show 3 ≤ n by omega) m B.flip)⟩
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        have go (a b : ℕ) (D : Bilinear) (ha : k ≤ a) (hb : k ≤ b)
            (hab : k+5 ≤ a+b) (h : 3 ≤ a) : ∃ P, Acts (a+1) (b+1) (k+1) D P := by
          obtain ⟨P,p⟩ := ih D (a+1) (b+1) (by omega) (by omega) (by omega)
          obtain ⟨Q,q⟩ := ih D a (b+1) ha (by omega) (by omega)
          obtain ⟨R,r⟩ := ih D (a+1) b (by omega) hb (by omega)
          exact ⟨_,step h p q r⟩
        by_cases h : 3 ≤ m
        · exact go m n B (by omega) (by omega) (by omega) h
        · obtain ⟨P,p⟩ := go n m B.flip (by omega) (by omega) (by omega) (by omega)
          exact ⟨_,swapped (B := B) p⟩

def mul (B : Bilinear) {s k : ℕ} (hs : 6 ≤ s) (h : k ≤ s) : Product :=
  (existsProduct B k s k le_rfl h (Nat.add_le_add_left hs k)).choose

theorem mulActs (B : Bilinear) {s k : ℕ} (hs : 6 ≤ s) (h : k ≤ s) : Acts k s k B (mul B hs h) :=
  (existsProduct B k s k le_rfl h (Nat.add_le_add_left hs k)).choose_spec

end Gravity.TorusProduct
