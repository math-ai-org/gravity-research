module
public import Gravity.TorusPointHessian

/-! Represent the complete local Hessian by its five by five array
of eleven-component blocks. Both undifferentiated field slots are
included in this expansion. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusBlocks
open TorusFrame TorusLocal TorusGraph TorusWave TorusPointHessian TorusParseval
open TorusMultiplication (MatrixField operator)
open MeasureTheory
open scoped RealInnerProductSpace

abbrev Form := Point →L[ℝ] Point →L[ℝ] ℝ
abbrev Family := C(Torus,Form)

def put (a : Slot) : Components →L[ℝ] Point :=
  (LinearMap.single ℝ (fun _ : Slot => Components) a).toContinuousLinearMap

theorem expand (x : Point) : ∑ a, put a (x a) = x := by
  funext i
  change (∑ a, Pi.single a (x a) : Point) i = _
  simp [Finset.sum_apply,Pi.single_apply]

def element (f : Form) (i j : Slot) : Components →L[ℝ] Components :=
  let L : Components →ₗ[ℝ] Components := {
    toFun := fun u a => f (put j u) (put i (Pi.basisFun ℝ (Fin 11) a))
    map_add' := by
      intro u v
      funext a
      rw [map_add,map_add]
      rfl
    map_smul' := by
      intro r u
      funext a
      rw [map_smul,map_smul]
      rfl }
  L.toContinuousLinearMap

def extract (i j : Slot) : Form →L[ℝ] Components →L[ℝ] Components :=
  let L : Form →ₗ[ℝ] Components →L[ℝ] Components := {
    toFun := fun f => element f i j
    map_add' := by
      intro f g
      apply ContinuousLinearMap.ext
      intro u
      funext a
      rfl
    map_smul' := by
      intro r f
      apply ContinuousLinearMap.ext
      intro u
      funext a
      rfl }
  have h : Continuous L := by
      refine continuous_clm_apply.mpr fun u => continuous_pi fun a => ?_
      change Continuous (fun f : Form => f (put j u) (put i (Pi.basisFun ℝ (Fin 11) a)))
      fun_prop
  { L with cont := h }

theorem test (f : Form) (i j : Slot) (u v : Components) :
    ∑ a, extract i j f u a * v a = f (put j u) (put i v) := by
  have e := congrArg ((f (put j u)).comp (put i)) ((Pi.basisFun ℝ (Fin 11)).sum_repr v)
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at e
  refine Eq.trans ?_ e
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem full (f : Form) (x y : Point) :
    ∑ i, ∑ j, ∑ a, extract i j f (x j) a * y i a = f x y := by
  simp only [test]
  rw [Finset.sum_comm]
  have e := congrArg (fun u => f u y) (expand x)
  simp only [map_sum,FunLike.coe_sum,Finset.sum_apply] at e
  refine Eq.trans ?_ e
  exact Finset.sum_congr rfl fun j _ =>
    (map_sum (f (put j (x j))) (fun i => put i (y i)) _).symm.trans (congrArg _ (expand y))

def block (f : Family) (i j : Slot) : MatrixField :=
  ⟨fun z => extract i j (f z),by fun_prop⟩

def row (f : Family) (i : Slot) := TorusRows.join fun j => operator (block f i j)

def pairing (f : Family) (x y : G) := ∑ i, ⟪row f i x, y i⟫

theorem pairingSum (f : Family) (x y : G) :
    pairing f x y = ∑ i, ∑ j, ⟪operator (block f i j) (x j),y i⟫ := by
  simp only [pairing,row,TorusRows.value,sum_inner]

theorem integral (f : Family) (x y : G) {u v : Torus → Point}
    (hx : ∀ᵐ z ∂volume48, ∀ i, read 0 (x i) z = u z i)
    (hy : ∀ᵐ z ∂volume48, ∀ i, read 0 (y i) z = v z i) :
    pairing f x y = ∫ z, f z (u z) (v z) ∂volume48 := by
  let g := fun (i j : Slot) z => ∑ a,
    read 0 (operator (block f i j) (x j)) z a * read 0 (y i) z a
  have h (i j : Slot) : Integrable (g i j) volume48 ∧
      ⟪operator (block f i j) (x j),y i⟫ = ∫ z, g i j z ∂volume48 :=
    TorusSynthesis.inner _ _
  have eq : (fun z => f z (u z) (v z)) =ᵐ[volume48] fun z => ∑ i, ∑ j, g i j z := by
    filter_upwards [hx,hy,ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
      TorusMultiplication.action (block f i j) (x j))] with z e d hz
    rw [← full]
    simp only [g,hz,e,d]
    rfl
  rw [pairingSum,integral_congr_ae eq,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (h i j).1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (h i j).1)]
  exact Finset.sum_congr rfl fun j _ => (h i j).2


open TorusPrincipal TorusLagrangian TorusModes SpatialEnergy

def potential (f : Family) : Potential where
  time := operator (block f none (some none))
  space i := operator (block f (d i) (some none))
  source := row f (some none)

def principal (B : Blocks) : Column → Column → Op H
  | none, none => B.D.kinetic
  | none, some j => B.timeSpace j
  | some i, none => B.spaceTime i
  | some i, some j => B.spatial i j

def Fits (f : Family) (B : Blocks) :=
  ∀ i j, operator (block f (index i) (index j)) = principal B i j

theorem rowValue (f : Family) (i : Slot) (x : G) :
    row f i x = operator (block f i none) (x none) +
      (operator (block f i (some none)) (x (some none)) +
        ∑ j, operator (block f i (d j)) (x (d j))) := by
  rw [row,TorusRows.value,Fintype.sum_option,Fintype.sum_option]
  rfl

theorem velocity {f : Family} {B : Blocks} (h : Fits f B) (x : G) :
    row f none x = canonical B (potential f) x (x none) := by
  have t : operator (block f none none) = B.D.kinetic := h none none
  have q (j : Axis) : operator (block f none (d j)) = B.timeSpace j := h none (some j)
  rw [rowValue,t]
  simp only [q,canonical,potential]
  abel

theorem spatial {f : Family} {B : Blocks} (h : Fits f B) (x : G) (i : Axis) :
    row f (d i) x = flow B (potential f) i x (x none) := by
  have t : operator (block f (d i) none) = B.spaceTime i := h (some i) none
  have q (j : Axis) : operator (block f (d i) (d j)) = B.spatial i j := h (some i) (some j)
  rw [rowValue,t]
  simp only [q,flow,potential]
  abel

theorem assembled {f : Family} {B : Blocks} (h : Fits f B) (x y : G) :
    pairing f x y = variation B (potential f) x y := by
  rw [pairing,Fintype.sum_option,Fintype.sum_option,velocity h,variation]
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : H => ⟪a,y (d i)⟫) (spatial h x i)

end Gravity.TorusBlocks
