/-
Instance U-1 of `docs/ROADMAP.md` (update of 21 November 2026): a chart whose predictions pair
two tables pointwise on a finite set of nodes, as an instance of Part D.

`J` is a finite set of nodes, `k` a commutative ring (the real numbers in the application) and
`A = J → k` the ring of `k`-valued functions on the nodes, with pointwise operations. A table of the first kind is an element of `A` on which `A` acts on the right, a
table of the second kind an element of `A` on which `A` acts on the left. A chart is given by
weights `κ b j`, one row for each bin `b`; its prediction for a pair of tables is

  `predict κ g₁ g₂ b = ∑ j, κ b j * (g₁ j * g₂ j)`.

A unit `z` of the node algebra acts on the two inputs by `(g₁ z⁻¹, z g₂)`. The pointwise
product and every prediction of this balanced chart are unchanged. A unit takes unit values
at every node. Over a field this means nowhere zero. A TMD presentation change requires a
separate certificate for the complete realization. No sign condition is placed on the weights.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import TypedCore.Balanced

namespace TypedCore.DrellYan.Conjugate

open TypedCore TensorProduct MulOpposite

variable {k : Type} [CommRing k] {J B : Type} [Fintype J]

/-- The chart as a linear map out of the tensor product of the two kinds of tables: the
product of the two tables, followed by the weights. -/
noncomputable def chart (κ : Matrix B J k) : (J → k) ⊗[k] (J → k) →ₗ[k] (B → k) :=
  (Matrix.mulVecLin κ).comp (LinearMap.mul' k (J → k))

/-- The prediction of a pair of tables in every bin. -/
def predict (κ : Matrix B J k) (g₁ g₂ : J → k) : B → k :=
  fun b => ∑ j, κ b j * (g₁ j * g₂ j)

theorem chart_tmul (κ : Matrix B J k) (g₁ g₂ : J → k) :
    chart κ (g₁ ⊗ₜ[k] g₂) = predict κ g₁ g₂ := by
  funext b
  simp [chart, predict, Matrix.mulVec, dotProduct]

/-- The prediction depends on the pair of tables only through their product. -/
theorem predict_eq_of_mul_eq (κ : Matrix B J k) {g₁ g₂ h₁ h₂ : J → k}
    (h : g₁ * g₂ = h₁ * h₂) : predict κ g₁ g₂ = predict κ h₁ h₂ := by
  funext b
  have hj : ∀ j, g₁ j * g₂ j = h₁ j * h₂ j := fun j => congrFun h j
  simp [predict, hj]

/-- D-D1: the chart is balanced over the ring of functions on the nodes. -/
theorem chart_balanced (κ : Matrix B J k) : LinBalanced (J → k) (chart κ) := by
  intro a n m
  rw [chart_tmul, chart_tmul]
  refine predict_eq_of_mul_eq κ ?_
  rw [op_smul_eq_mul, smul_eq_mul, mul_assoc]

/-- T-D3 on this chart. Reciprocal unit actions preserve every bin prediction. -/
theorem predict_unit_change (κ : Matrix B J k) (z : (J → k)ˣ) (g₁ g₂ : J → k) :
    predict κ (g₁ * (↑z⁻¹ : J → k)) ((z : J → k) * g₂) = predict κ g₁ g₂ := by
  have h := (chart_balanced κ).unit_change z g₁ g₂
  rwa [op_smul_eq_mul, smul_eq_mul, chart_tmul, chart_tmul] at h

section Field

variable {K : Type} [Field K]

/-- Over a field, a function without zeros is a unit of the ring of functions. -/
def unitOfNeZero (u : J → K) (hu : ∀ j, u j ≠ 0) : (J → K)ˣ where
  val := u
  inv := fun j => (u j)⁻¹
  val_inv := by funext j; simp [hu j]
  inv_val := by funext j; simp [hu j]

/-- The same statement for a function without zeros, written out at the nodes. -/
theorem predict_div_mul (κ : Matrix B J K) (u : J → K) (hu : ∀ j, u j ≠ 0) (g₁ g₂ : J → K) :
    predict κ (fun j => g₁ j / u j) (fun j => u j * g₂ j) = predict κ g₁ g₂ := by
  have h := predict_unit_change κ (unitOfNeZero u hu) g₁ g₂
  have e₁ : (g₁ * (↑(unitOfNeZero u hu)⁻¹ : J → K)) = fun j => g₁ j / u j := by
    funext j; simp [unitOfNeZero, div_eq_mul_inv]
  have e₂ : ((unitOfNeZero u hu : J → K) * g₂) = fun j => u j * g₂ j := by
    funext j; simp [unitOfNeZero]
  rwa [e₁, e₂] at h

end Field

/-- The chart descends to the balanced tensor product (T-D1): a prediction is a function of
the class of the pair of tables. -/
noncomputable def chartOnCore (κ : Matrix B J k) :
    LinBalancedTensor k (J → k) (J → k) (J → k) →ₗ[k] (B → k) :=
  linBalancedLift (chart κ) (chart_balanced κ)

theorem chartOnCore_mk (κ : Matrix B J k) (g₁ g₂ : J → k) :
    chartOnCore κ (linBalancedMk k (J → k) (J → k) (J → k) (g₁ ⊗ₜ[k] g₂)) = predict κ g₁ g₂ := by
  rw [chartOnCore, linBalancedLift_mk, chart_tmul]

/-- An instance with two nodes and one bin, over the integers: the pairs `(1, 2), (3, 1)` and
`(-1, 2), (-3, 1)` differ by the unit `(-1, 1)` and give the same prediction. -/
example : predict (k := ℤ) (fun (_ : Unit) (_ : Fin 2) => 1) ![1, 2] ![3, 1] ()
    = predict (k := ℤ) (fun (_ : Unit) (_ : Fin 2) => 1) ![-1, 2] ![-3, 1] () := by
  simp [predict, Fin.sum_univ_two]

end TypedCore.DrellYan.Conjugate
