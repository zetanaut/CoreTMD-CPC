module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange

/-! A small-prime witness of nonsingularity in characteristic zero. -/
@[expose] public section
namespace TypedCore.CPC.Recoil
open Matrix
variable {n : ℕ}
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def check (A B : Square n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (((List.finRange n).map fun k => B i k * A k j).sum % 101 =
      if i = j then 1 else 0)

theorem certify (A B : Square n) (h : check A B = true) :
    (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 101)
  have identity : (B * A).map f = 1 := by
    ext i j
    simp only [check,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq] at h
    have e := h i j
    rw [Matrix.map_apply,Matrix.one_apply,Matrix.mul_apply]
    have d : (∑ k, B i k * A k j) = ((List.finRange n).map fun k => B i k * A k j).sum := by
      rw [← List.sum_toFinset _ (List.nodup_finRange n)]
      simp
    rw [d]
    change ((_ : ℤ) : ZMod 101) = _
    rw [← ZMod.intCast_mod]
    simp only [Nat.cast_ofNat, e]
    split <;> simp
  have nonzero : A.det ≠ 0 := by
    intro z
    have e := (f.map_det (B*A)).trans (congrArg Matrix.det identity)
    rw [Matrix.det_mul,z,mul_zero,map_zero,Matrix.det_one] at e
    exact (by decide : (0 : ZMod 101) ≠ 1) e
  change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr nonzero
end TypedCore.CPC.Recoil
