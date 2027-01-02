/-
SPEC Part D: presentation redundancy; the balanced core.

Every declaration that carries a SPEC ID says so in its docstring.

Monoid objects are mathlib's `MonObj`. Mathlib has two-sided bimodule objects (`Bimod`) and
their tensor product, defined by the same coequalizer as D-D2; one-sided right modules are
not available as such, so the two small structures below are defined here.
-/
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Opposite
import TypedCore.Core

namespace TypedCore

open CategoryTheory Limits MonoidalCategory

universe v u

section Categorical

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- D-D1. A right module over a monoid `A` in a monoidal category. -/
structure RightModule (A : V) [MonObj A] where
  /-- the underlying object -/
  X : V
  /-- the action `ρ : X ⊗ A ⟶ X` -/
  act : X ⊗ A ⟶ X
  act_one : X ◁ (MonObj.one : 𝟙_ V ⟶ A) ≫ act = (ρ_ X).hom
  act_mul : X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ act = (α_ X A A).inv ≫ act ▷ A ≫ act

/-- D-D1. A left module over a monoid `A` in a monoidal category. -/
structure LeftModule (A : V) [MonObj A] where
  /-- the underlying object -/
  X : V
  /-- the action `λ : A ⊗ X ⟶ X` -/
  act : A ⊗ X ⟶ X
  one_act : (MonObj.one : 𝟙_ V ⟶ A) ▷ X ≫ act = (λ_ X).hom
  mul_act : (MonObj.mul : A ⊗ A ⟶ A) ▷ X ≫ act = (α_ A A X).hom ≫ A ◁ act ≫ act

/-- A monoid is a right module over itself. -/
def RightModule.regular (A : V) [MonObj A] : RightModule A where
  X := A
  act := MonObj.mul
  act_one := MonObj.mul_one A
  act_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- A monoid is a left module over itself. -/
def LeftModule.regular (A : V) [MonObj A] : LeftModule A where
  X := A
  act := MonObj.mul
  one_act := MonObj.one_mul A
  mul_act := MonObj.mul_assoc A

variable {A : V} [MonObj A] (N : RightModule A) (M : LeftModule A)

/-- D-D1. A map `φ : N ⊗ M ⟶ X` is balanced if `φ ∘ (ρ ⊗ 1) = φ ∘ (1 ⊗ λ) ∘ α`. -/
def Balanced {X : V} (φ : N.X ⊗ M.X ⟶ X) : Prop :=
  N.act ▷ M.X ≫ φ = ((α_ N.X A M.X).hom ≫ N.X ◁ M.act) ≫ φ

theorem Balanced.comp {X Y : V} {φ : N.X ⊗ M.X ⟶ X} (hφ : Balanced N M φ) (f : X ⟶ Y) :
    Balanced N M (φ ≫ f) := by
  unfold Balanced at hφ ⊢
  rw [← Category.assoc, hφ, Category.assoc]

/-- A map is balanced as soon as its composite with a monomorphism is. -/
theorem Balanced.of_comp_mono {X Y : V} {φ : N.X ⊗ M.X ⟶ X} (f : X ⟶ Y) [Mono f]
    (h : Balanced N M (φ ≫ f)) : Balanced N M φ := by
  unfold Balanced at h ⊢
  rw [← cancel_mono f]
  simpa only [Category.assoc] using h

variable [HasCoequalizers V]

/-- D-D2. The balanced core `N ⊗_A M`: the coequalizer of `ρ ⊗ 1` and `(1 ⊗ λ) ∘ α`. -/
noncomputable def balancedTensor : V :=
  coequalizer (N.act ▷ M.X) ((α_ N.X A M.X).hom ≫ N.X ◁ M.act)

/-- D-D2. The quotient map `q : N ⊗ M ⟶ N ⊗_A M`. -/
noncomputable def balancedπ : N.X ⊗ M.X ⟶ balancedTensor N M :=
  coequalizer.π (N.act ▷ M.X) ((α_ N.X A M.X).hom ≫ N.X ◁ M.act)

instance balancedπ_epi : Epi (balancedπ N M) :=
  inferInstanceAs (Epi (coequalizer.π (N.act ▷ M.X) ((α_ N.X A M.X).hom ≫ N.X ◁ M.act)))

/-- The quotient map is balanced. -/
theorem balancedπ_balanced : Balanced N M (balancedπ N M) :=
  coequalizer.condition (N.act ▷ M.X) ((α_ N.X A M.X).hom ≫ N.X ◁ M.act)

/-- The map out of `N ⊗_A M` induced by a balanced map. -/
noncomputable def balancedDesc {X : V} (φ : N.X ⊗ M.X ⟶ X) (hφ : Balanced N M φ) :
    balancedTensor N M ⟶ X :=
  coequalizer.desc φ hφ

@[reassoc (attr := simp)]
theorem balancedπ_balancedDesc {X : V} (φ : N.X ⊗ M.X ⟶ X) (hφ : Balanced N M φ) :
    balancedπ N M ≫ balancedDesc N M φ hφ = φ :=
  coequalizer.π_desc φ hφ

/-- T-D1 (representation). Precomposition with `q` is a bijection between maps
`N ⊗_A M ⟶ X` and balanced maps `N ⊗ M ⟶ X`. -/
noncomputable def balancedEquiv (X : V) :
    (balancedTensor N M ⟶ X) ≃ {φ : N.X ⊗ M.X ⟶ X // Balanced N M φ} where
  toFun g := ⟨balancedπ N M ≫ g, (balancedπ_balanced N M).comp N M g⟩
  invFun φ := balancedDesc N M φ.1 φ.2
  left_inv _ := (cancel_epi (balancedπ N M)).1 (balancedπ_balancedDesc N M _ _)
  right_inv φ := Subtype.ext (balancedπ_balancedDesc N M φ.1 φ.2)

@[simp] theorem balancedEquiv_apply_coe {X : V} (g : balancedTensor N M ⟶ X) :
    (balancedEquiv N M X g : N.X ⊗ M.X ⟶ X) = balancedπ N M ≫ g := rfl

/-- T-D1, naturality in `X`. -/
theorem balancedEquiv_natural {X Y : V} (g : balancedTensor N M ⟶ X) (f : X ⟶ Y) :
    (balancedEquiv N M Y (g ≫ f) : N.X ⊗ M.X ⟶ Y) =
      (balancedEquiv N M X g : N.X ⊗ M.X ⟶ X) ≫ f := by
  simp

/-- T-D2 (terminality). If `p : N ⊗ M ⟶ Q` is an epimorphism through which every balanced map
factors, there is exactly one `h : Q ⟶ N ⊗_A M` with `p ≫ h = q`. -/
theorem balanced_terminal {Q : V} (p : N.X ⊗ M.X ⟶ Q) [Epi p]
    (hp : ∀ (X : V) (φ : N.X ⊗ M.X ⟶ X), Balanced N M φ → ∃ ψ : Q ⟶ X, p ≫ ψ = φ) :
    ∃! h : Q ⟶ balancedTensor N M, p ≫ h = balancedπ N M := by
  obtain ⟨h, hh⟩ := hp _ (balancedπ N M) (balancedπ_balanced N M)
  exact ⟨h, hh, fun h' hh' => (cancel_epi p).1 (hh'.trans hh.symm)⟩

section RelationToCore

variable [Regular V] {O : V} (Φ : N.X ⊗ M.X ⟶ O) (hΦ : Balanced N M Φ)

omit [HasCoequalizers V] in
include hΦ in
theorem coreE_balanced : Balanced N M (coreE Φ) :=
  Balanced.of_comp_mono N M (coreM Φ) (by rw [coreE_coreM]; exact hΦ)

/-- T-D4. The comparison map `N ⊗_A M ⟶ Im Φ` for a balanced `Φ`. -/
noncomputable def balancedToCore : balancedTensor N M ⟶ core Φ :=
  balancedDesc N M (coreE Φ) (coreE_balanced N M Φ hΦ)

/-- T-D4. Compatibility with the quotient maps. -/
@[reassoc (attr := simp)]
theorem balancedπ_balancedToCore : balancedπ N M ≫ balancedToCore N M Φ hΦ = coreE Φ :=
  balancedπ_balancedDesc N M _ _

/-- T-D4. Compatibility with the descended maps: `c ≫ m_Φ = Φ̄`. -/
@[reassoc (attr := simp)]
theorem balancedToCore_coreM :
    balancedToCore N M Φ hΦ ≫ coreM Φ = balancedDesc N M Φ hΦ := by
  rw [← cancel_epi (balancedπ N M)]
  simp

/-- T-D4. The comparison map is a regular epimorphism. -/
instance balancedToCore_isRegularEpi : IsRegularEpi (balancedToCore N M Φ hΦ) := by
  have : StrongEpi (balancedπ N M ≫ balancedToCore N M Φ hΦ) := by
    rw [balancedπ_balancedToCore]; infer_instance
  have : StrongEpi (balancedToCore N M Φ hΦ) := strongEpi_of_strongEpi (balancedπ N M) _
  infer_instance

include hΦ in
/-- T-D4 (relation to Part A). There is exactly one regular epimorphism `N ⊗_A M ⟶ Im Φ`
compatible with the quotient maps. -/
theorem balancedToCore_existsUnique :
    ∃! c : balancedTensor N M ⟶ core Φ, IsRegularEpi c ∧ balancedπ N M ≫ c = coreE Φ :=
  ⟨balancedToCore N M Φ hΦ, ⟨inferInstance, balancedπ_balancedToCore N M Φ hΦ⟩, fun _ hc =>
    (cancel_epi (balancedπ N M)).1 (hc.2.trans (balancedπ_balancedToCore N M Φ hΦ).symm)⟩

/-- T-D4. The comparison map is an isomorphism if and only if the descended map `Φ̄` is a
monomorphism. -/
theorem balancedToCore_isIso_iff :
    IsIso (balancedToCore N M Φ hΦ) ↔ Mono (balancedDesc N M Φ hΦ) := by
  constructor
  · intro _
    rw [← balancedToCore_coreM N M Φ hΦ]
    infer_instance
  · intro _
    have : Mono (balancedToCore N M Φ hΦ) := mono_of_mono_fac (balancedToCore_coreM N M Φ hΦ)
    exact isIso_of_regularEpi_of_mono _ (IsRegularEpi.getStruct _)

end RelationToCore

end Categorical

/-! ### Modules over a commutative ring: T-D3 -/

section Modules

open TensorProduct MulOpposite

variable (k : Type*) [CommRing k] (A : Type*) [Ring A]
variable (N : Type*) [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N]
variable (M : Type*) [AddCommGroup M] [Module k M] [Module A M]

variable {k N M} in
/-- D-D1 for modules over a commutative ring `k`: a `k`-linear map out of `N ⊗[k] M` is
balanced if `φ (n a ⊗ m) = φ (n ⊗ a m)`. A right `A`-module is a module over `Aᵐᵒᵖ`. -/
def LinBalanced {X : Type*} [AddCommGroup X] [Module k X] (φ : N ⊗[k] M →ₗ[k] X) : Prop :=
  ∀ (a : A) (n : N) (m : M), φ ((op a • n) ⊗ₜ[k] m) = φ (n ⊗ₜ[k] (a • m))

variable {k A N M} in
/-- T-D3 for an arbitrary balanced map: a change of presentation by a unit `z` of `A` is not
seen by any balanced map. -/
theorem LinBalanced.unit_change {X : Type*} [AddCommGroup X] [Module k X]
    {φ : N ⊗[k] M →ₗ[k] X} (hφ : LinBalanced A φ) (z : Aˣ) (n : N) (m : M) :
    φ ((op (↑z⁻¹ : A) • n) ⊗ₜ[k] ((z : A) • m)) = φ (n ⊗ₜ[k] m) := by
  rw [← hφ (z : A), smul_smul, ← op_mul, Units.inv_mul, op_one, one_smul]

/-- The relations defining the balanced tensor product. -/
def balancedRelations : Submodule k (N ⊗[k] M) :=
  Submodule.span k {t | ∃ (a : A) (n : N) (m : M), t = (op a • n) ⊗ₜ[k] m - n ⊗ₜ[k] (a • m)}

/-- D-D2 for modules: `N ⊗_A M` as a quotient of `N ⊗[k] M`. -/
abbrev LinBalancedTensor : Type _ := (N ⊗[k] M) ⧸ balancedRelations k A N M

/-- D-D2 for modules: the quotient map `q : N ⊗[k] M → N ⊗_A M`. -/
def linBalancedMk : N ⊗[k] M →ₗ[k] LinBalancedTensor k A N M :=
  (balancedRelations k A N M).mkQ

theorem linBalancedMk_surjective : Function.Surjective (linBalancedMk k A N M) :=
  Submodule.mkQ_surjective _

/-- The quotient map is balanced. -/
theorem linBalancedMk_balanced : LinBalanced A (linBalancedMk k A N M) := by
  intro a n m
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨a, n, m, rfl⟩)

variable {k A N M} in
/-- T-D1 for modules: a balanced map descends to the quotient. -/
def linBalancedLift {X : Type*} [AddCommGroup X] [Module k X] (φ : N ⊗[k] M →ₗ[k] X)
    (hφ : LinBalanced A φ) : LinBalancedTensor k A N M →ₗ[k] X :=
  (balancedRelations k A N M).liftQ φ (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, n, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hφ a n m, sub_self])

variable {k A N M} in
@[simp] theorem linBalancedLift_mk {X : Type*} [AddCommGroup X] [Module k X]
    (φ : N ⊗[k] M →ₗ[k] X) (hφ : LinBalanced A φ) (t : N ⊗[k] M) :
    linBalancedLift φ hφ (linBalancedMk k A N M t) = φ t := rfl

variable {k A N M} in
/-- T-D1 for modules, uniqueness. -/
theorem linBalancedLift_unique {X : Type*} [AddCommGroup X] [Module k X]
    (φ : N ⊗[k] M →ₗ[k] X) (hφ : LinBalanced A φ) (ψ : LinBalancedTensor k A N M →ₗ[k] X)
    (hψ : ∀ t, ψ (linBalancedMk k A N M t) = φ t) : ψ = linBalancedLift φ hφ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨t, rfl⟩ := linBalancedMk_surjective k A N M x
  rw [hψ, linBalancedLift_mk]

/-- T-D3 (presentation change). For every unit `z ∈ Aˣ`,
`q (n z⁻¹ ⊗ z m) = q (n ⊗ m)`. -/
theorem linBalancedMk_unit_change (z : Aˣ) (n : N) (m : M) :
    linBalancedMk k A N M ((op (↑z⁻¹ : A) • n) ⊗ₜ[k] ((z : A) • m)) =
      linBalancedMk k A N M (n ⊗ₜ[k] m) :=
  (linBalancedMk_balanced k A N M).unit_change z n m

end Modules

end TypedCore
