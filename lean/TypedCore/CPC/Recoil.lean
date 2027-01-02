module
public import TypedCore.CPC.Grids
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

/-! Bilinear rank argument for Proposition 17. The connection from physical
inputs to a specified row-scaled minor is an explicit premise. -/
@[expose] public section
namespace TypedCore.CPC.Recoil
open Module LinearMap Matrix
noncomputable section
variable {J M E : Type*} [AddCommGroup E] [Module ℝ E]
variable (C : E →ₗ[ℝ] E →ₗ[ℝ] (J → ℝ)) (a b : E)

def derivative : E × E →ₗ[ℝ] (J → ℝ) :=
  (C.flip b).comp (fst ℝ E E) + (C a).comp (snd ℝ E E)

def Line : Prop := ∀ x y, C x b + C a y = 0 → ∃ l : ℝ, x = l • a ∧ y = l • (-b)

theorem minor_line [FiniteDimensional ℝ E] (dim : finrank ℝ E = 7) (ha : a ≠ 0)
    (A : Square 13) (cert : (A.map (Int.castRingHom ℝ)).det ≠ 0)
    (cols : (Fin 13 → ℝ) →ₗ[ℝ] E × E) (rows : (J → ℝ) → (Fin 13 → ℝ))
    (link : ∀ v, rows (derivative C a b (cols v)) = A.map (Int.castRingHom ℝ) *ᵥ v) :
    Line C a b := by
  let L := derivative C a b
  have inj : Function.Injective (L.comp cols) := by
    intro x y e
    apply Matrix.mulVec_injective_of_det_ne_zero cert
    rw [← link,← link]
    exact congrArg rows e
  have lower := Submodule.finrank_mono (LinearMap.range_comp_le_range cols L)
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin] at lower
  have rank := L.finrank_range_add_finrank_ker
  rw [finrank_prod,dim] at rank
  have m : (a,-b) ∈ ker L := by
    change C a b + C a (-b) = 0
    rw [map_neg,add_neg_cancel]
  have nz : (a,-b) ≠ (0 : E × E) := fun e => ha (congrArg Prod.fst e)
  have hpos := Submodule.finrank_mono (show Submodule.span ℝ {(a,-b)} ≤ ker L from Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m))
  rw [finrank_span_singleton nz] at hpos
  have hker := eq_span_singleton_of_mem_of_finrank_eq_one (show finrank ℝ (ker L) = 1 by omega) m nz
  intro x y eq
  have h : (x,y) ∈ ker L := eq
  rw [hker,Submodule.mem_span_singleton] at h
  obtain ⟨l,hl⟩ := h
  exact ⟨l,congrArg Prod.fst hl.symm,congrArg Prod.snd hl.symm⟩

def mix (t : ℝ) := (1-t) • a + t • b

variable (sym : ∀ v w, C v w = C w v)
include sym in
theorem exchange (t : ℝ) :
    C (mix a b t) (mix b a t) = C (mix a b (1-t)) (mix b a (1-t)) := by
  unfold mix
  rw [sub_sub_cancel,sym,add_comm (t • a),add_comm (t • b)]

include sym in
theorem mixed_line (h : Line C a b) {t : ℝ} (ht : t ≠ 1/2) :
    Line C (mix a b t) (mix b a t) := by
  intro x y e
  have eq : C (mix x y t) b + C a (mix y x t) = 0 := by
    simp only [mix,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at e ⊢
    rw [sym y b,sym a x]
    rw [← e]
    abel
  obtain ⟨l,hx,hy⟩ := h _ _ eq
  have nz : 1-2*t ≠ 0 := by intro z; apply ht; linarith
  refine ⟨l/(1-2*t),?_,?_⟩
  · apply (smul_right_injective E nz)
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ nz]
    calc
      _ = (1-t) • mix x y t - t • mix y x t := by unfold mix; module
      _ = _ := by rw [hx,hy]; unfold mix; module
  · apply (smul_right_injective E nz)
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ nz]
    calc
      _ = (1-t) • mix y x t - t • mix x y t := by unfold mix; module
      _ = _ := by rw [hx,hy]; unfold mix; module

/-- Injectivity of the normalized response differential. The first shared
bin is enough to equate the mass variations. -/
theorem normalized (h : Line C a b) (u : E →ₗ[ℝ] ℝ) (ha : u a = 1) (hb : u b = 1)
    (obs : M → J → Prop) (first : J) (positive : C a b first ≠ 0)
    (allMass : ∀ m, obs m first) (allBin : ∀ j, ∃ m, obs m j)
    (x y : E) (ν : M → ℝ) (hx : u x = 0) (hy : u y = 0)
    (zero : ∀ m j, obs m j → C x b j + C a y j + ν m * C a b j = 0) :
    x = 0 ∧ y = 0 ∧ ν = 0 := by
  obtain ⟨m,_⟩ := allBin first
  have eq (n) : ν n = ν m := by
    apply mul_right_cancel₀ positive
    linarith [zero n first (allMass n),zero m first (allMass m)]
  have e : C (x + ν m • a) b + C a y = 0 := by
    funext j
    obtain ⟨n,hn⟩ := allBin j
    have r := zero n j hn
    rw [eq n] at r
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    linarith
  obtain ⟨l,h1,h2⟩ := h _ _ e
  rw [h2,map_smul,map_neg,hb,smul_eq_mul] at hy
  have l0 : l = 0 := by linarith
  rw [l0,zero_smul] at h1 h2
  have hm := congrArg u h1
  rw [map_add,map_smul,hx,ha,map_zero,smul_eq_mul] at hm
  have m0 : ν m = 0 := by linarith
  rw [m0,zero_smul,add_zero] at h1
  exact ⟨h1,h2,funext fun n => (eq n).trans m0⟩

include sym in
theorem midpoint (x : E) :
    C x (mix b a (1/2)) + C (mix a b (1/2)) (-x) = 0 := by
  have eq : mix b a (1/2) = mix a b (1/2) := by unfold mix; module
  rw [eq,sym x,map_neg,add_neg_cancel]

/- Simultaneous conclusion for every off-centre path parameter,
with one of the three certified minors and the declared bin coverage. -/
include sym in
theorem path [FiniteDimensional ℝ E] (dim : finrank ℝ E = 7)
    (A : Square 13) (grid : A = grid40 ∨ A = grid80 ∨ A = grid160)
    (cols : (Fin 13 → ℝ) →ₗ[ℝ] E × E) (rows : (J → ℝ) → (Fin 13 → ℝ))
    (link : ∀ v, rows (derivative C a b (cols v)) = A.map (Int.castRingHom ℝ) *ᵥ v)
    (u : E →ₗ[ℝ] ℝ) (ha : u a = 1) (hb : u b = 1)
    (obs : M → J → Prop) (first : J) (allMass : ∀ m, obs m first)
    (allBin : ∀ j, ∃ m, obs m j)
    (t : ℝ) (ht : t ≠ 1/2) (positive : C (mix a b t) (mix b a t) first ≠ 0)
    (x y : E) (ν : M → ℝ) (hx : u x = 0) (hy : u y = 0)
    (zero : ∀ m j, obs m j → C x (mix b a t) j + C (mix a b t) y j +
      ν m * C (mix a b t) (mix b a t) j = 0) :
    x = 0 ∧ y = 0 ∧ ν = 0 := by
  have cert : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    rcases grid with rfl | rfl | rfl
    · exact nonsingular40
    · exact nonsingular80
    · exact nonsingular160
  have nz : a ≠ 0 := by intro e; rw [e,map_zero] at ha; exact zero_ne_one ha
  have line := minor_line C a b dim nz A cert cols rows link
  apply normalized C _ _ (mixed_line C a b sym line ht) u _ _ obs first positive
    allMass allBin x y ν hx hy zero
  all_goals simp only [mix,map_add,map_smul,ha,hb,smul_eq_mul]; ring
end
end TypedCore.CPC.Recoil
