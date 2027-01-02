module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Theorems 8 and 9 in basis-free coordinates. With B the symmetric
nondegenerate DY form, use Z = V⁻¹ W D as the second block. This bijective
change of input identifies both the SIDIS and aligned annihilation pairings
with B (the latter up to its specified nonzero scalar). -/
@[expose] public section
open Function Module
namespace TypedCore.CPC.Blocks
noncomputable section
variable {E A : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup A] [Module ℝ A]
  (B : E ≃ₗ[ℝ] Dual ℝ E) (sym : ∀ x y, B x y = B y x)

omit [FiniteDimensional ℝ E] in
theorem sep {x y : E} (h : ∀ z, B x z = B y z) : x = y :=
  B.injective (LinearMap.ext h)

def Isometry (M : E ≃ₗ[ℝ] E) := ∀ x y, B (M x) (M y) = B x y

include sym in
/-- No regularity or slotwise dependence is assumed of either input map. -/
theorem rigidity {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    (α : (ι → E) → ι → E) (β : (κ → E) → κ → E) :
    ((∀ F i j, B (α F i) (α F j) = B (F i) (F j)) ∧
      ∀ F D i j, B (α F i) (β D j) = B (F i) (D j)) ↔
    ∃ M : E ≃ₗ[ℝ] E, Isometry B M ∧ (∀ F i, α F i = M (F i)) ∧
      ∀ D j, β D j = M (D j) := by
  constructor
  · rintro ⟨dy,si⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j⟩ := ‹Nonempty κ›
    let b := Module.Free.chooseBasis ℝ E
    let N : E →ₗ[ℝ] E := b.constr ℝ fun k => β (fun _ => b k) j
    have test (F : ι → E) (t : ι) : (B (α F t)).comp N = B (F t) := by
      apply b.ext
      intro k
      rw [LinearMap.comp_apply]
      unfold N
      rw [Module.Basis.constr_basis]
      exact si F _ t j
    have inj : Injective N := by
      intro x y e
      apply sep B
      intro z
      rw [sym x,sym y]
      have h : (B (α (fun _ => z) i)).comp N = B z := test _ _
      rw [← h,LinearMap.comp_apply,LinearMap.comp_apply,e]
    let n := LinearEquiv.ofBijective N ⟨inj,LinearMap.surjective_of_injective inj⟩
    let M := (B.trans n.symm.dualMap).trans B.symm
    have hα (F t) : α F t = M (F t) := by
      apply B.injective
      change B _ = B (B.symm _)
      rw [B.apply_symm_apply]
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := n.surjective x
      change B (α F t) (N z) = B (F t) (n.symm (n z))
      rw [n.symm_apply_apply]
      exact LinearMap.congr_fun (test F t) z
    have iso : Isometry B M := by
      intro x y
      have diag (z : E) : B (M z) (M z) = B z z := by
        simpa only [hα] using dy (fun _ => z) i i
      have h := diag (x+y)
      simp only [map_add,LinearMap.add_apply,diag] at h
      linarith [sym x y,sym (M x) (M y)]
    refine ⟨M,iso,hα,?_⟩
    intro D t
    apply sep B
    intro z
    obtain ⟨x,rfl⟩ := M.surjective z
    have h := si (fun _ => x) D i t
    rw [hα] at h
    rw [sym _ (M x),sym (M (D t)),iso]
    exact h
  · rintro ⟨M,h,e,f⟩
    exact ⟨fun F i j => by rw [e,e,h],fun F D i j => by rw [e,f,h]⟩

/-- The Gram map is the matrix Y as a linear map into the dual. -/
def gram (F : A →ₗ[ℝ] E) : A →ₗ[ℝ] Dual ℝ A :=
  F.dualMap.comp (B.toLinearMap.comp F)

theorem full_rank (F : A →ₗ[ℝ] E) :
    finrank ℝ (LinearMap.range (gram B F)) = finrank ℝ E ↔ Surjective F := by
  let H := F.dualMap.comp B.toLinearMap
  have eq : LinearMap.range (gram B F) = LinearMap.range (H.comp (LinearMap.range F).subtype) := by
    ext l
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨F.rangeRestrict x,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  constructor
  · intro h
    rw [eq] at h
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (h ▸ LinearMap.finrank_range_le _)))
  · intro onto
    have inj : Injective H := by
      intro x y e
      apply sep B
      intro v
      obtain ⟨a,rfl⟩ := onto v
      exact LinearMap.congr_fun e a
    have r : LinearMap.range (gram B F) = LinearMap.range H := by
      change LinearMap.range (H.comp F) = _
      rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr onto,Submodule.map_top]
    rw [r,LinearMap.finrank_range_of_inj inj]

variable {κ : Type*}
def same (F G : A →ₗ[ℝ] E) (Z W : κ → E) :=
  (∀ x y, B (G x) (G y) = B (F x) (F y)) ∧ ∀ x i, B (G x) (W i) = B (F x) (Z i)

include sym in
theorem orbit {F : A →ₗ[ℝ] E} (full : Surjective F) (G : A →ₗ[ℝ] E) (Z W : κ → E) :
    same B F G Z W ↔
    ∃! M : E ≃ₗ[ℝ] E, Isometry B M ∧ (∀ x, M (F x) = G x) ∧ ∀ i, M (Z i) = W i := by
  constructor
  · rintro ⟨dy,si⟩
    obtain ⟨s,hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr full)
    have sec (x) : F (s x) = x := LinearMap.congr_fun hs x
    let T := G.comp s
    have h (x y) : B (T x) (T y) = B x y := by
      change B (G _) (G _) = _
      rw [dy,sec,sec]
    have inj : Injective T := by
      intro x y e
      exact sep B fun z => by rw [← h,← h y,e]
    let M := LinearEquiv.ofBijective T ⟨inj,LinearMap.surjective_of_injective inj⟩
    have e (x) : M (F x) = G x := by
      apply sep B
      intro z
      obtain ⟨y,rfl⟩ := M.surjective z
      change B (T _) (T y) = B _ (G (s y))
      rw [h,dy,sec]
    refine ⟨M,⟨h,e,?_⟩,?_⟩
    · intro i
      apply sep B
      intro z
      obtain ⟨y,rfl⟩ := M.surjective z
      change B (T _) (T y) = B _ (G (s y))
      rw [h,sym (W i),si,sec,sym]
    · rintro N ⟨_,en,_⟩
      apply LinearEquiv.ext
      intro z
      obtain ⟨x,rfl⟩ := full z
      rw [en,e]
  · rintro ⟨M,⟨iso,ef,ez⟩,_⟩
    exact ⟨fun x y => by rw [← ef,← ef,iso],fun x i => by rw [← ef,← ez,iso]⟩

omit [FiniteDimensional ℝ E] in
include sym in
theorem reconstruction {F : A →ₗ[ℝ] E} (full : Surjective F) (Z : κ → E) :
    (∃ X : κ → A, ∀ x i, B (F x) (F (X i)) = B (F x) (Z i)) ∧
    ∀ X : κ → A, (∀ x i, B (F x) (F (X i)) = B (F x) (Z i)) →
      ∀ i j, B (Z i) (Z j) = B (F (X j)) (Z i) := by
  choose g hg using (show ∀ x, ∃ y, F y = x from fun x => full x)
  refine ⟨⟨fun i => g (Z i),fun x i => by rw [hg]⟩,?_⟩
  intro X h i j
  obtain ⟨x,e⟩ := full (Z i)
  rw [sym (F (X j)),← e,h]

/- A direct completion argument, including isotropic annihilators. -/
include sym in
theorem uniqueness [Nonempty κ] (F : A →ₗ[ℝ] E) (Z : κ → E) :
    (∀ (G : A →ₗ[ℝ] E) (W : κ → E), same B F G Z W →
      ∀ i j, B (W i) (W j) = B (Z i) (Z j)) ↔
    finrank ℝ (LinearMap.range (gram B F)) = finrank ℝ E := by
  rw [full_rank]
  constructor
  · intro unique
    by_contra notFull
    have proper : LinearMap.range F < ⊤ :=
      lt_top_iff_ne_top.mpr fun e => notFull (LinearMap.range_eq_top.mp e)
    obtain ⟨l,nl,hl⟩ := (LinearMap.range F).exists_le_ker_of_lt_top proper
    let n := B.symm l
    have orth (x) : B n (F x) = 0 := by
      unfold n
      rw [B.apply_symm_apply]
      exact hl ⟨x,rfl⟩
    have vanish (G : A →ₗ[ℝ] E) (sameG : same B F G Z Z)
        (v : E) (hv : ∀ x, B v (G x) = 0) (i : κ) :
        B v v = 0 ∧ B v (Z i) = 0 := by
      have hp := unique G (fun j => Z j + v)
        ⟨sameG.1,fun x j => by rw [map_add,sym _ v,hv,add_zero,sameG.2]⟩ i i
      have hm := unique G (fun j => Z j - v)
        ⟨sameG.1,fun x j => by rw [map_sub,sym _ v,hv,sub_zero,sameG.2]⟩ i i
      simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at hp hm
      constructor <;> linarith [sym v (Z i)]
    obtain ⟨i⟩ := ‹Nonempty κ›
    have base := vanish F ⟨fun _ _ => rfl,fun _ _ => rfl⟩ n orth
    have nn := (base i).1
    have hn : n ≠ 0 := fun e => nl (by
      have en := congrArg B e
      simpa [n] using en)
    obtain ⟨k,hk⟩ := Module.Projective.exists_dual_eq_one ℝ hn
    let m := B.symm k
    have mn : B m n = 1 := by simp [m,hk]
    let G := F - ((B m).comp F).smulRight n
    have defG (x) : G x = F x - B m (F x) • n := rfl
    have sameG : same B F G Z Z := by
      constructor
      · intro x y
        rw [defG,defG]
        simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
          orth,nn,sym (F x) n]
        ring
      · intro x j
        rw [defG,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,(base j).2]
        simp
    have mg (x) : B m (G x) = 0 := by rw [defG,map_sub,map_smul,mn,smul_eq_mul,mul_one,sub_self]
    have ng (x) : B n (G x) = 0 := by rw [defG,map_sub,map_smul,orth,nn,smul_zero,sub_zero]
    have mm := (vanish G sameG m mg i).1
    have e := (vanish G sameG (m+n) (by
      intro x; rw [map_add,LinearMap.add_apply,mg,ng,add_zero]) i).1
    simp only [map_add,LinearMap.add_apply] at e
    linarith [sym n m]
  · intro full G W h i j
    obtain ⟨M,⟨iso,_,ez⟩,_⟩ := (orbit B sym full G Z W).mp h
    rw [← ez,← ez,iso]

/- Return from Z to D. With R = V⁻¹ W, the fragmentation map is
R⁻¹ M R. Equivalently W N = M⁻ᵀ W, which also determines N uniquely. -/
omit [FiniteDimensional ℝ E] in
theorem fragmentation_map (W : E ≃ₗ[ℝ] Dual ℝ E) (M : E ≃ₗ[ℝ] E)
    (iso : Isometry B M) :
    let R := W.trans B.symm
    ∀ N : E → E, (∀ x y, W (N y) (M x) = W y x) ↔
      ∀ y, N y = R.symm (M (R y)) := by
  intro R N
  have h (x y) : W (R.symm (M (R y))) (M x) = W y x := by
    have eq (z) : B (R z) = W z := B.apply_symm_apply _
    rw [← eq,R.apply_symm_apply,iso,eq]
  constructor
  · intro e y
    apply W.injective
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := M.surjective z
    rw [e,h]
  · intro e x y
    rw [e,h]
end
end TypedCore.CPC.Blocks
