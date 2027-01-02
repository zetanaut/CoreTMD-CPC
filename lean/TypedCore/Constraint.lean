/-
SPEC Part E: constraints, types and laws (set level).

Every declaration that carries a SPEC ID says so in its docstring.
-/
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Hom.Basic

namespace TypedCore

universe u v w

/-- The setting of SPEC Part E: a carrier `X`, a surjective core map `q : X → P` and an
injective descended saturated observable `m : P → O`. -/
structure CoreSetting (X : Type u) (P : Type v) (O : Type w) where
  /-- the core map -/
  q : X → P
  /-- the descended saturated observable -/
  m : P → O
  q_surjective : Function.Surjective q
  m_injective : Function.Injective m

/-- D-E1. A constraint on `X` is a subset of `X`. -/
abbrev Constraint (X : Type u) := Set X

/-- D-E1. A catalogue is a family of generators `g i ⊆ X`. (The SPEC asks for a finite
family; finiteness is assumed only where it is used, in `TypedCore.Label`.) -/
abbrev Catalogue (I : Type v) (X : Type u) := I → Set X

namespace Catalogue

variable {I : Type v} {X : Type u} {Θ Θ' : Type*} (g : Catalogue I X)

/-- D-E1. The type `g_S = ⋂_{i ∈ S} g_i`. -/
def type (S : Set I) : Set X := ⋂ i ∈ S, g i

theorem mem_type {S : Set I} {x : X} : x ∈ g.type S ↔ ∀ i ∈ S, x ∈ g i := by
  simp [type]

/-- D-E1. `g_∅ = X`. -/
@[simp] theorem type_empty : g.type ∅ = Set.univ := by
  ext x; simp [mem_type]

/-- A larger index set gives a smaller type. -/
theorem type_anti {S S' : Set I} (h : S ⊆ S') : g.type S' ⊆ g.type S := fun _ hx =>
  (g.mem_type).2 fun i hi => (g.mem_type).1 hx i (h hi)

theorem type_subset_generator {S : Set I} {i : I} (hi : i ∈ S) : g.type S ⊆ g i := fun _ hx =>
  (g.mem_type).1 hx i hi

/-- D-E2. `S_h = {i : h(Θ) ⊆ g_i}`, the generators that the model `h` satisfies. -/
def satisfied (h : Θ → X) : Set I := {i | Set.range h ⊆ g i}

theorem mem_satisfied {h : Θ → X} {i : I} : i ∈ g.satisfied h ↔ Set.range h ⊆ g i := Iff.rfl

/-- D-E2. The principal type `type(h) = g_{S_h}`. -/
def principalType (h : Θ → X) : Set X := g.type (g.satisfied h)

/-- A model factors through a type exactly when it satisfies every generator of the type. -/
theorem range_subset_type_iff {h : Θ → X} {S : Set I} :
    Set.range h ⊆ g.type S ↔ S ⊆ g.satisfied h := by
  constructor
  · intro hS i hi
    exact hS.trans (g.type_subset_generator hi)
  · intro hS x hx
    exact (g.mem_type).2 fun i hi => hS hi hx

/-- T-E1, first half. `h` factors through `type(h)`. -/
theorem range_subset_principalType (h : Θ → X) : Set.range h ⊆ g.principalType h :=
  (g.range_subset_type_iff).2 subset_rfl

/-- T-E1, second half. `type(h)` is the least type through which `h` factors. -/
theorem principalType_least (h : Θ → X) (S : Set I) (hS : Set.range h ⊆ g.type S) :
    g.principalType h ⊆ g.type S :=
  g.type_anti ((g.range_subset_type_iff).1 hS)

/-- T-E1 in the form "factors through": the corestriction of `h` to its principal type. -/
def toPrincipalType (h : Θ → X) : Θ → g.principalType h := fun θ =>
  ⟨h θ, g.range_subset_principalType h ⟨θ, rfl⟩⟩

@[simp] theorem coe_toPrincipalType (h : Θ → X) (θ : Θ) : (g.toPrincipalType h θ : X) = h θ := rfl

theorem satisfied_eq_of_range_eq {h : Θ → X} {h' : Θ' → X} (e : Set.range h = Set.range h') :
    g.satisfied h = g.satisfied h' := by
  ext i; simp only [mem_satisfied, e]

/-- T-E2, last sentence. The type depends only on the image of `h`. -/
theorem principalType_eq_of_range_eq {h : Θ → X} {h' : Θ' → X}
    (e : Set.range h = Set.range h') : g.principalType h = g.principalType h' := by
  unfold principalType; rw [g.satisfied_eq_of_range_eq e]

/-- T-E2, first half. `type(h ∘ u) ⊆ type(h)`. -/
theorem principalType_comp_subset (h : Θ → X) (u : Θ' → Θ) :
    g.principalType (h ∘ u) ⊆ g.principalType h :=
  g.type_anti fun _ hi => (Set.range_comp_subset_range u h).trans hi

/-- T-E2, second half. Equality when `u` is surjective. -/
theorem principalType_comp_of_surjective (h : Θ → X) {u : Θ' → Θ} (hu : Function.Surjective u) :
    g.principalType (h ∘ u) = g.principalType h :=
  g.principalType_eq_of_range_eq (hu.range_comp h)

end Catalogue

/-- The Part E setting of an observable `σ : X → O` on sets: the core is the range of `σ`
(Part A in `Type`), `q` is the corestriction and `m` the inclusion. -/
def CoreSetting.ofObservable {X : Type u} {O : Type w} (σ : X → O) :
    CoreSetting X (Set.range σ) O where
  q := Set.rangeFactorization σ
  m := Subtype.val
  q_surjective := Set.rangeFactorization_surjective
  m_injective := Subtype.val_injective

namespace CoreSetting

variable {X : Type u} {P : Type v} {O : Type w} (C : CoreSetting X P O)

/-- The saturated observable `σ = m ∘ q`. -/
def σ : X → O := C.m ∘ C.q

@[simp] theorem σ_apply (x : X) : C.σ x = C.m (C.q x) := rfl

@[simp] theorem ofObservable_σ {X : Type u} {O : Type w} (σ : X → O) :
    (CoreSetting.ofObservable σ).σ = σ := rfl

theorem ofObservable_q_eq_iff {X : Type u} {O : Type w} (σ : X → O) (x y : X) :
    (CoreSetting.ofObservable σ).q x = (CoreSetting.ofObservable σ).q y ↔ σ x = σ y :=
  Subtype.ext_iff

/-- D-E3. `sat(K) = q⁻¹(q(K))`. -/
def sat (K : Set X) : Set X := C.q ⁻¹' (C.q '' K)

/-- D-E3. A constraint is invariant when `sat(K) = K`. -/
def Invariant (K : Set X) : Prop := C.sat K = K

/-- D-E3. A constraint that is not invariant is presentation-tagged. -/
def PresentationTagged (K : Set X) : Prop := ¬ C.Invariant K

theorem mem_sat {K : Set X} {x : X} : x ∈ C.sat K ↔ ∃ y ∈ K, C.q y = C.q x := by
  simp [sat]

theorem subset_sat (K : Set X) : K ⊆ C.sat K := Set.subset_preimage_image C.q K

theorem sat_mono {K K' : Set X} (h : K ⊆ K') : C.sat K ⊆ C.sat K' :=
  Set.preimage_mono (Set.image_mono h)

theorem image_sat (K : Set X) : C.q '' C.sat K = C.q '' K :=
  Set.image_preimage_eq _ C.q_surjective

theorem sat_sat (K : Set X) : C.sat (C.sat K) = C.sat K := by
  unfold sat; rw [Set.image_preimage_eq _ C.q_surjective]

theorem invariant_sat (K : Set X) : C.Invariant (C.sat K) := C.sat_sat K

/-- A constraint is invariant exactly when it is a union of fibres of `q`. -/
theorem invariant_iff {K : Set X} :
    C.Invariant K ↔ ∀ x y, C.q x = C.q y → x ∈ K → y ∈ K := by
  constructor
  · intro h x y hxy hx
    rw [← h]; exact (C.mem_sat).2 ⟨x, hx, hxy⟩
  · intro h
    refine Set.Subset.antisymm (fun y hy => ?_) (C.subset_sat K)
    obtain ⟨x, hx, hxy⟩ := (C.mem_sat).1 hy
    exact h x y hxy hx

theorem invariant_preimage (W : Set P) : C.Invariant (C.q ⁻¹' W) := by
  unfold Invariant sat; rw [Set.image_preimage_eq _ C.q_surjective]

/-- T-E3. `W ↦ q⁻¹(W)` is a bijection from subsets of `P` to invariant constraints, with
inverse `K ↦ q(K)`, and it preserves and reflects inclusions. -/
def invariantEquiv : Set P ≃o {K : Set X // C.Invariant K} where
  toFun W := ⟨C.q ⁻¹' W, C.invariant_preimage W⟩
  invFun K := C.q '' K.1
  left_inv W := Set.image_preimage_eq W C.q_surjective
  right_inv K := Subtype.ext K.2
  map_rel_iff' := by
    intro W W'
    constructor
    · intro h
      have h' : C.q ⁻¹' W ⊆ C.q ⁻¹' W' := h
      rw [← Set.image_preimage_eq W C.q_surjective, ← Set.image_preimage_eq W' C.q_surjective]
      exact Set.image_mono h'
    · intro h
      exact Set.preimage_mono h

@[simp] theorem invariantEquiv_apply (W : Set P) : (C.invariantEquiv W : Set X) = C.q ⁻¹' W := rfl

@[simp] theorem invariantEquiv_symm_apply (K : {K : Set X // C.Invariant K}) :
    C.invariantEquiv.symm K = C.q '' K.1 := rfl

/-- T-E3. The bijection preserves binary intersections. -/
theorem invariantEquiv_inter (W W' : Set P) :
    (C.invariantEquiv (W ∩ W') : Set X) =
      (C.invariantEquiv W : Set X) ∩ (C.invariantEquiv W' : Set X) := rfl

/-- T-E3. The bijection preserves arbitrary intersections. -/
theorem invariantEquiv_iInter {ι : Sort*} (W : ι → Set P) :
    (C.invariantEquiv (⋂ i, W i) : Set X) = ⋂ i, (C.invariantEquiv (W i) : Set X) :=
  Set.preimage_iInter

/-- T-E3. Invariant constraints are closed under intersection. -/
theorem Invariant.inter {K K' : Set X} (h : C.Invariant K) (h' : C.Invariant K') :
    C.Invariant (K ∩ K') := by
  rw [← h, ← h']; exact C.invariant_preimage (C.q '' K ∩ C.q '' K')

/-- T-E3. The inverse `K ↦ q(K)` preserves intersections of invariant constraints. -/
theorem image_inter_of_invariant {K K' : Set X} (h : C.Invariant K) (h' : C.Invariant K') :
    C.q '' (K ∩ K') = C.q '' K ∩ C.q '' K' := by
  have e : K ∩ K' = C.q ⁻¹' (C.q '' K ∩ C.q '' K') := by
    conv_lhs => rw [← h, ← h']
    rfl
  conv_lhs => rw [e]
  exact Set.image_preimage_eq _ C.q_surjective

/-- D-E4. The constraint induced by a law `L ⊆ O` on observables is `σ⁻¹(L)`. -/
def induced (L : Set O) : Set X := C.σ ⁻¹' L

theorem mem_induced {L : Set O} {x : X} : x ∈ C.induced L ↔ C.m (C.q x) ∈ L := Iff.rfl

/-- T-E4, first half. `σ⁻¹(L)` is invariant. -/
theorem invariant_induced (L : Set O) : C.Invariant (C.induced L) :=
  C.invariant_preimage (C.m ⁻¹' L)

/-- T-E4, second half. `σ⁻¹(L)` satisfies `σ(σ⁻¹(L)) ⊆ L` and contains every constraint `K`
with `σ(K) ⊆ L`: it is the largest such constraint. -/
theorem induced_isGreatest (L : Set O) :
    IsGreatest {K : Set X | C.σ '' K ⊆ L} (C.induced L) :=
  ⟨Set.image_preimage_subset C.σ L, fun _ hK => Set.image_subset_iff.1 hK⟩

/-- D-E5. `K` is sufficient for the law `L` if `K ⊆ σ⁻¹(L)`. -/
def Sufficient (K : Set X) (L : Set O) : Prop := K ⊆ C.induced L

theorem sufficient_iff {K : Set X} {L : Set O} : C.Sufficient K L ↔ C.σ '' K ⊆ L :=
  Set.image_subset_iff.symm

/-- D-E6. `K` is `ψ`-invisible in `K₀` on the conditioning set `W`. -/
def Invisible {Y : Type*} (ψ : P → Y) (K K₀ : Set X) (W : Set P) : Prop :=
  ψ '' (C.q '' K ∩ W) = ψ '' (C.q '' K₀ ∩ W)

/-- D-E6. `K` has zero exclusion in `K₀` on `W`. -/
def ZeroExclusion (K K₀ : Set X) (W : Set P) : Prop :=
  C.q '' K ∩ W = C.q '' K₀ ∩ W

/-- D-E6. Zero exclusion is invisibility for the identity probe. -/
theorem zeroExclusion_iff_invisible_id {K K₀ : Set X} {W : Set P} :
    C.ZeroExclusion K K₀ W ↔ C.Invisible (id : P → P) K K₀ W := by
  simp [ZeroExclusion, Invisible]

/-- T-E5, first sentence. Zero exclusion implies `ψ`-invisibility for every probe. -/
theorem ZeroExclusion.invisible {K K₀ : Set X} {W : Set P} (h : C.ZeroExclusion K K₀ W)
    {Y : Type*} (ψ : P → Y) : C.Invisible ψ K K₀ W := by
  unfold Invisible; rw [h]

/-- T-E5, second sentence. If `ψ' = c ∘ ψ` then `ψ`-invisibility implies `ψ'`-invisibility. -/
theorem Invisible.comp {Y Y' : Type*} {ψ : P → Y} {K K₀ : Set X} {W : Set P}
    (h : C.Invisible ψ K K₀ W) (c : Y → Y') : C.Invisible (c ∘ ψ) K K₀ W := by
  unfold Invisible at h ⊢
  rw [Set.image_comp, Set.image_comp, h]

/-- T-E6. `K` has zero exclusion in `σ⁻¹(L)` on `W = P` if and only if `sat(K) = σ⁻¹(L)`. -/
theorem zeroExclusion_induced_iff (K : Set X) (L : Set O) :
    C.ZeroExclusion K (C.induced L) Set.univ ↔ C.sat K = C.induced L := by
  unfold ZeroExclusion
  rw [Set.inter_univ, Set.inter_univ]
  constructor
  · intro h
    unfold sat; rw [h]
    exact C.invariant_induced L
  · intro h
    rw [← h, C.image_sat]

/-- T-E6, the reading: under zero exclusion every law-compatible element of the core has a
representative in `K`. -/
theorem ZeroExclusion.exists_representative {K : Set X} {L : Set O}
    (h : C.ZeroExclusion K (C.induced L) Set.univ) {p : P} (hp : C.m p ∈ L) :
    ∃ x ∈ K, C.q x = p := by
  obtain ⟨y, rfl⟩ := C.q_surjective p
  have hy : C.q y ∈ C.q '' C.induced L ∩ Set.univ := ⟨⟨y, hp, rfl⟩, trivial⟩
  rw [← h] at hy
  exact hy.1

end CoreSetting

end TypedCore
