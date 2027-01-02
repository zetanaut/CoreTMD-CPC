/-
SPEC Part A: observable objects and cores in a regular category.

Every declaration that carries a SPEC ID says so in its docstring.

D-A1 is mathlib's `CategoryTheory.Regular`: finite limits, coequalizers of kernel pairs, and
regular epimorphisms stable under base change. An observable object (D-A2) is a morphism
`σ : A ⟶ O`; its observable kernel is mathlib's `pullback σ σ` with its two projections.
-/
import Mathlib.CategoryTheory.RegularCategory.Basic
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

namespace TypedCore

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Regular C]

section Core

variable {A O : C} (σ : A ⟶ O)

/-- D-A4. `Core(A, σ) = Im σ`, the object of the regular-epi/mono factorization of `σ`. -/
noncomputable def core : C := (Regular.strongEpiMonoFactorisation σ).I

/-- D-A2, D-A4. The quotient map `e_σ : A ⟶ Im σ`. -/
noncomputable def coreE : A ⟶ core σ := (Regular.strongEpiMonoFactorisation σ).e

/-- D-A2, D-A4. The descended observable `m_σ : Im σ ⟶ O`. -/
noncomputable def coreM : core σ ⟶ O := (Regular.strongEpiMonoFactorisation σ).m

/-- D-A2. `m_σ` is a monomorphism. -/
instance coreM_mono : Mono (coreM σ) := (Regular.strongEpiMonoFactorisation σ).m_mono

/-- D-A2. `e_σ` is a regular epimorphism. -/
instance coreE_isRegularEpi : IsRegularEpi (coreE σ) :=
  inferInstanceAs (IsRegularEpi (Regular.strongEpiMonoFactorisation σ).e)

/-- D-A2. `σ = m_σ ∘ e_σ`. -/
@[reassoc (attr := simp)]
theorem coreE_coreM : coreE σ ≫ coreM σ = σ := (Regular.strongEpiMonoFactorisation σ).fac

/-- `e_σ` coequalizes the observable kernel. -/
@[reassoc]
theorem kernel_coreE : pullback.fst σ σ ≫ coreE σ = pullback.snd σ σ ≫ coreE σ := by
  rw [← cancel_mono (coreM σ)]
  simp [pullback.condition]

/-- A pair of maps that `σ` identifies is identified by `e_σ`. -/
theorem comp_coreE_eq {Z : C} {x y : Z ⟶ A} (h : x ≫ σ = y ≫ σ) :
    x ≫ coreE σ = y ≫ coreE σ := by
  rw [← cancel_mono (coreM σ)]
  simpa using h

/-- A map out of `A` that coequalizes the observable kernel coequalizes every pair of maps
that `σ` identifies. -/
theorem comp_eq_of_kernel {Z W : C} {k : A ⟶ W}
    (hk : pullback.fst σ σ ≫ k = pullback.snd σ σ ≫ k) {x y : Z ⟶ A} (h : x ≫ σ = y ≫ σ) :
    x ≫ k = y ≫ k := by
  calc x ≫ k = (pullback.lift x y h ≫ pullback.fst σ σ) ≫ k := by rw [pullback.lift_fst]
    _ = (pullback.lift x y h ≫ pullback.snd σ σ) ≫ k := by
      rw [Category.assoc, hk, Category.assoc]
    _ = y ≫ k := by rw [pullback.lift_snd]

omit [Regular C] in
/-- The defining pair of a regular epimorphism `q` is identified by any map that factors
through `q`. -/
theorem regularEpi_w_comp {Q : C} (q : A ⟶ Q) [IsRegularEpi q] (bar : Q ⟶ O)
    (fac : q ≫ bar = σ) : IsRegularEpi.left q ≫ σ = IsRegularEpi.right q ≫ σ := by
  subst fac
  rw [← Category.assoc, IsRegularEpi.w, Category.assoc]

/-- The universal property of `e_σ` as the coequalizer of the observable kernel: descent of a
map that coequalizes the kernel. -/
noncomputable def coreDesc {W : C} (k : A ⟶ W)
    (hk : pullback.fst σ σ ≫ k = pullback.snd σ σ ≫ k) : core σ ⟶ W :=
  IsRegularEpi.desc (coreE σ) k
    (comp_eq_of_kernel σ hk (regularEpi_w_comp σ (coreE σ) (coreM σ) (coreE_coreM σ)))

@[reassoc (attr := simp)]
theorem coreE_coreDesc {W : C} (k : A ⟶ W)
    (hk : pullback.fst σ σ ≫ k = pullback.snd σ σ ≫ k) : coreE σ ≫ coreDesc σ k hk = k :=
  IsRegularEpi.fac (coreE σ) k _

/-- Maps out of the core are determined by their composite with `e_σ`. -/
theorem core_hom_ext {W : C} {f g : core σ ⟶ W} (h : coreE σ ≫ f = coreE σ ≫ g) : f = g :=
  (cancel_epi (coreE σ)).1 h

/-- D-A2. `e_σ` is the coequalizer of the observable kernel `K_σ ⇉ A`. -/
noncomputable def coreIsCoequalizer : IsColimit (Cofork.ofπ (coreE σ) (kernel_coreE σ)) :=
  Cofork.IsColimit.mk _ (fun s => coreDesc σ s.π s.condition)
    (fun s => coreE_coreDesc σ s.π s.condition)
    (fun s m hm => core_hom_ext σ (by rw [coreE_coreDesc]; exact hm))

end Core

/-! ### D-A3, T-A1: lossless quotients and terminality -/

/-- D-A3. A lossless quotient of `(A, σ)`: a regular epimorphism `q : A ⟶ Q` and a map
`bar : Q ⟶ O` with `q ≫ bar = σ`. -/
structure LosslessQuotient {A O : C} (σ : A ⟶ O) where
  /-- the quotient object -/
  Q : C
  /-- the quotient map -/
  q : A ⟶ Q
  /-- the descended observable -/
  bar : Q ⟶ O
  regular : IsRegularEpi q
  fac : q ≫ bar = σ

attribute [instance] LosslessQuotient.regular
attribute [reassoc (attr := simp)] LosslessQuotient.fac

namespace LosslessQuotient

variable {A O : C} {σ : A ⟶ O}

/-- D-A3. A morphism of lossless quotients. -/
@[ext]
structure Hom (L L' : LosslessQuotient σ) where
  /-- the underlying map -/
  hom : L.Q ⟶ L'.Q
  w : L.q ≫ hom = L'.q
  w' : hom ≫ L'.bar = L.bar

attribute [reassoc (attr := simp)] Hom.w Hom.w'

/-- D-A3. Lossless quotients of `(A, σ)` form a category. -/
instance : Category (LosslessQuotient σ) where
  Hom := Hom
  id L := ⟨𝟙 L.Q, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp, by simp⟩

omit [Regular C] in
@[simp] theorem id_hom (L : LosslessQuotient σ) : Hom.hom (𝟙 L) = 𝟙 L.Q := rfl

omit [Regular C] in
@[simp] theorem comp_hom {L L' L'' : LosslessQuotient σ} (f : L ⟶ L') (g : L' ⟶ L'') :
    Hom.hom (f ≫ g) = Hom.hom f ≫ Hom.hom g := rfl

end LosslessQuotient

section Terminal

variable {A O : C} (σ : A ⟶ O)

/-- D-A4. The core as a lossless quotient. -/
noncomputable def coreQuotient : LosslessQuotient σ where
  Q := core σ
  q := coreE σ
  bar := coreM σ
  regular := inferInstance
  fac := coreE_coreM σ

/-- The comparison map from a lossless quotient to the core. -/
noncomputable def toCoreOfLossless (L : LosslessQuotient σ) : L.Q ⟶ core σ :=
  IsRegularEpi.desc L.q (coreE σ) (comp_coreE_eq σ (regularEpi_w_comp σ L.q L.bar L.fac))

@[reassoc (attr := simp)]
theorem q_toCoreOfLossless (L : LosslessQuotient σ) : L.q ≫ toCoreOfLossless σ L = coreE σ :=
  IsRegularEpi.fac L.q (coreE σ) _

/-- T-A1 (terminality), second clause. Any `h` with `q ≫ h = e_σ` satisfies
`h ≫ m_σ = bar`. -/
theorem lossless_compat (L : LosslessQuotient σ) (h : L.Q ⟶ core σ) (hh : L.q ≫ h = coreE σ) :
    h ≫ coreM σ = L.bar := by
  rw [← cancel_epi L.q, ← Category.assoc, hh, coreE_coreM, L.fac]

/-- T-A1 (terminality), first clause. For every lossless quotient `(q, bar)` there is exactly
one `h : Q ⟶ Im σ` with `q ≫ h = e_σ`. -/
theorem core_terminal (L : LosslessQuotient σ) : ∃! h : L.Q ⟶ core σ, L.q ≫ h = coreE σ :=
  ⟨toCoreOfLossless σ L, q_toCoreOfLossless σ L, fun _ hh =>
    (cancel_epi L.q).1 (hh.trans (q_toCoreOfLossless σ L).symm)⟩

/-- T-A1 in categorical form: the core is a terminal object of the category of lossless
quotients of `(A, σ)`. -/
noncomputable def coreQuotientIsTerminal : IsTerminal (coreQuotient σ) :=
  IsTerminal.ofUniqueHom
    (fun L => ⟨toCoreOfLossless σ L, q_toCoreOfLossless σ L,
      lossless_compat σ L _ (q_toCoreOfLossless σ L)⟩)
    (fun L f => LosslessQuotient.Hom.ext
      ((cancel_epi L.q).1 (f.w.trans (q_toCoreOfLossless σ L).symm)))

/-- T-A2 (no further lossless quotient). If `e : Im σ ⟶ Z` is a regular epimorphism and
`ζ : Z ⟶ O` satisfies `e ≫ ζ = m_σ`, then `e` is an isomorphism. -/
theorem core_no_further_quotient {Z : C} (e : core σ ⟶ Z) [IsRegularEpi e] (ζ : Z ⟶ O)
    (h : e ≫ ζ = coreM σ) : IsIso e := by
  have : Mono e := mono_of_mono_fac h
  exact isIso_of_regularEpi_of_mono e (IsRegularEpi.getStruct e)

/-- T-A3 (idempotence). The quotient map of the core of `(Im σ, m_σ)` is an isomorphism. -/
instance coreE_coreM_isIso : IsIso (coreE (coreM σ)) :=
  core_no_further_quotient σ (coreE (coreM σ)) (coreM (coreM σ)) (coreE_coreM (coreM σ))

/-- T-A3 (idempotence). `Core(Im σ, m_σ) ≅ Im σ`. -/
noncomputable def coreCoreIso : core (coreM σ) ≅ core σ := (asIso (coreE (coreM σ))).symm

end Terminal

/-! ### T-A4: functoriality -/

section Functoriality

variable {A O A' O' A'' O'' : C} {σ : A ⟶ O} {σ' : A' ⟶ O'} {σ'' : A'' ⟶ O''}

/-- T-A4. The map induced on cores by a commuting square `σ ≫ g = f ≫ σ'`. -/
noncomputable def coreMap (f : A ⟶ A') (g : O ⟶ O') (w : σ ≫ g = f ≫ σ') : core σ ⟶ core σ' :=
  coreDesc σ (f ≫ coreE σ') (by
    rw [← cancel_mono (coreM σ')]
    simp only [Category.assoc, coreE_coreM, ← w]
    rw [← Category.assoc, pullback.condition, Category.assoc])

/-- T-A4. `e_σ ≫ f̄ = f ≫ e_σ'`. -/
@[reassoc (attr := simp)]
theorem coreE_coreMap (f : A ⟶ A') (g : O ⟶ O') (w : σ ≫ g = f ≫ σ') :
    coreE σ ≫ coreMap f g w = f ≫ coreE σ' :=
  coreE_coreDesc σ _ _

/-- T-A4. `f̄` is the only map with `e_σ ≫ f̄ = f ≫ e_σ'`. -/
theorem coreMap_unique (f : A ⟶ A') (g : O ⟶ O') (w : σ ≫ g = f ≫ σ') (k : core σ ⟶ core σ')
    (hk : coreE σ ≫ k = f ≫ coreE σ') : k = coreMap f g w :=
  core_hom_ext σ (hk.trans (coreE_coreMap f g w).symm)

/-- T-A4. `f̄ ≫ m_σ' = m_σ ≫ g`. -/
@[reassoc (attr := simp)]
theorem coreMap_coreM (f : A ⟶ A') (g : O ⟶ O') (w : σ ≫ g = f ≫ σ') :
    coreMap f g w ≫ coreM σ' = coreM σ ≫ g := by
  apply core_hom_ext σ
  simp [w]

/-- T-A4. Identities are respected. -/
@[simp]
theorem coreMap_id (σ : A ⟶ O) : coreMap (σ := σ) (σ' := σ) (𝟙 A) (𝟙 O) (by simp) = 𝟙 (core σ) :=
  (coreMap_unique (𝟙 A) (𝟙 O) (by simp) (𝟙 (core σ)) (by simp)).symm

/-- T-A4. Composition is respected. -/
theorem coreMap_comp (f : A ⟶ A') (g : O ⟶ O') (w : σ ≫ g = f ≫ σ') (f' : A' ⟶ A'')
    (g' : O' ⟶ O'') (w' : σ' ≫ g' = f' ≫ σ'') :
    coreMap (f ≫ f') (g ≫ g') (by rw [← Category.assoc, w, Category.assoc, w', Category.assoc]) =
      coreMap f g w ≫ coreMap f' g' w' :=
  (coreMap_unique _ _ _ _ (by simp)).symm

/-- T-A4 packaged: the core is a functor on the arrow category. -/
noncomputable def coreFunctor : Arrow C ⥤ C where
  obj σ := core σ.hom
  map sq := coreMap sq.left sq.right sq.w.symm
  map_id σ := coreMap_id σ.hom
  map_comp sq sq' := coreMap_comp sq.left sq.right sq.w.symm sq'.left sq'.right sq'.w.symm

end Functoriality

/-! ### T-A5: refinement -/

section Refinement

variable {A O O' : C} (σ : A ⟶ O) (σ' : A ⟶ O') (r : O' ⟶ O)

omit [Regular C] in
/-- T-A5, first claim, on generalized elements: a pair identified by the finer observable
is identified by the coarser one. -/
theorem kernel_le_of_refines (h : σ' ≫ r = σ) {Z : C} {x y : Z ⟶ A} (hxy : x ≫ σ' = y ≫ σ') :
    x ≫ σ = y ≫ σ := by
  rw [← h, ← Category.assoc, hxy, Category.assoc]

/-- T-A5. The comparison map `c : Im σ' ⟶ Im σ` for a finer observable `σ'`. -/
noncomputable def coreRefine (h : σ' ≫ r = σ) : core σ' ⟶ core σ :=
  coreMap (𝟙 A) r (by simp [h])

/-- T-A5. `e_σ' ≫ c = e_σ`. -/
@[reassoc (attr := simp)]
theorem coreE_coreRefine (h : σ' ≫ r = σ) : coreE σ' ≫ coreRefine σ σ' r h = coreE σ := by
  simp [coreRefine]

/-- T-A5. `c` is the only map with `e_σ' ≫ c = e_σ`. -/
theorem coreRefine_unique (h : σ' ≫ r = σ) (k : core σ' ⟶ core σ) (hk : coreE σ' ≫ k = coreE σ) :
    k = coreRefine σ σ' r h :=
  core_hom_ext σ' (hk.trans (coreE_coreRefine σ σ' r h).symm)

/-- T-A5. The comparison map is a regular epimorphism: adding observables can only make the
core finer. -/
instance coreRefine_isRegularEpi (h : σ' ≫ r = σ) : IsRegularEpi (coreRefine σ σ' r h) := by
  have : StrongEpi (coreE σ' ≫ coreRefine σ σ' r h) := by
    rw [coreE_coreRefine]; infer_instance
  have : StrongEpi (coreRefine σ σ' r h) := strongEpi_of_strongEpi (coreE σ') _
  infer_instance

end Refinement

/-! ### Observable kernels as subobjects of `A ⨯ A`; T-A5 (first claim) and T-A6 -/

section KernelSubobject

variable {A O O' : C} (σ : A ⟶ O)

instance kernelPair_lift_mono : Mono (prod.lift (pullback.fst σ σ) (pullback.snd σ σ)) :=
  ⟨fun a b h => pullback.hom_ext
    (by simpa using congrArg (fun k => k ≫ prod.fst) h)
    (by simpa using congrArg (fun k => k ≫ prod.snd) h)⟩

/-- D-A2. The observable kernel `K_σ` as a subobject of `A ⨯ A`. -/
noncomputable def kernelSub : Subobject (A ⨯ A) :=
  Subobject.mk (prod.lift (pullback.fst σ σ) (pullback.snd σ σ))

/-- A map into `A ⨯ A` factors through `K_σ` exactly when its two components are identified
by `σ`. -/
theorem kernelSub_factors_iff {Z : C} (f : Z ⟶ A ⨯ A) :
    (kernelSub σ).Factors f ↔ f ≫ prod.fst ≫ σ = f ≫ prod.snd ≫ σ := by
  constructor
  · rintro ⟨k, hk⟩
    let k' : Z ⟶ pullback σ σ := k
    have hk' : k' ≫ prod.lift (pullback.fst σ σ) (pullback.snd σ σ) = f := hk
    have h₁ : f ≫ prod.fst = k' ≫ pullback.fst σ σ := by
      rw [← hk', Category.assoc, prod.lift_fst]
    have h₂ : f ≫ prod.snd = k' ≫ pullback.snd σ σ := by
      rw [← hk', Category.assoc, prod.lift_snd]
    rw [← Category.assoc, h₁, ← Category.assoc f, h₂, Category.assoc, Category.assoc,
      pullback.condition]
  · intro h
    refine ⟨pullback.lift (f ≫ prod.fst) (f ≫ prod.snd) (by simpa using h), ?_⟩
    apply Limits.prod.hom_ext <;> simp

/-- Inclusion of observable kernels, in terms of generalized elements. -/
theorem kernelSub_le_iff (τ : A ⟶ O') :
    kernelSub σ ≤ kernelSub τ ↔ ∀ (Z : C) (x y : Z ⟶ A), x ≫ σ = y ≫ σ → x ≫ τ = y ≫ τ := by
  constructor
  · intro h Z x y hxy
    have h₁ : (kernelSub σ).Factors (prod.lift x y) :=
      (kernelSub_factors_iff σ _).2 (by simpa using hxy)
    simpa using (kernelSub_factors_iff τ _).1 (Subobject.factors_of_le _ h h₁)
  · intro h
    refine Subobject.le_of_factors ((kernelSub_factors_iff τ _).2 ?_)
    have h₁ := (kernelSub_factors_iff σ _).1 (Subobject.factors_self (kernelSub σ))
    simpa using h _ ((kernelSub σ).arrow ≫ prod.fst) ((kernelSub σ).arrow ≫ prod.snd)
      (by simpa using h₁)

/-- T-A5, first claim. If `σ'` is finer than `σ` then `K_σ' ≤ K_σ`. -/
theorem kernelSub_le_of_refines (σ' : A ⟶ O') (r : O' ⟶ O) (h : σ' ≫ r = σ) :
    kernelSub σ' ≤ kernelSub σ :=
  (kernelSub_le_iff σ' σ).2 fun _ _ _ hxy => kernel_le_of_refines σ σ' r h hxy

/-- T-A6 on generalized elements: the joint observable identifies a pair exactly when every
component does. -/
theorem pi_lift_kernel_iff {I : Type*} [Finite I] (Os : I → C) (σs : ∀ i, A ⟶ Os i) {Z : C}
    (x y : Z ⟶ A) : x ≫ Pi.lift σs = y ≫ Pi.lift σs ↔ ∀ i, x ≫ σs i = y ≫ σs i := by
  constructor
  · intro h i
    simpa using congrArg (fun k => k ≫ Pi.π Os i) h
  · intro h
    exact Pi.hom_ext _ _ fun i => by simpa using h i

/-- T-A6 (joint observables). For a finite family `σ_i : A ⟶ O_i` with joint map
`σ = ⟨σ_i⟩ : A ⟶ ∏ O_i`, one has `K_σ = ⋂_i K_{σ_i}` as subobjects of `A ⨯ A`. -/
theorem kernelSub_pi_lift {I : Type*} [Fintype I] (Os : I → C) (σs : ∀ i, A ⟶ Os i) :
    kernelSub (Pi.lift σs) = Finset.univ.inf fun i => kernelSub (σs i) := by
  apply le_antisymm
  · refine Finset.le_inf fun i _ => (kernelSub_le_iff _ _).2 fun Z x y h => ?_
    exact (pi_lift_kernel_iff Os σs x y).1 h i
  · refine Subobject.le_of_factors ((kernelSub_factors_iff _ _).2 ?_)
    refine Pi.hom_ext _ _ fun i => ?_
    have := (kernelSub_factors_iff (σs i) _).1
      (Subobject.finset_inf_arrow_factors Finset.univ (fun i => kernelSub (σs i)) i
        (Finset.mem_univ i))
    simpa using this

end KernelSubobject

end TypedCore
