module
public import TypedCore.CPC.Recovery
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-! Operator image and comparison. Naturality is written on generating arrows,
which cover every element of the presheaf at every source. -/
@[expose] public section
open CategoryTheory Set Function
namespace TypedCore.CPC.Operator
universe u
variable {C : Type u} [SmallCategory C] {P Q R : C}
  {I : C → Type u} [∀ X, AddCommGroup (I X)] [∀ X, Module ℝ (I X)]
  (pb : ∀ {X Y : C}, (X ⟶ Y) → I Y →ₗ[ℝ] I X)
  {T U : Type u} [AddCommGroup T] [Module ℝ T] [AddCommGroup U] [Module ℝ U]
  (p : T →ₗ[ℝ] I P) (q : U →ₗ[ℝ] I Q)

def pull {X : C} (f : X ⟶ P) := (pb f).comp p
abbrev K (X : C) := range (fun f : X ⟶ P => pull @pb p f)
def gen {X : C} (f : X ⟶ P) : K @pb p X := ⟨_,f,rfl⟩

/-- Image factorization into any presheaf, on generators. -/
theorem factor {E : C → Type u} (res : ∀ {X Y : C}, (X ⟶ Y) → E Y → E X)
    (ψ : ∀ X : C, (X ⟶ P) → E X)
    (nat : ∀ {X Y} (a : X ⟶ Y) (f : Y ⟶ P), res a (ψ Y f) = ψ X (a ≫ f)) :
    (∃! F : ∀ X, K @pb p X → E X,
      (∀ X f, F X (gen @pb p f) = ψ X f) ∧
      ∀ {X Y} (a : X ⟶ Y) (f : Y ⟶ P),
        res a (F Y (gen @pb p f)) = F X (gen @pb p (a ≫ f))) ↔
    ∀ X (f g : X ⟶ P), pull @pb p f = pull @pb p g → ψ X f = ψ X g := by
  constructor
  · rintro ⟨F,⟨h,_⟩,_⟩ X f g e
    exact (h X f).symm.trans ((congrArg (F X) (Subtype.ext e)).trans (h X g))
  · intro h
    have ex (X : C) : ∃ F : K @pb p X → E X, ∀ f, F (gen @pb p f) = ψ X f :=
      (descend (q := fun f : X ⟶ P => gen @pb p f) (hit_onto _) (ψ X)
        fun f g e => h X f g (congrArg Subtype.val e)).exists
    choose F hf using ex
    refine ⟨F,⟨hf,fun a f => by rw [hf,hf,nat]⟩,?_⟩
    rintro G ⟨hg,_⟩
    funext X x
    obtain ⟨_,f,rfl⟩ := x
    exact (hg X f).trans (hf X f).symm

theorem least (W : ∀ X, Set (T →ₗ[ℝ] I X)) (hp : p ∈ W P)
    (stable : ∀ {X Y} (a : X ⟶ Y) w, w ∈ W Y → (pb a).comp w ∈ W X)
    (X : C) : K @pb p X ⊆ W X := by
  rintro _ ⟨f,rfl⟩
  exact stable f p hp

def Natural (F : ∀ X, K @pb p X → K @pb q X) :=
  ∀ {X Y} (a : X ⟶ Y) (f : Y ⟶ P),
    (F X (gen @pb p (a ≫ f))).val = (pb a).comp (F Y (gen @pb p f)).val

def Realized (ρ : LinearMap.range q →ₗ[ℝ] LinearMap.range p) :=
  ∃ g : P ⟶ Q, ∀ v, (ρ v).val = pb g v.val

def Acts (ρ : LinearMap.range q →ₗ[ℝ] LinearMap.range p)
    (F : ∀ X, K @pb p X → K @pb q X) :=
  ∀ X (f : X ⟶ P) u, (F X (gen @pb p f)).val u = pb f (ρ (q.rangeRestrict u)).val

variable (one : ∀ X x, pb (𝟙 X) x = x)
  (comp : ∀ {X Y Z} (a : X ⟶ Y) (b : Y ⟶ Z) x, pb (a ≫ b) x = pb a (pb b x))

/- The comparison between two image factorizations commutes with
restriction on every element, including those with several lifts. -/
include comp in
theorem image_natural {E : C → Type u} (res : ∀ {X Y : C}, (X ⟶ Y) → E Y → E X)
    (e : ∀ X : C, (X ⟶ P) → E X) (onto : ∀ X, Surjective (e X))
    (inc : ∀ X, E X → (T →ₗ[ℝ] I X)) (inj : ∀ X, Injective (inc X))
    (fac : ∀ X f, inc X (e X f) = pull @pb p f)
    (nat : ∀ {X Y} (a : X ⟶ Y) (f : Y ⟶ P), res a (e Y f) = e X (a ≫ f)) :
    ∃! v : ∀ X, E X ≃ K @pb p X,
      (∀ X f, v X (e X f) = gen @pb p f) ∧
      (∀ X y, (v X y).val = inc X y) ∧
      ∀ X Y (a : X ⟶ Y) y, (v X (res a y)).val = (pb a).comp (v Y y).val := by
  have h (X : C) := image_unique (fun f : X ⟶ P => pull @pb p f)
    (e X) (onto X) (inc X) (inj X) (fac X)
  choose v hv using fun X => (h X).exists
  refine ⟨v,⟨fun X => (hv X).1,fun X => (hv X).2,?_⟩,?_⟩
  · intro X Y a y
    obtain ⟨f,rfl⟩ := onto Y y
    rw [nat,(hv X).1,(hv Y).1]
    exact LinearMap.ext fun t => comp a f (p t)
  · rintro w ⟨hw,hi,_⟩
    exact funext fun X => (h X).unique ⟨hw X,hi X⟩ (hv X)

include one in
theorem classify (star : C) (i : ℝ →ₗ[ℝ] I star) (hi : Injective i)
    (probes : ∀ l : Module.Dual ℝ (I P), ∃ a : star ⟶ P, ∀ x, pb a x = i (l x))
    (F : ∀ X, K @pb p X → K @pb q X) (hf : Natural @pb p q F) :
    ∃! ρ, Realized @pb p q ρ ∧ Acts @pb p q ρ F := by
  obtain ⟨g,hg⟩ := (F P (gen @pb p (𝟙 P))).property
  have formula {X} (f : X ⟶ P) (u : U) :
      (F X (gen @pb p f)).val u = pb f (pb g (q u)) := by
    have h := hf f (𝟙 P)
    rw [Category.comp_id, ← hg] at h
    rw [h]
    rfl
  have cl (v : LinearMap.range q) : pb g v.val ∈ LinearMap.range p := by
    obtain ⟨_,u,rfl⟩ := v
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro l hl
    obtain ⟨a,ha⟩ := probes l
    obtain ⟨z,hz⟩ := probes 0
    have eq : gen @pb p a = gen @pb p z := by
      apply Subtype.ext
      apply LinearMap.ext
      intro t
      change pb a (p t) = pb z (p t)
      rw [ha,hz, (Submodule.mem_dualAnnihilator _).mp hl (p t) ⟨t,rfl⟩]
      rfl
    have e := formula a u
    rw [eq, formula z, ha, hz] at e
    exact hi e.symm
  let ρ := ((pb g).comp (LinearMap.range q).subtype).codRestrict (LinearMap.range p) cl
  refine ⟨ρ,⟨⟨g,fun _ => rfl⟩, fun _ f u => formula f u⟩, ?_⟩
  rintro σ ⟨_,hσ⟩
  apply LinearMap.ext
  rintro ⟨_,u,rfl⟩
  apply Subtype.ext
  have e := (hσ P (𝟙 P) u).symm.trans (formula (𝟙 P) u)
  rw [one,one] at e
  exact e

include comp in
theorem induce (ρ : LinearMap.range q →ₗ[ℝ] LinearMap.range p)
    (hr : Realized @pb p q ρ) : ∃! F, Natural @pb p q F ∧ Acts @pb p q ρ F := by
  obtain ⟨g,hg⟩ := hr
  have ex (X : C) : ∃ F : K @pb p X → K @pb q X,
      ∀ f, F (gen @pb p f) = gen @pb q (f ≫ g) := by
    refine (descend (q := fun f : X ⟶ P => gen @pb p f) (hit_onto _)
      (fun f => gen @pb q (f ≫ g)) ?_).exists
    intro f h e
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change pb (f ≫ g) (q u) = pb (h ≫ g) (q u)
    rw [comp,comp]
    obtain ⟨t,ht⟩ := (ρ (q.rangeRestrict u)).property
    have et : p t = pb g (q u) := ht.trans (hg _)
    rw [← et]
    exact LinearMap.congr_fun (congrArg Subtype.val e) t
  choose F hf using ex
  have act : Acts @pb p q ρ F := by
    intro X f u
    rw [hf,hg]
    exact comp f g _
  refine ⟨F,⟨?_,act⟩,?_⟩
  · intro X Y a f
    apply LinearMap.ext
    intro u
    rw [act,LinearMap.comp_apply,act,comp]
  · rintro G ⟨_,h⟩
    funext X v
    obtain ⟨_,f,rfl⟩ := v
    exact Subtype.ext (LinearMap.ext fun u => (h X f u).trans (act X f u).symm)

include one comp in
theorem test_map (l : U →ₗ[ℝ] T) :
    (∃! F : ∀ X, K @pb p X → K @pb q X,
      Natural @pb p q F ∧ ∀ X w, (F X w).val = w.val.comp l) ↔
    ∃ g : P ⟶ Q, pull @pb q g = p.comp l := by
  constructor
  · rintro ⟨F,⟨_,h⟩,_⟩
    obtain ⟨g,hg⟩ := (F P (gen @pb p (𝟙 P))).property
    refine ⟨g,hg.trans ((h _ _).trans ?_)⟩
    exact LinearMap.ext fun u => one P _
  · rintro ⟨g,hg⟩
    have mem (X) (w : K @pb p X) : w.val.comp l ∈ K @pb q X := by
      obtain ⟨_,f,rfl⟩ := w
      refine ⟨f ≫ g,LinearMap.ext fun u => ?_⟩
      change pb (f ≫ g) (q u) = pb f (p (l u))
      rw [comp]
      exact congrArg (pb f) (LinearMap.congr_fun hg u)
    refine ⟨fun X w => ⟨_,mem X w⟩,⟨?_,fun _ _ => rfl⟩,?_⟩
    · exact fun a f => LinearMap.ext fun u => comp a f _
    · rintro G ⟨_,h⟩
      exact funext fun X => funext fun w => Subtype.ext (h X w)

/-- Corollary 3. The subspace sum is an indexed supremum. -/
def block (V : ∀ X, Submodule ℝ (I X)) (X : C) :=
  ⨆ (Y : C) (g : X ⟶ Y), (V Y).map (pb g)

include one comp in
theorem smallest_block (V : ∀ X, Submodule ℝ (I X)) :
    (∀ X, V X ≤ block @pb V X) ∧
    (∀ X Y (a : X ⟶ Y), (block @pb V Y).map (pb a) ≤ block @pb V X) ∧
    ∀ W : ∀ X, Submodule ℝ (I X), (∀ X, V X ≤ W X) →
      (∀ X Y (a : X ⟶ Y), (W Y).map (pb a) ≤ W X) → ∀ X, block @pb V X ≤ W X := by
  have inc (X Y) (g : X ⟶ Y) : (V Y).map (pb g) ≤ block @pb V X :=
    le_iSup_of_le Y (le_iSup_of_le g le_rfl)
  refine ⟨fun X x hx => inc X X (𝟙 X) ⟨x,hx,one X x⟩,?_,?_⟩
  · intro X Y a
    unfold block
    simp only [Submodule.map_iSup, iSup_le_iff]
    intro Z b
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact inc X Z (a ≫ b) ⟨x,hx,comp a b x⟩
  · intro W hw hs X
    exact iSup_le fun Y => iSup_le fun a => (Submodule.map_mono (hw Y)).trans (hs X Y a)

/- Restricting a composite agrees with composing the two restrictions. -/
include comp in
theorem compose {W : Type u} [AddCommGroup W] [Module ℝ W] (r : W →ₗ[ℝ] I R)
    (ρ : LinearMap.range q →ₗ[ℝ] LinearMap.range p)
    (σ : LinearMap.range r →ₗ[ℝ] LinearMap.range q)
    (hr : Realized @pb p q ρ) (hs : Realized @pb q r σ) :
    Realized @pb p r (ρ.comp σ) := by
  obtain ⟨g,hg⟩ := hr
  obtain ⟨h,hh⟩ := hs
  exact ⟨g ≫ h,fun v => by rw [LinearMap.comp_apply,hg,hh,comp]⟩

/- Composition of the natural actions corresponds to composition of
the realized restrictions in the opposite order. -/
include comp in
theorem compose_actions {W : Type u} [AddCommGroup W] [Module ℝ W] (r : W →ₗ[ℝ] I R)
    (ρ : LinearMap.range q →ₗ[ℝ] LinearMap.range p)
    (σ : LinearMap.range r →ₗ[ℝ] LinearMap.range q)
    (hr : Realized @pb p q ρ) (hs : Realized @pb q r σ)
    (F : ∀ X, K @pb p X → K @pb q X) (G : ∀ X, K @pb q X → K @pb r X)
    (hf : Acts @pb p q ρ F) (hg : Acts @pb q r σ G) :
    Realized @pb p r (ρ.comp σ) ∧ Natural @pb p r (fun X => G X ∘ F X) ∧
    Acts @pb p r (ρ.comp σ) (fun X => G X ∘ F X) := by
  refine ⟨compose @pb p q @comp r ρ σ hr hs,?_⟩
  obtain ⟨g,h⟩ := hr
  have act : Acts @pb p r (ρ.comp σ) (fun X => G X ∘ F X) := by
    intro X f w
    have e : F X (gen @pb p f) = gen @pb q (f ≫ g) := by
      apply Subtype.ext
      apply LinearMap.ext
      intro u
      rw [hf,h]
      exact (comp f g (q u)).symm
    simp only [comp_apply,e,LinearMap.comp_apply,h]
    exact (hg X (f ≫ g) w).trans (comp f g _)
  refine ⟨?_,act⟩
  intro X Y a f
  apply LinearMap.ext
  intro w
  rw [act,LinearMap.comp_apply (pb a),act,comp]

/-- The natural Yoneda action, including recognition of inverses. -/
theorem yoneda (F : ∀ X : C, (X ⟶ P) → (X ⟶ P)) :
    (∀ X Y (a : X ⟶ Y) (g : Y ⟶ P), F X (a ≫ g) = a ≫ F Y g) ↔
      ∃! t : P ⟶ P, ∀ X g, F X g = g ≫ t := by
  constructor
  · intro h
    refine ⟨F P (𝟙 P),fun X g => ?_,fun t ht => ?_⟩
    · simpa using h X P g (𝟙 P)
    · simpa using (ht P (𝟙 P)).symm
  · rintro ⟨t,h,_⟩ X Y a g
    rw [h,h,Category.assoc]

theorem yoneda_inverse (g h : P ⟶ P) :
    (∀ X (f : X ⟶ P), (f ≫ g) ≫ h = f) ↔ g ≫ h = 𝟙 P := by
  exact ⟨fun w => by simpa using w P (𝟙 P),fun w X f => by rw [Category.assoc,w,Category.comp_id]⟩

end TypedCore.CPC.Operator
