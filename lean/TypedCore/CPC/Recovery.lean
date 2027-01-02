module
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Logic.Function.Basic

/-! Joint domains and exact recovery in the CPC article. Subtypes stand for
admissible domains, including empty ones. A rule is defined only on the image. -/
@[expose] public section
namespace TypedCore.CPC
open Set Function
variable {A B C D E : Type*}

/-- A surjection determines its descent uniquely. -/
theorem descend {q : A → B} (hq : Surjective q) (p : A → C)
    (h : ∀ x y, q x = q y → p x = p y) :
    ∃! f : B → C, ∀ x, f (q x) = p x := by
  choose s hs using hq
  refine ⟨fun y => p (s y), fun x => h _ _ (hs _), ?_⟩
  intro g hg
  funext y
  exact (congrArg g (hs y)).symm.trans (hg _)

def hit (f : A → B) (a : A) : range f := ⟨f a, a, rfl⟩

theorem hit_onto (f : A → B) : Surjective (hit f) := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

/-- Theorem 12, transfer. Constancy on each nonempty fibre means singleton slices. -/
theorem transfer (o : A → B) (j : A → C) :
    (∃! f : range o → range j, ∀ x, f (hit o x) = hit j x) ↔
      ∀ x y, o x = o y → j x = j y := by
  constructor
  · rintro ⟨f,hf,_⟩ x y h
    exact congrArg Subtype.val ((hf x).symm.trans
      ((congrArg f (Subtype.ext h)).trans (hf y)))
  · exact fun h => descend (hit_onto o) (hit j) fun x y e =>
      Subtype.ext (h x y (congrArg Subtype.val e))

/-- Proposition 11. -/
theorem joint {ι : Type*} {X : ι → Type*} (u : ∀ i, A → X i)
    (f : (∀ i, X i) → B) (lo hi dom : Set (∀ i, X i))
    (hl : lo ⊆ range (fun a i => u i a)) (hu : range (fun a i => u i a) ⊆ hi)
    (hd : hi ⊆ dom) :
    let p := fun a i => u i a
    let outer := {v : ∀ i, X i | (∀ i, v i ∈ range (u i)) ∧ v ∈ dom}
    f '' lo ⊆ range (f ∘ p) ∧ range (f ∘ p) = f '' range p ∧
    f '' range p ⊆ f '' hi ∧ range p ⊆ outer ∧
    (outer ⊆ range p ↔ ∀ v ∈ outer, ∃ a, ∀ i, u i a = v i) := by
  dsimp only
  rw [Set.range_comp]
  refine ⟨image_mono hl, rfl, image_mono hu, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨fun i => ⟨a,rfl⟩, hd (hu ⟨a,rfl⟩)⟩
  · constructor
    · intro h v hv
      obtain ⟨a,ha⟩ := h hv
      exact ⟨a,congrFun ha⟩
    · intro h v hv
      obtain ⟨a,ha⟩ := h v hv
      exact ⟨a,funext ha⟩

/-- Theorem 12, both projections of the parameter relation. -/
theorem projections (T : A → B) (h : C → A) (k : D → B) :
    T '' range h = range k ↔
      (∀ x, ∃ y, T (h x) = k y) ∧ (∀ y, ∃ x, T (h x) = k y) := by
  rw [← range_comp]
  constructor
  · intro e
    constructor
    · intro x
      obtain ⟨y,hy⟩ := e.subset (mem_range_self x)
      exact ⟨y,hy.symm⟩
    · intro y
      change k y ∈ range (T ∘ h)
      rw [e]
      exact mem_range_self _
  · rintro ⟨a,b⟩
    exact Subset.antisymm (range_subset_iff.mpr fun x =>
      (a x).imp fun _ e => e.symm) (range_subset_iff.mpr b)

/-- Proposition 24. The commuting squares suffice on the chosen domain. -/
theorem transport_constraints (T : A → B) (o : A → C) (j : A → D)
    (o' : B → C) (j' : B → D) (s : Set A)
    (ho : ∀ a ∈ s, o' (T a) = o a) (hj : ∀ a ∈ s, j' (T a) = j a) :
    (fun b => (o' b,j' b)) '' (T '' s) = (fun a => (o a,j a)) '' s := by
  rw [image_image]
  exact image_congr fun a ha => Prod.ext (ho a ha) (hj a ha)

universe u v

/-- A calculation built from corresponding input readings and operations.
Every branch reads the same assignment. The local square is required only
on the input tuples reached from the specified set of assignments. -/
inductive Calculation (T : A → B) (s : Set A) :
    {U : Type u} → {V : Type v} → (A → U) → (B → V) → (U → V) → Prop where
  | input {U V} {f : A → U} {g : B → V} {v : U → V}
      (h : ∀ x ∈ s, g (T x) = v (f x)) : Calculation T s f g v
  | applyOp {n : ℕ} {U : Fin n → Type u} {V : Fin n → Type v} {R : Type u} {S : Type v}
      {f : ∀ i, A → U i} {g : ∀ i, B → V i} {v : ∀ i, U i → V i}
      (inputs : ∀ i, Calculation T s (f i) (g i) (v i))
      (m : (∀ i, U i) → R) (m' : (∀ i, V i) → S) (w : R → S)
      (square : ∀ x ∈ s, m' (fun i => v i (f i x)) = w (m (fun i => f i x))) :
      Calculation T s (fun x => m (fun i => f i x)) (fun y => m' (fun i => g i y)) w

/-- Theorem 12. Induction propagates the operation squares to the output. -/
theorem Calculation.commutes {T : A → B} {s : Set A} {f : A → C} {g : B → D} {v : C → D}
    (tree : Calculation T s f g v) : ∀ x ∈ s, g (T x) = v (f x) := by
  induction tree with
  | input h => exact h
  | applyOp inputs m m' w square ih =>
    intro x hx
    exact (congrArg m' (funext fun i => ih i x hx)).trans (square x hx)

/-- Theorem 12, joint graph transport and its separating converse. -/
theorem graph_transport (T : A → B) (o : A → C) (j : A → D)
    (o' : B → C) (j' : B → E) (V : D ≃ E) (s : Set A) (t : Set B)
    (ho : ∀ a ∈ s, o' (T a) = o a) (hj : ∀ a ∈ s, j' (T a) = V (j a)) :
    let pair := fun b => (o' b,j' b)
    let G := pair '' t = (fun a => (o a,V (j a))) '' s
    (T '' s = t → G) ∧ (InjOn pair (t ∪ T '' s) → G → T '' s = t) := by
  have a := transport_constraints T o (V ∘ j) o' j' s ho hj
  refine ⟨fun h => h ▸ a, ?_⟩
  intro sep hg
  have eq := a.trans hg.symm
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,e⟩ := eq.subset (mem_image_of_mem _ hx)
    exact sep (Or.inl hy) (Or.inr hx) e ▸ hy
  · intro y hy
    obtain ⟨x,hx,e⟩ := eq.symm.subset (mem_image_of_mem _ hy)
    exact sep (Or.inr hx) (Or.inl hy) e ▸ hx

/-- The graph equivalence for two compositional calculations. -/
theorem calculation_graph (T : A → B) (o : A → C) (j : A → D)
    (o' : B → C) (j' : B → E) (V : D ≃ E) (s : Set A) (t : Set B)
    (obs : Calculation T s o o' id) (target : Calculation T s j j' V) :
    let pair := fun b => (o' b,j' b)
    let G := pair '' t = (fun a => (o a,V (j a))) '' s
    (T '' s = t → G) ∧ (InjOn pair (t ∪ T '' s) → G → T '' s = t) :=
  graph_transport T o j o' j' V s t obs.commutes target.commutes

theorem transported_rule {o : A → C} {o' : B → C} {j : A → D} {j' : B → E}
    (T : A → B) (ht : Surjective T) (V : D ≃ E)
    (ho : ∀ a, o' (T a) = o a) (hj : ∀ a, j' (T a) = V (j a))
    (k : range o → D) (hk : ∀ a, k (hit o a) = j a) :
    ∀ b, ∃ h : o' b ∈ range o, V (k ⟨o' b,h⟩) = j' b := by
  intro b
  obtain ⟨a,rfl⟩ := ht b
  refine ⟨⟨a,(ho a).symm⟩,?_⟩
  rw [hj, ← hk a]
  exact congrArg (V ∘ k) (Subtype.ext (ho a))

/- Theorem 13. A dependent sum retains the family index of every lift. -/
section Glue
variable {ι : Type*} {S : ι → Type*} (o : ∀ i, S i → B) (j : ∀ i, S i → C)
def agree : Prop := ∀ i k x y, o i x = o k y → j i x = j k y
def jointGraph (i : ι) := range (fun x => (o i x, j i x))

theorem gluing :
    (∃! f : range (fun z : Σ i, S i => o z.1 z.2) → C,
      ∀ z : Σ i, S i, f (hit (fun w : Σ i, S i => o w.1 w.2) z) = j z.1 z.2) ↔
    agree o j := by
  constructor
  · rintro ⟨f,hf,_⟩ i k x y e
    exact (hf ⟨i,x⟩).symm.trans ((congrArg f (Subtype.ext e)).trans (hf ⟨k,y⟩))
  · intro h
    exact descend (hit_onto _) _ fun x y e => h _ _ _ _ (congrArg Subtype.val e)

theorem union_graph :
    (∀ b c d, (b,c) ∈ ⋃ i, jointGraph o j i → (b,d) ∈ ⋃ i, jointGraph o j i → c = d)
      ↔ agree o j := by
  constructor
  · intro h i k x y e
    apply h (o i x)
    · exact mem_iUnion.mpr ⟨i,x,rfl⟩
    · exact mem_iUnion.mpr ⟨k,y,Prod.ext e.symm rfl⟩
  · intro h b c d p q
    obtain ⟨i,x,e⟩ := mem_iUnion.mp p
    obtain ⟨k,y,f⟩ := mem_iUnion.mp q
    change (o i x, j i x) = (b,c) at e
    change (o k y, j k y) = (b,d) at f
    exact (congrArg Prod.snd e).symm.trans ((h i k x y
      ((congrArg Prod.fst e).trans (congrArg Prod.fst f).symm)).trans (congrArg Prod.snd f))

theorem overlap :
    (∃ f : ∀ i, range (o i) → C, (∀ i x, f i (hit (o i) x) = j i x) ∧
      ∀ i k (x : range (o i)) (y : range (o k)), x.val = y.val → f i x = f k y)
    ↔ agree o j := by
  constructor
  · rintro ⟨f,h,g⟩ i k x y e
    exact (h i x).symm.trans ((g i k _ _ e).trans (h k y))
  · intro h
    have h1 (i : ι) := (descend (hit_onto (o i)) (j i)
      fun _ _ e => h i i _ _ (congrArg Subtype.val e)).exists
    choose f hf using h1
    refine ⟨f,hf,?_⟩
    rintro i k ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    exact (hf i x).trans ((h i k _ _ e).trans (hf k y).symm)

theorem same_images (hy : ∀ i k, range (o i) = range (o k))
    (local_rule : ∀ i x y, o i x = o i y → j i x = j i y) :
    agree o j ↔ ∀ i k, jointGraph o j i = jointGraph o j k := by
  have inc (h : agree o j) (i k : ι) : jointGraph o j i ⊆ jointGraph o j k := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := (hy i k).subset (mem_range_self x)
    exact ⟨y, Prod.ext e (h _ _ _ _ e)⟩
  refine ⟨fun h i k => Subset.antisymm (inc h i k) (inc h k i), ?_⟩
  intro h i k x y e
  obtain ⟨z,eq⟩ := (h i k).subset (mem_range_self x)
  exact (congrArg Prod.snd eq).symm.trans (local_rule k z y ((congrArg Prod.fst eq).trans e))
end Glue

/-- Proposition 19, including the second triangle. -/
theorem image_quotient (r : A → B) (q : A → C) (hq : Surjective q)
    (g : C → B) (e : ∀ x, g (q x) = r x) :
    ∃! v : C → range r, (∀ x, v (q x) = hit r x) ∧ ∀ y, (v y).val = g y := by
  obtain ⟨v,h,u⟩ := descend hq (hit r) (fun x y eq =>
    Subtype.ext ((e x).symm.trans ((congrArg g eq).trans (e y))))
  refine ⟨v,⟨h,?_⟩,fun w hw => u w hw.1⟩
  intro y
  obtain ⟨x,rfl⟩ := hq y
  rw [h,e]
  rfl

/-- Theorem 2(i), objectwise uniqueness of the image. On generators
the square commutes, which also forces naturality. -/
theorem image_unique (r : A → B) (q : A → C) (hq : Surjective q)
    (g : C → B) (hg : Injective g) (e : ∀ x, g (q x) = r x) :
    ∃! v : C ≃ range r, (∀ x, v (q x) = hit r x) ∧ ∀ y, (v y).val = g y := by
  obtain ⟨v,h,u⟩ := image_quotient r q hq g e
  have inj : Injective v := fun x y w => hg
    ((h.2 x).symm.trans ((congrArg Subtype.val w).trans (h.2 y)))
  have onto : Surjective v := by
    intro z
    obtain ⟨x,rfl⟩ := hit_onto _ z
    exact ⟨q x,h.1 x⟩
  exact ⟨Equiv.ofBijective v ⟨inj,onto⟩,h,fun w hw => Equiv.ext fun x => congrFun (u w hw) x⟩

theorem graph_slices (s t : Set (B × C)) :
    s = t ↔ ∀ y, {v | (y,v) ∈ s} = {v | (y,v) ∈ t} := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext ⟨y,v⟩
    exact Set.ext_iff.mp (h y) v

end TypedCore.CPC
