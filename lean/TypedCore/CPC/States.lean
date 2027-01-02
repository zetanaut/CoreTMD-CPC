module
public import TypedCore.CPC.Operator
/-! State evaluation, minimal records and partner quotients. -/
@[expose] public section
open CategoryTheory Set Function
namespace TypedCore.CPC
noncomputable section
variable {A B D E : Type*}

/-- Canonical transport along a map preserving the equality of two readings. -/
def liftImage (p : A → B) (q : D → E) (g : A → D)
    (h : ∀ s t, p s = p t → q (g s) = q (g t)) : range p → range q :=
  (descend (hit_onto p) (fun a => hit q (g a))
    (fun _ _ e => Subtype.ext (h _ _ (congrArg Subtype.val e)))).exists.choose

@[simp] theorem lift_hit (p : A → B) (q : D → E) (g : A → D)
    (h : ∀ s t, p s = p t → q (g s) = q (g t)) (a : A) :
    liftImage p q g h (hit p a) = hit q (g a) :=
  (descend (hit_onto p) (fun x => hit q (g x))
    (fun _ _ e => Subtype.ext (h _ _ (congrArg Subtype.val e)))).exists.choose_spec a

theorem unique_lift (p : A → B) (q : D → E) (g : A → D)
    (h : ∀ s t, p s = p t → q (g s) = q (g t))
    (f : range p → range q) (hf : ∀ s, f (hit p s) = hit q (g s)) :
    f = liftImage p q g h := by
  funext x
  obtain ⟨s,rfl⟩ := hit_onto _ x
  rw [hf,lift_hit]

theorem lift_comp {X Y : Type*} (p : A → B) (q : D → E) (r : X → Y)
    (f : A → D) (g : D → X) (k : A → X) (e : ∀ x, k x = g (f x))
    (hf : ∀ s t, p s = p t → q (f s) = q (f t))
    (hg : ∀ s t, q s = q t → r (g s) = r (g t))
    (hk : ∀ s t, p s = p t → r (k s) = r (k t)) :
    liftImage p r k hk = liftImage q r g hg ∘ liftImage p q f hf :=
  (unique_lift _ _ _ _ _ fun x => by simp only [comp_apply,lift_hit,e]).symm

section Evaluation
variable {I J T U : Type*} [AddCommGroup I] [Module ℝ I] [AddCommGroup J] [Module ℝ J]
  [AddCommGroup T] [Module ℝ T] [AddCommGroup U] [Module ℝ U]
  (p : T →ₗ[ℝ] I) (q : U →ₗ[ℝ] J) (ev : A → Module.Dual ℝ I) (ev' : B → Module.Dual ℝ J)
  (pb : D → J →ₗ[ℝ] I) (s : D → A → B)
  (cov : ∀ g a v, ev' (s g a) v = ev a (pb g v))
  (closed : ∀ g u, pb g (q u) ∈ LinearMap.range p)

def valAt (a : A) := (ev a).comp p

include cov closed in
theorem evaluation (g : D) (a b : A) (e : valAt p ev a = valAt p ev b) :
    valAt q ev' (s g a) = valAt q ev' (s g b) := by
  ext u
  obtain ⟨t,h⟩ := closed g u
  change ev' _ (q u) = ev' _ (q u)
  rw [cov,cov,← h]
  exact LinearMap.congr_fun e t

def action (cov : ∀ g a v, ev' (s g a) v = ev a (pb g v))
    (closed : ∀ g u, pb g (q u) ∈ LinearMap.range p) (g : D) :=
  liftImage (valAt p ev) (valAt q ev') (s g) (evaluation p q ev ev' pb s cov closed g)

include cov closed in
/-- Proposition 4. Both null conditions are tested on all generators of the image. -/
theorem evaluation_quotient :
    let op := fun g => (pb g).comp q
    let act := action p q ev ev' pb s cov closed
    ∃ ε : range op → range act, (∀ g, ε (hit op g) = hit act g) ∧ Surjective ε ∧
      (Injective ε ↔ ∀ g h, (∀ a u, ev a (pb g (q u)) = ev a (pb h (q u))) →
        ∀ u, pb g (q u) = pb h (q u)) := by
  intro op act
  have eq (g h) : act g = act h ↔ ∀ a u, ev a (pb g (q u)) = ev a (pb h (q u)) := by
    constructor
    · intro e a u
      have w := congrFun e (hit (valAt p ev) a)
      unfold act action at w
      rw [lift_hit,lift_hit] at w
      rw [← cov,← cov]
      exact LinearMap.congr_fun (congrArg Subtype.val w) u
    · intro e
      funext x
      obtain ⟨a,rfl⟩ := hit_onto _ x
      unfold act action
      rw [lift_hit,lift_hit]
      exact Subtype.ext (LinearMap.ext fun u => (cov g a (q u)).trans
        ((e a u).trans (cov h a (q u)).symm))
  have sound (g h) (e : op g = op h) : act g = act h :=
    (eq g h).mpr fun a u => congrArg (ev a) (LinearMap.congr_fun e u)
  refine ⟨liftImage op act id sound, lift_hit _ _ _ _, ?_, ?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := hit_onto _ x
    exact ⟨hit op g,lift_hit _ _ _ _ _⟩
  constructor
  · intro inj g h e u
    have w := inj (a₁ := hit op g) (a₂ := hit op h) (by
      rw [lift_hit,lift_hit]
      exact Subtype.ext ((eq _ _).mpr e))
    exact LinearMap.congr_fun (congrArg Subtype.val w) u
  · intro sep x y e
    obtain ⟨g,rfl⟩ := hit_onto _ x
    obtain ⟨h,rfl⟩ := hit_onto _ y
    rw [lift_hit,lift_hit] at e
    exact Subtype.ext (LinearMap.ext (sep g h ((eq _ _).mp (congrArg Subtype.val e))))

/-- Naturality on a generator g after a comparison b. The source and target
surjections are evaluated on generators of their respective images. -/
theorem evaluation_square {X Y Z P Q R : Type*}
    (x : X → P) (y : Y → Q) (z : Z → R) (b : X → Y) (g : Y → Z)
    (h : X → Z) (seq : ∀ a, h a = g (b a))
    (B : range x → range y) (G : range y → range z) (H : range x → range z)
    (hb : ∀ a, B (hit x a) = hit y (b a)) (hg : ∀ a, G (hit y a) = hit z (g a))
    (hh : ∀ a, H (hit x a) = hit z (h a)) : H = G ∘ B := by
  funext v
  obtain ⟨a,rfl⟩ := hit_onto _ v
  rw [hh,comp_apply,hb,hg,seq]
/-- Proposition 4. The evaluation surjections commute with pullback
of insertions and precomposition of the corresponding state actions. -/
theorem epsilon_natural {X Y Z P Q R U V : Type*}
    (x : X → P) (y : Y → Q) (z : Z → R) (b : X → Y)
    (op : D → U) (op' : E → V) (pre : D → E) (pull : U → V)
    (coh : ∀ d, op' (pre d) = pull (op d))
    (g : D → Y → Z) (g' : E → X → Z) (seq : ∀ d a, g' (pre d) a = g d (b a))
    (B : range x → range y) (G : D → range y → range z) (H : E → range x → range z)
    (hb : ∀ a, B (hit x a) = hit y (b a)) (hg : ∀ d a, G d (hit y a) = hit z (g d a))
    (hh : ∀ e a, H e (hit x a) = hit z (g' e a))
    (ε : range op → range G) (ε' : range op' → range H)
    (he : ∀ d, ε (hit op d) = hit G d) (he' : ∀ e, ε' (hit op' e) = hit H e) :
    ∀ w : range op, ∃ h : pull w.val ∈ range op',
      (ε' ⟨pull w.val,h⟩).val = (ε w).val ∘ B := by
  intro w
  obtain ⟨d,rfl⟩ := hit_onto op w
  have mem : pull (hit op d).val ∈ range op' := ⟨pre d,coh d⟩
  have e : (⟨_,mem⟩ : range op') = hit op' (pre d) := Subtype.ext (coh d).symm
  refine ⟨mem,?_⟩
  rw [e,he,he']
  exact evaluation_square x y z b (g d) (g' (pre d)) (seq d)
    B (G d) (H (pre d)) hb (hg d) (hh (pre d))

end Evaluation

universe u
variable {C : Type u} [SmallCategory C] {P Q : C}
  {S V : C → Type u} (step : ∀ {X Y : C}, (X ⟶ Y) → S X → S Y)
  (read : ∀ X, S X → V X)

def record (X : C) (s : S X) (Y : C) (a : X ⟶ Y) := read Y (step a s)

variable (seq : ∀ {X Y Z} (a : X ⟶ Y) (b : Y ⟶ Z) s, step (a ≫ b) s = step b (step a s))

include seq in
theorem stable (a : P ⟶ Q) (s t : S P) (e : record @step read P s = record @step read P t) :
    record @step read Q (step a s) = record @step read Q (step a t) := by
  funext Z b
  have w := congrFun (congrFun e Z) (a ≫ b)
  unfold record at *
  rw [seq,seq] at w
  exact w

/-- Theorem 6. The identity route gives the current reading. -/
theorem sufficient :
    (∀ X, ∃! f : range (read X) → range (record @step read X),
      ∀ s, f (hit (read X) s) = hit (record @step read X) s) ↔
    ∀ X Y (a : X ⟶ Y) s t, read X s = read X t → read Y (step a s) = read Y (step a t) := by
  simp_rw [transfer]
  exact ⟨fun h X Y a s t e => congrFun (congrFun (h X s t e) Y) a,
    fun h X s t e => funext fun Y => funext fun a => h X Y a s t e⟩

include seq in
theorem minimal {W : C → Type u} (e : ∀ X, S X → W X) (onto : ∀ X, Surjective (e X))
    (move : ∀ {X Y}, (X ⟶ Y) → W X → W Y) (d : ∀ X, W X → V X)
    (sq : ∀ {X Y} (a : X ⟶ Y) s, move a (e X s) = e Y (step a s))
    (out : ∀ X s, d X (e X s) = read X s) :
    ∃! f : ∀ X, W X → range (record @step read X),
      (∀ X s, f X (e X s) = hit (record @step read X) s) ∧ (∀ X, Surjective (f X)) ∧
      ∀ X Y (a : X ⟶ Y) w, f Y (move a w) =
        liftImage _ _ (step a) (stable @step read @seq a) (f X w) := by
  have h (X : C) := (descend (onto X) (hit (record @step read X)) (by
    intro s t eq
    apply Subtype.ext
    change record @step read X s = record @step read X t
    funext Y a
    unfold record
    rw [← out,← out,← sq,← sq,eq])).exists
  choose f hf using h
  refine ⟨f,⟨hf,?_,?_⟩,?_⟩
  · intro X x
    obtain ⟨s,rfl⟩ := hit_onto _ x
    exact ⟨_,hf X s⟩
  · intro X Y a w
    obtain ⟨s,rfl⟩ := onto X w
    rw [sq,hf,hf,lift_hit]
  · rintro g ⟨hg,_⟩
    funext X w
    obtain ⟨s,rfl⟩ := onto X w
    rw [hf,hg]

/- Proposition 7. Quot uses the equivalence generated by these moves. -/
variable {H : C → Type u} (back : ∀ {X Y}, (X ⟶ Y) → H Y → H X)

def movePair (x y : Σ X, H X × S X) : Prop :=
  ∃ (X Y : C) (g : X ⟶ Y) (h : H Y) (s : S X), x = ⟨X,back g h,s⟩ ∧ y = ⟨Y,h,step g s⟩

abbrev Product := Quot (movePair @step @back)

def pair (X : C) (h : H X) (s : S X) : Product @step @back := Quot.mk _ ⟨X,h,s⟩

theorem balanced {W : C → Type u} (r : ∀ X, W X → S X) (onto : ∀ X, Surjective (r X))
    (forward : ∀ {X Y}, (X ⟶ Y) → W X → W Y)
    (sq : ∀ {X Y} (a : X ⟶ Y) w, step a (r X w) = r Y (forward a w))
    (φ : ∀ X, H X → W X → A) :
    (∃! f : Product @step @back → A, ∀ X h w, f (pair @step @back X h (r X w)) = φ X h w) ↔
    (∀ X Y (a : X ⟶ Y) h w, φ X (back a h) w = φ Y h (forward a w)) ∧
    (∀ X h s t, r X s = r X t → φ X h s = φ X h t) := by
  constructor
  · rintro ⟨f,hf,_⟩
    constructor
    · intro X Y a h w
      rw [← hf,← hf,← sq]
      exact congrArg f (Quot.sound ⟨X,Y,a,h,r X w,rfl,rfl⟩)
    · intro X h s t e
      rw [← hf,← hf,e]
  · rintro ⟨bal,compat⟩
    choose k hk using fun X h => (descend (onto X) (φ X h) (compat X h)).exists
    let v := fun x : Σ X, H X × S X => k x.1 x.2.1 x.2.2
    have hv (x y) (e : movePair @step @back x y) : v x = v y := by
      obtain ⟨X,Y,a,h,s,rfl,rfl⟩ := e
      obtain ⟨w,rfl⟩ := onto X s
      change k X _ _ = k Y _ _
      rw [sq,hk,hk,bal]
    refine ⟨Quot.lift v hv, fun X h w => hk X h w, ?_⟩
    intro f hf
    funext x
    refine Quot.inductionOn x ?_
    rintro ⟨X,h,s⟩
    obtain ⟨w,rfl⟩ := onto X s
    exact (hf X h w).trans (hk X h w).symm


/-- A change of partner induces a map on balanced products. -/
def changePartner {H' : C → Type u}
    (back' : ∀ {X Y}, (X ⟶ Y) → H' Y → H' X)
    (τ : ∀ X, H X → H' X)
    (nat : ∀ X Y (g : X ⟶ Y) h, τ X (back g h) = back' g (τ Y h)) :
    Product @step @back → Product @step @back' :=
  Quot.lift (fun x => pair @step @back' x.1 (τ x.1 x.2.1) x.2.2) (by
    rintro _ _ ⟨X,Y,g,h,s,rfl,rfl⟩
    exact Quot.sound ⟨X,Y,g,τ Y h,s,by rw [nat],rfl⟩)

theorem partner_natural {H' : C → Type u}
    (back' : ∀ {X Y}, (X ⟶ Y) → H' Y → H' X)
    (τ : ∀ X, H X → H' X)
    (nat : ∀ X Y (g : X ⟶ Y) h, τ X (back g h) = back' g (τ Y h))
    (f : Product @step @back' → A) (k : A → B) (X : C) (h : H X) (s : S X) :
    (k ∘ f ∘ changePartner @step @back @back' τ nat) (pair @step @back X h s) =
      k (f (pair @step @back' X (τ X h) s)) := rfl

abbrev partner (P : C) {X Y : C} (a : X ⟶ Y) (g : Y ⟶ P) := a ≫ g

def representable (seq : ∀ {X Y Z} (a : X ⟶ Y) (b : Y ⟶ Z) s, step (a ≫ b) s = step b (step a s))
    (unit : ∀ X s, step (𝟙 X) s = s) (P : C) :
    Product @step (@partner _ _ P) ≃ S P where
  toFun := Quot.lift (fun x => step x.2.1 x.2.2) (by
    rintro _ _ ⟨X,Y,a,g,s,rfl,rfl⟩
    exact seq a g s)
  invFun := pair @step (@partner _ _ P) P (𝟙 P)
  left_inv x := by
    refine Quot.inductionOn x ?_
    rintro ⟨X,g,s⟩
    exact (Quot.sound ⟨X,P,g,𝟙 P,s,by simp [partner],rfl⟩).symm
  right_inv := unit P

include seq in
theorem postcompose (unit : ∀ X s, step (𝟙 X) s = s) (a : P ⟶ Q) (X : C) (g : X ⟶ P) (s : S X) :
    representable @step @seq unit Q (pair @step (@partner _ _ Q) X (g ≫ a) s) =
    step a (representable @step @seq unit P (pair @step (@partner _ _ P) X g s)) := seq g a s
end
end TypedCore.CPC
