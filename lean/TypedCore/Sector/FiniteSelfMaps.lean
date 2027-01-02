/- Roadmap K-2. Finite form of Proposition 8.5, §8.17, decision 2.
Only the component domains and the two full-input tests are assumed. -/
import TypedCore.Sector.FinitePairings
import Mathlib.Tactic.LinearCombination

namespace TypedCore.FinitePairings

noncomputable section

abbrev Table (X B : Type) := X → B → ℝ

/-- An arbitrary endofunction per input table, used at every occurrence.
It can read the whole table, including other radii. -/
@[ext] structure Components (P : Plan) where
  F : Species P → P.target → Table P.x P.radius → Table P.x P.radius
  D : P.detected → Species P → Table P.z P.radius → Table P.z P.radius

variable {P : Plan}

def Components.act (m : Components P) (v : Inputs P) : Inputs P :=
  ⟨fun a h => m.F a h (v.F a h), fun d a => m.D d a (v.D d a)⟩

def PreservesSIDIS (m : Components P) (s : P.scale) : Prop :=
  ∀ (v : Inputs P) h d x z b,
    sidis P (m.act v) (s, h, d, x, z, b) = sidis P v (s, h, d, x, z, b)

def PreservesDYAt (m : Components P) (s : P.scale) (h : P.target) : Prop :=
  ∀ (v : Inputs P) x y b,
    dy P (m.act v) (s, h, h, x, y, b) = dy P v (s, h, h, x, y, b)

/-- Two zero sums differing in only one summand agree there too. -/
private theorem isolate {I : Type} [Fintype I] (a : I) {u v : I → ℝ}
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (same : ∀ i, i ≠ a → u i = v i) : u a = v a := by
  have h : ∑ i, (u i - v i) = 0 := by rw [Finset.sum_sub_distrib, hu, hv, sub_self]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun i _ hi => sub_eq_zero.mpr (same i hi))] at h
  exact sub_eq_zero.mp h

/-- The mixed difference gives two nonzero increments at 1. Subtracting at
one fixed partner then removes the constant product. No regularity of A or B is used. -/
private theorem dropOffset {X Z : Type} [Zero X] [One X] [Zero Z] [One Z]
    (A : X → ℝ) (B : Z → ℝ) (p : X → ℝ) (q : Z → ℝ)
    (p0 : p 0 = 0) (p1 : p 1 = 1) (q0 : q 0 = 0) (q1 : q 1 = 1)
    (row : ∀ f g, A f * B g - p f * q g = A 0 * B 0) :
    ∀ f g, A f * B g = p f * q g := by
  have mixed : ∀ f g, (A f - A 0) * (B g - B 0) = p f * q g := by
    intro f g
    have e := row f 0
    have e' := row 0 g
    rw [q0] at e
    rw [p0] at e'
    linear_combination row f g - e - e'
  have both := mixed 1 1
  rw [p1, q1, one_mul] at both
  have ne : A 1 - A 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at both
    exact zero_ne_one both
  have zero : B 0 = 0 := by
    have e := row 1 0
    rw [q0, mul_zero, sub_zero] at e
    have hz : (A 1 - A 0) * B 0 = 0 := by rw [sub_mul, e, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left ne
  intro f g
  have e := row f g
  rw [zero, mul_zero] at e
  exact sub_eq_zero.mp e

variable {m : Components P} {s : P.scale}

/-- Species-dependent weights need not agree for conjugate species. -/
def WeightedSIDIS (m : Components P) (w : Species P → P.radius → ℝ) : Prop :=
  ∀ (v : Inputs P) h d x z b,
    (∑ i, w i b * ((m.act v).F i h x b * (m.act v).D d i z b)) =
    ∑ i, w i b * (v.F i h x b * v.D d i z b)

/-- An untagged SIDIS sum tested on all input tuples separates each product. -/
theorem weighted_product {weight : Species P → P.radius → ℝ}
    (ne : ∀ a b, weight a b ≠ 0) (hs : WeightedSIDIS m weight)
    (a : Species P) (h : P.target) (d : P.detected) (x : P.x) (z : P.z) (b : P.radius)
    (f : Table P.x P.radius) (g : Table P.z P.radius) :
    m.F a h f x b * m.D d a g z b = f x b * g z b := by
  classical
  let v (r : Table P.x P.radius) (t : Table P.z P.radius) : Inputs P :=
    ⟨fun i _ => if i = a then r else 0, fun _ i => if i = a then t else 0⟩
  let diff (w : Inputs P) (i : Species P) :=
    weight i b * ((m.act w).F i h x b * (m.act w).D d i z b) -
    weight i b * (w.F i h x b * w.D d i z b)
  have total (w : Inputs P) : ∑ i, diff w i = 0 := by
    unfold diff
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hs w h d x z b
  refine dropOffset (fun r => m.F a h r x b) (fun t => m.D d a t z b)
    (fun r => r x b) (fun t => t z b) rfl rfl rfl rfl ?_ f g
  intro r t
  -- Hold all other species at zero. Their images can still be nonzero.
  have eq := isolate a (total (v r t)) (total (v 0 0)) (by
    intro i hi
    simp only [diff, v, Components.act, ite_eq_right hi])
  simp only [diff, v, Components.act, ite_true, Pi.zero_apply, mul_zero, sub_zero,
    ← mul_sub] at eq
  exact mul_left_cancel₀ (ne a b) eq

/-- An untagged SIDIS sum tested on all input tuples separates each product. -/
theorem sidis_product (hs : PreservesSIDIS m s)
    (a : Species P) (h : P.target) (d : P.detected) (x : P.x) (z : P.z) (b : P.radius)
    (f : Table P.x P.radius) (g : Table P.z P.radius) :
    m.F a h f x b * m.D d a g z b = f x b * g z b :=
  weighted_product (weight := fun i b => P.weight .sidis s b i.1)
    (fun i b => P.weight_ne .sidis s b i.1) hs a h d x z b f g

/-- A unit for each species and radius. SIDIS alone leaves conjugate species free. -/
abbrev Factors (P : Plan) := Species P → P.radius → ℝˣ

def rescale (t : Factors P) : Components P where
  F a _ f x b := ↑(t a b) * f x b
  D _ a g z b := ↑(t a b)⁻¹ * g z b

/-- One pair of constant reference tables fixes every component at this species
and radius. Keep an arbitrary partner on the other leg to read each function. -/
theorem sidis_factors (hs : PreservesSIDIS m s) : ∃ t : Factors P, m = rescale t := by
  obtain ⟨h₀⟩ := P.target.populated
  obtain ⟨d₀⟩ := P.detected.populated
  obtain ⟨x₀⟩ := P.x.populated
  obtain ⟨z₀⟩ := P.z.populated
  have unit (a : Species P) (b : P.radius) :
      m.F a h₀ 1 x₀ b * m.D d₀ a 1 z₀ b = 1 := by
    simpa using sidis_product hs a h₀ d₀ x₀ z₀ b 1 1
  let t : Factors P := fun a b =>
    ⟨m.F a h₀ 1 x₀ b, m.D d₀ a 1 z₀ b, unit a b, mul_eq_one_comm.mp (unit a b)⟩
  refine ⟨t, ?_⟩
  apply Components.ext
  · funext a h f x b
    apply mul_right_cancel₀ (t a b)⁻¹.ne_zero
    change m.F a h f x b * m.D d₀ a 1 z₀ b = (↑(t a b) * f x b) * ↑(t a b)⁻¹
    rw [sidis_product hs, mul_right_comm, Units.mul_inv, one_mul]
    simp
  · funext d a g z b
    apply mul_left_cancel₀ (t a b).ne_zero
    change m.F a h₀ 1 x₀ b * m.D d a g z b = ↑(t a b) * (↑(t a b)⁻¹ * g z b)
    rw [sidis_product hs, ← mul_assoc, Units.mul_inv, one_mul]
    simp

/-- One free unit per flavour and radius. -/
abbrev Multipliers (P : Plan) := P.flavour → P.radius → ℝˣ

def expand (u : Multipliers P) : Factors P :=
  fun a b => if a.2 then (u a.1 b)⁻¹ else u a.1 b

theorem expand_conjugate (u : Multipliers P) (a : Species P) (b : P.radius) :
    expand u (conjugate P a) b = (expand u a b)⁻¹ := by
  rcases a with ⟨q, _ | _⟩ <;> simp [expand, conjugate]

/-- Pick out one flavour, with both ordered assignments in the same-target block. -/
theorem dy_reciprocal {t : Factors P} {h : P.target}
    (hd : PreservesDYAt (rescale t) s h) (q : P.flavour) (b : P.radius) :
    t (q, true) b = (t (q, false) b)⁻¹ := by
  classical
  obtain ⟨x⟩ := P.x.populated
  let v : Inputs P := ⟨fun a _ _ _ => if a.1 = q then 1 else 0, 0⟩
  have e := hd v x x b
  unfold dy at e
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem q (Finset.mem_univ q),
      Finset.sum_eq_single_of_mem q (Finset.mem_univ q)] at e
  · simp only [Fintype.sum_bool, dyWeight, left, right, slot, Components.act, rescale, v,
      conjugate, Bool.not_true, Bool.not_false, ite_true, mul_one] at e
    rw [mul_comm (↑(t (q, false) b) : ℝ) ↑(t (q, true) b), ← two_mul, ← two_mul] at e
    have prod := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) e
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    exact mul_left_cancel₀ (P.weight_ne .dy s b q) (prod.trans (mul_one _).symm)
  · intro i _ hi
    simp [left, slot, v, hi]
  · intro i _ hi
    simp [left, slot, Components.act, rescale, v, hi]


/-- Conversely the same family fixes all three ordered outputs at every scale. -/
theorem predict_rescale (u : Multipliers P) (v : Inputs P) :
    predict P ((rescale (expand u)).act v) = predict P v := by
  unfold predict
  congr 1
  · funext ⟨s, h, k, x, y, b⟩
    apply Finset.sum_congr rfl
    intro a _
    simp only [left, right, slot, Components.act, rescale, expand_conjugate,
      mul_mul_mul_comm (↑(expand u a b) : ℝ) _ ↑(expand u a b)⁻¹, Units.mul_inv, one_mul]
  · funext ⟨s, h, d, x, z, b⟩
    apply Finset.sum_congr rfl
    intro a _
    simp only [slot, Components.act, rescale,
      mul_mul_mul_comm (↑(expand u a b) : ℝ) _ ↑(expand u a b)⁻¹, Units.mul_inv, one_mul]
  · funext ⟨s, d, e, z, w, b⟩
    apply Finset.sum_congr rfl
    intro a _
    simp only [Components.act, rescale, expand_conjugate, inv_inv,
      mul_mul_mul_comm (↑(expand u a b)⁻¹ : ℝ) _ ↑(expand u a b), Units.inv_mul, one_mul]

theorem rescale_injective :
    Function.Injective (fun u : Multipliers P => rescale (expand u)) := by
  intro u v eq
  obtain ⟨h⟩ := P.target.populated
  obtain ⟨x⟩ := P.x.populated
  funext q b
  apply Units.ext
  simpa [rescale, expand] using
    congrArg (fun T : Components P => T.F (q, false) h 1 x b) eq

/-- The finite form of Proposition 8.5. The two input tests at a single
scale and one same-target DY block are necessary and sufficient. -/
theorem self_maps_iff (m : Components P) (s : P.scale) (h : P.target) :
    PreservesSIDIS m s ∧ PreservesDYAt m s h ↔
      ∃! u : Multipliers P, m = rescale (expand u) := by
  constructor
  · rintro ⟨hs, hd⟩
    obtain ⟨t, rfl⟩ := sidis_factors hs
    let u : Multipliers P := fun q => t (q, false)
    have eq : t = expand u := by
      funext ⟨q, p⟩ b
      cases p
      · rfl
      · exact dy_reciprocal hd q b
    have ht := congrArg rescale eq
    exact ⟨u, ht, fun _ e => rescale_injective (e.symm.trans ht)⟩
  · rintro ⟨u, rfl, _⟩
    exact ⟨fun v k d x z b => congrArg (fun y => y.sidis (s, k, d, x, z, b)) (predict_rescale u v),
      fun v x y b => congrArg (fun w => w.dy (s, h, h, x, y, b)) (predict_rescale u v)⟩

/-- The pointwise inverse acts on the full table space. -/
def tableEquiv {X B : Type} (t : B → ℝˣ) : Table X B ≃ₗ[ℝ] Table X B where
  toFun f x b := ↑(t b) * f x b
  invFun f x b := ↑(t b)⁻¹ * f x b
  map_add' f g := by funext x b; exact mul_add _ _ _
  map_smul' r f := by funext x b; exact mul_left_comm _ _ _
  left_inv f := by
    funext x b
    change ↑(t b)⁻¹ * (↑(t b) * f x b) = f x b
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv f := by
    funext x b
    change ↑(t b) * (↑(t b)⁻¹ * f x b) = f x b
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Linearity and invertibility of each component follow already from SIDIS. -/
theorem component_equivs (hs : PreservesSIDIS m s) :
    (∀ a h, ∃ L : Table P.x P.radius ≃ₗ[ℝ] Table P.x P.radius, m.F a h = ⇑L) ∧
    (∀ d a, ∃ L : Table P.z P.radius ≃ₗ[ℝ] Table P.z P.radius, m.D d a = ⇑L) := by
  obtain ⟨t, rfl⟩ := sidis_factors hs
  exact ⟨fun a _ => ⟨tableEquiv (t a), rfl⟩, fun _ a => ⟨(tableEquiv (t a)).symm, rfl⟩⟩

/-- A nonidentity example on the K-1 plan. No sign restriction is imposed here. -/
theorem example_nontrivial :
    ∃ m : Components examplePlan, (∀ v, predict examplePlan (m.act v) = predict examplePlan v) ∧
      m.act ones ≠ ones := by
  let u : Multipliers examplePlan := fun _ _ => Units.mk0 2 (by norm_num)
  refine ⟨rescale (expand u), predict_rescale u, ?_⟩
  intro eq
  have val := congrArg (fun v : Inputs examplePlan => v.F (false, false) false
    (0 : Fin 3) (0 : Fin 3)) eq
  norm_num [Components.act, rescale, expand, u, ones] at val

end
end TypedCore.FinitePairings
