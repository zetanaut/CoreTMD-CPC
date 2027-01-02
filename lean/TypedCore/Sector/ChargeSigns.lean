/- Roadmap K-3, working note §8.17, decision 2. The commutation test is
on the full independent product. A fixed node means identity there on
all input tables. -/
import TypedCore.Sector.FiniteSelfMaps
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

namespace TypedCore.FinitePairings

noncomputable section

variable {P : Plan}

/-- Conjugate both labels, without changing the longitudinal or radial index. -/
def charge (v : Inputs P) : Inputs P where
  F a h := v.F (conjugate P a) (P.conjugateTarget h)
  D d a := v.D (P.conjugateDetected d) (conjugate P a)

theorem charge_involutive : Function.Involutive (charge (P := P)) := by
  intro v
  simp only [charge, conjugate_involutive P _, P.target_inv _, P.detected_inv _]

/-- Commutation compares the two inverse factors on the same flavour.
The witness does not require a distinct charge partner for any hadron. -/
theorem charge_iff_sq (u : Multipliers P) :
    Function.Commute (rescale (expand u)).act charge ↔
      ∀ q b, (u q b) ^ 2 = 1 := by
  constructor
  · intro hc q b
    obtain ⟨h⟩ := P.target.populated
    obtain ⟨x⟩ := P.x.populated
    have eq := congrArg (fun v : Inputs P => v.F (q, false) h x b) (hc ⟨1, 1⟩)
    have hinv : u q b = (u q b)⁻¹ := by
      apply Units.ext
      simpa [Components.act, rescale, expand, charge, conjugate] using eq
    rw [sq, ← mul_inv_cancel (u q b), ← hinv]
  · intro hs v
    have same (a : Species P) (b : P.radius) :
        expand u (conjugate P a) b = expand u a b := by
      have e := inv_eq_of_mul_eq_one_right (show u a.1 b * u a.1 b = 1 by
        rw [← sq, hs])
      rw [expand_conjugate]
      simp only [expand, e, ite_self]
    show (rescale (expand u)).act (charge v) = charge ((rescale (expand u)).act v)
    simp only [charge, Components.act, rescale, same]

theorem unit_sign {t : ℝˣ} : t ^ 2 = 1 ↔ t = 1 ∨ t = -1 := by
  constructor
  · intro h
    have real : (t : ℝ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h]; rfl
    exact (sq_eq_one_iff.mp real).imp Units.ext Units.ext
  · rintro (rfl | rfl) <;> simp

/-- K-2 together with commutation on the ambient product. -/
def Symmetry (s : P.scale) (h : P.target) (m : Components P) : Prop :=
  (PreservesSIDIS m s ∧ PreservesDYAt m s h) ∧ Function.Commute m.act charge

theorem symmetry_iff (s : P.scale) (h : P.target) (m : Components P) :
    Symmetry s h m ↔
      ∃! u : Multipliers P, m = rescale (expand u) ∧ ∀ q b, u q b = 1 ∨ u q b = -1 := by
  constructor
  · rintro ⟨test, hc⟩
    obtain ⟨u, rfl, uniq⟩ := (self_maps_iff m s h).mp test
    exact ⟨u, ⟨rfl, fun q b => unit_sign.mp ((charge_iff_sq u).mp hc q b)⟩,
      fun v e => uniq v e.1⟩
  · rintro ⟨u, ⟨rfl, signs⟩, _⟩
    exact ⟨(self_maps_iff _ s h).mpr ⟨u, rfl, fun _ eq => rescale_injective eq.symm⟩,
      (charge_iff_sq u).mpr (fun q b => unit_sign.mpr (signs q b))⟩

/-- Equality at b is required on every tuple, for every entry in both sectors. -/
def FixesAt (m : Components P) (b : P.radius) : Prop :=
  ∀ v : Inputs P, (∀ a h x, (m.act v).F a h x b = v.F a h x b) ∧
    (∀ d a z, (m.act v).D d a z b = v.D d a z b)

theorem fixesAt_iff (u : Multipliers P) (b : P.radius) :
    FixesAt (rescale (expand u)) b ↔ ∀ q, u q b = 1 := by
  constructor
  · intro fixed q
    obtain ⟨h⟩ := P.target.populated
    obtain ⟨x⟩ := P.x.populated
    apply Units.ext
    simpa [Components.act, rescale, expand] using (fixed ⟨1, 1⟩).1 (q, false) h x
  · intro one v
    simp [Components.act, rescale, expand, one]

theorem act_id_iff (u : Multipliers P) :
    (rescale (expand u)).act = id ↔ ∀ q b, u q b = 1 := by
  constructor
  · intro e q b
    exact (fixesAt_iff u b).mp (by intro v; simp [e]) q
  · intro one
    funext v
    simp [Components.act, rescale, expand, one]


/-- Positivity must reach every independent coordinate on a discrete plan. -/
theorem id_iff_positive (u : Multipliers P)
    (hc : Function.Commute (rescale (expand u)).act charge) :
    (rescale (expand u)).act = id ↔ ∀ q b, 0 < (u q b : ℝ) := by
  rw [act_id_iff]
  constructor
  · intro one q b
    simp [one]
  · intro pos q b
    rcases unit_sign.mp ((charge_iff_sq u).mp hc q b) with one | neg
    · exact one
    · have e := pos q b
      rw [neg] at e
      norm_num at e

/-- Each free coordinate has one bit, with true denoting negation. -/
abbrev Signs (P : Plan) (B₀ : Finset P.radius) :=
  P.flavour → { b : P.radius // b ∉ B₀ } → Bool

abbrev FixedMaps (P : Plan) (s : P.scale) (h : P.target) (B₀ : Finset P.radius) :=
  { m : Components P // Symmetry s h m ∧ ∀ b ∈ B₀, FixesAt m b }

variable {B₀ : Finset P.radius}

def signFactors (σ : Signs P B₀) : Multipliers P := by
  classical
  exact fun q b => if hb : b ∉ B₀ then (if σ q ⟨b, hb⟩ then -1 else 1) else 1

theorem signFactors_injective :
    Function.Injective (signFactors (P := P) (B₀ := B₀)) := by
  intro σ τ e
  funext q b
  have a := congrArg (fun u : Multipliers P => (u q b.val : ℝ)) e
  cases hσ : σ q b <;> cases hτ : τ q b <;> first
    | rfl
    | norm_num [signFactors, b.property, hσ, hτ] at a

def signedMap (s : P.scale) (h : P.target) (σ : Signs P B₀) : FixedMaps P s h B₀ := by
  refine ⟨rescale (expand (signFactors σ)), (symmetry_iff s h _).mpr ?_, ?_⟩
  · refine ⟨signFactors σ, ⟨rfl, ?_⟩, fun _ e => rescale_injective e.1.symm⟩
    intro q b
    unfold signFactors
    split_ifs <;> simp
  · intro b hb
    exact (fixesAt_iff _ _).mpr (by intro q; simp [signFactors, hb])

/-- Count the actual component families by identifying them with the free bits. -/
def signsEquiv (P : Plan) (s : P.scale) (h : P.target) (B₀ : Finset P.radius) :
    Signs P B₀ ≃ FixedMaps P s h B₀ := by
  classical
  apply Equiv.ofBijective (signedMap s h)
  constructor
  · intro σ τ e
    exact signFactors_injective (rescale_injective (congrArg Subtype.val e))
  · rintro ⟨m, test, fix⟩
    obtain ⟨u, ⟨rfl, signs⟩, _⟩ := (symmetry_iff s h m).mp test
    let σ : Signs P B₀ := fun q b => decide (u q b.val = -1)
    have eq : signFactors σ = u := by
      funext q b
      by_cases hb : b ∈ B₀
      · simp [signFactors, hb, (fixesAt_iff u b).mp (fix b hb)]
      · rcases signs q b with he | he <;> simp [signFactors, hb, σ, he]
    refine ⟨σ, Subtype.ext ?_⟩
    change rescale (expand (signFactors σ)) = rescale (expand u)
    rw [eq]

theorem card_fixedMaps (P : Plan) (s : P.scale) (h : P.target) (B₀ : Finset P.radius) :
    Nat.card (FixedMaps P s h B₀) =
      2 ^ (Fintype.card P.flavour * (Fintype.card P.radius - B₀.card)) := by
  classical
  rw [← Nat.card_congr (signsEquiv P s h B₀)]
  unfold Signs
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl (fun b => b ∈ B₀),
    Fintype.card_coe, ← pow_mul, Nat.mul_comm]

theorem count_A5_A6 (s : examplePlan.scale) (h : examplePlan.target) :
    Nat.card (FixedMaps examplePlan s h ∅) = 64 ∧
    Nat.card (FixedMaps examplePlan s h {(0 : Fin 3)}) = 16 := by
  rw [card_fixedMaps, card_fixedMaps]
  change 2 ^ (Fintype.card Bool * (Fintype.card (Fin 3) - (∅ : Finset (Fin 3)).card)) = 64 ∧
    2 ^ (Fintype.card Bool * (Fintype.card (Fin 3) - ({0} : Finset (Fin 3)).card)) = 16
  norm_num

private theorem signMul (x y : Bool) :
    (if x ^^ y then (-1 : ℝˣ) else 1) =
    (if x then -1 else 1) * (if y then -1 else 1) := by
  cases x <;> cases y <;> simp

/-- Composition corresponds to multiplication of the signs, i.e. XOR of the bits. -/
theorem signedMap_comp (s : P.scale) (h : P.target) (σ τ : Signs P B₀) :
    (signedMap s h (fun q b => σ q b ^^ τ q b)).val.act =
      (signedMap s h σ).val.act ∘ (signedMap s h τ).val.act := by
  let ω : Signs P B₀ := fun q b => σ q b ^^ τ q b
  have prod (q : P.flavour) (b : P.radius) :
      signFactors ω q b = signFactors σ q b * signFactors τ q b := by
    by_cases hb : b ∈ B₀
    · simp [signFactors, hb]
    · simp only [signFactors, dite_eq_left hb, ω]
      exact signMul _ _
  have factor (a : Species P) (b : P.radius) :
      expand (signFactors ω) a b =
        expand (signFactors σ) a b * expand (signFactors τ) a b := by
    simp only [expand, prod]
    split <;> simp [mul_comm]
  change (rescale (expand (signFactors ω))).act =
    (rescale (expand (signFactors σ))).act ∘ (rescale (expand (signFactors τ))).act
  funext v
  simp only [Function.comp_apply, Components.act, rescale, factor, mul_inv, Units.val_mul, mul_assoc]

/-- Even with the first radius fixed, another radius can change a nonzero table.
The all-zero input is fixed by this same nonidentity map. -/
theorem A6_moves (s : examplePlan.scale) (h : examplePlan.target) :
    ∃ m : FixedMaps examplePlan s h {(0 : Fin 3)},
      m.val.act ones ≠ ones ∧ m.val.act ⟨0, 0⟩ = ⟨0, 0⟩ := by
  let σ : Signs examplePlan {(0 : Fin 3)} := fun _ _ => true
  refine ⟨signedMap s h σ, ?_, ?_⟩
  · intro e
    have entry := congrArg (fun v : Inputs examplePlan => v.F (false, false) false
      (0 : Fin 3) (1 : Fin 3)) e
    norm_num [signedMap, Components.act, rescale, expand, signFactors, σ, ones] at entry
    exact (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) entry
  · simp [signedMap, Components.act, rescale]
    exact ⟨rfl, rfl⟩

/-- An anchor propagates only with a sign law on the entire connected set. -/
theorem continuous_sign {S : Set ℝ} {f : ℝ → ℝ} (hS : IsPreconnected S)
    (hc : ContinuousOn f S) (law : ∀ b ∈ S, f b ^ 2 = 1)
    (anchor : ∃ a ∈ S, 0 < f a) : ∀ b ∈ S, f b = 1 := by
  obtain ⟨a, ha, pos⟩ := anchor
  intro b hb
  rcases sq_eq_one_iff.mp (law b hb) with eq | eq
  · exact eq
  · have hz : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨by rw [eq]; norm_num, pos.le⟩
    obtain ⟨c, cS, zero⟩ := hS.intermediate_value hb ha hc hz
    have bad := law c cS
    simp [zero] at bad

/-- The connected-domain conclusion for sampled table maps, with the
extension and its pointwise law supplied explicitly. -/
theorem id_of_sign_extension (u : Multipliers P) {S : Set ℝ} (hS : IsPreconnected S)
    (node : P.radius → S) (f : P.flavour → ℝ → ℝ)
    (samples : ∀ q b, f q (node b) = (u q b : ℝ))
    (hc : ∀ q, ContinuousOn (f q) S) (law : ∀ q b, b ∈ S → f q b ^ 2 = 1)
    (anchor : ∀ q, ∃ a ∈ S, 0 < f q a) : (rescale (expand u)).act = id := by
  apply (act_id_iff u).mpr
  intro q b
  apply Units.ext
  rw [← samples]
  exact continuous_sign hS (hc q) (law q) (anchor q) _ (node b).property

end
end TypedCore.FinitePairings
