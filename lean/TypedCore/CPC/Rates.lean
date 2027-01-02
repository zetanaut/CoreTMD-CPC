module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Theorem 16 and Proposition 23. Each vector yᵢ is embedded in the
stacked data space with zeroes in the other slots. The exponent aᵢ is −τᵢ. -/
@[expose] public section
open Set Function Real Filter Topology
namespace TypedCore.CPC.Rates
noncomputable section
variable {ι X V : Type*}

private theorem finite_cover (P : ℝ → Prop) (n : ℕ)
    (b : ∀ Z : Finset ℝ, (∀ x ∈ Z, P x) → Z.card < n) :
    ∃ Z : Finset ℝ, Z.card < n ∧ ∀ x, P x → x ∈ Z := by
  by_cases h : Set.Finite {x | P x}
  · exact ⟨h.toFinset,b _ fun x hx => h.mem_toFinset.mp hx,fun x hx => h.mem_toFinset.mpr hx⟩
  · obtain ⟨Z,hZ,e⟩ := Set.Infinite.exists_subset_card_eq h n
    exact False.elim ((b Z fun _ hx => hZ hx).ne e)

/-- Divide out the first exponential. Rolle's theorem then removes one term. -/
theorem roots (u : Finset ι) (a c : ι → ℝ) (ha : InjOn a ↑u)
    (hc : ∃ i ∈ u, c i ≠ 0) (Z : Finset ℝ)
    (zero : ∀ x ∈ Z, ∑ i ∈ u, c i * exp (a i * x) = 0) : Z.card < u.card := by
  classical
  induction u using Finset.induction_on generalizing a c Z with
  | empty => simp at hc
  | @insert i u hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    by_cases nz : ∃ j ∈ u, c j ≠ 0
    · let b := fun j => a j - a i
      let d := fun j => c j * b j
      let F := fun x => c i + ∑ j ∈ u, c j * exp (b j * x)
      let G := fun x => ∑ j ∈ u, d j * exp (b j * x)
      have hb : InjOn b ↑u := by
        intro x hx y hy eq
        exact ha (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) (sub_left_inj.mp eq)
      have hd : ∃ j ∈ u, d j ≠ 0 := by
        obtain ⟨j,hj,n⟩ := nz
        refine ⟨j,hj,mul_ne_zero n (sub_ne_zero.mpr ?_)⟩
        intro e
        exact hi ((ha (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) e) ▸ hj)
      obtain ⟨W,hw,cover⟩ := finite_cover (fun x => G x = 0) u.card (ih b d hb hd)
      have zf (x) (hx : x ∈ Z) : F x = 0 := by
        have h := zero x hx
        rw [Finset.sum_insert hi] at h
        apply (mul_eq_zero.mp (show F x * exp (a i*x) = 0 from ?_)).resolve_right
          (exp_pos _).ne'
        unfold F
        rw [add_mul,Finset.sum_mul,← h]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc,← exp_add]
        unfold b
        ring_nf
      have der (x) : HasDerivAt F (G x) x := by
        unfold F G
        apply HasDerivAt.const_add
        apply HasDerivAt.fun_sum
        intro j _
        have e := (((hasDerivAt_id' x).const_mul (b j)).exp).const_mul (c j)
        convert e using 1
        unfold d
        ring
      have bound : Z.card ≤ W.card + 1 := by
        refine Finset.card_le_of_interleaved fun x hx y hy hxy _ => ?_
        obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero hxy
          (show Continuous F from continuous_iff_continuousAt.mpr fun t => (der t).continuousAt).continuousOn
          ((zf x hx).trans (zf y hy).symm) (fun t _ => der t)
        exact ⟨z,cover z he,hz⟩
      omega
    · have ci : c i ≠ 0 := by
        obtain ⟨j,hj,n⟩ := hc
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact n
        · exact (nz ⟨j,hj,n⟩).elim
      have no : Z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h := zero x hx
        rw [Finset.sum_insert hi, Finset.sum_eq_zero
          (fun j hj => mul_eq_zero_of_left (by by_contra w; exact nz ⟨j,hj,w⟩) _),add_zero] at h
        exact mul_ne_zero ci (exp_pos _).ne' h
      simp [no]

variable [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]
variable (L : X →ₗ[ℝ] V)

theorem row_test (y : V) :
    (∃ f, L f = y) ↔ ∀ w : V →ₗ[ℝ] ℝ, (∀ f, w (L f) = 0) → w y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ w h
    exact h x
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range L) y).mp
    exact fun w hw => h w fun x => (Submodule.mem_dualAnnihilator w).mp hw _ ⟨x,rfl⟩

theorem rate_bound [Fintype ι] (a : ι → ℝ) (ha : Injective a) (y : ι → V) :
    let ok := fun k => ∃ f, L f = ∑ i, exp (a i*k) • y i
    (∀ k, ok k) ∨ ∃ Z : Finset ℝ, Z.card < Fintype.card ι ∧ ∀ k, ok k → k ∈ Z := by
  intro ok
  by_cases h : ∀ k, ok k
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨k,hk⟩ := h
  unfold ok at hk
  rw [row_test] at hk
  push Not at hk
  obtain ⟨w,hw,ne⟩ := hk
  have nz : ∃ i ∈ Finset.univ, w (y i) ≠ 0 := by
    by_contra no
    apply ne
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => by
      rw [map_smul,show w (y i) = 0 by by_contra e; exact no ⟨i,hi,e⟩,smul_zero]
  apply finite_cover
  intro Z z
  apply roots Finset.univ a (fun i => w (y i)) ha.injOn nz
  intro x hx
  obtain ⟨f,hf⟩ := z x hx
  have e := hw f
  rw [hf,map_sum] at e
  simpa only [map_smul,smul_eq_mul,mul_comm] using e

/-- In two groups, a common row is a relation on the stacked space.
Here u,v are the two projections of an attained lift L f at the true rate. -/
theorem two_groups (u v : V) (att : ∃ f, L f = u+v) (a b : ℝ) (hab : a ≠ b) :
    (∀ δ : ℝ, (∃ f, L f = exp (a*δ) • u + exp (b*δ) • v) → δ = 0) ↔
      ∃ w : V →ₗ[ℝ] ℝ, (∀ f, w (L f) = 0) ∧ w u ≠ 0 := by
  have rel (w : V →ₗ[ℝ] ℝ) (hw : ∀ f, w (L f) = 0) : w v = -w u := by
    have h := (row_test L _).mp att w hw
    rw [map_add] at h
    linarith
  constructor
  · intro uniq
    by_contra h
    push Not at h
    apply one_ne_zero (uniq 1 ((row_test L _).mpr ?_))
    intro w hw
    simp [map_add,map_smul,rel w hw,h w hw]
  · rintro ⟨w,hw,n⟩ δ h
    have e := (row_test L _).mp h w hw
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,rel w hw,mul_neg,← sub_eq_add_neg,
      ← sub_mul] at e
    exact (mul_eq_zero.mp (show (a-b)*δ = 0 by
      rw [sub_mul,sub_eq_zero]
      exact exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right n)))).resolve_left
        (sub_ne_zero.mpr hab)


/-- An explicit sharp family. Take the prediction subspace spanned by the
trial columns for any prescribed s−1 distinct rates. Each slot datum is one. -/
theorem sharp [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : Injective a)
    (Z : Finset ℝ) (sz : Z.card + 1 = Fintype.card ι) :
    let v := fun k => ∑ i, exp (a i*k) • (Pi.single i (1:ℝ) : ι → ℝ)
    let U := Submodule.span ℝ (v '' (Z : Set ℝ))
    ∀ k, v k ∈ U ↔ k ∈ Z := by
  classical
  intro v U
  have small : U < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    have eq : U = Submodule.span ℝ (↑(Z.image v) : Set (ι → ℝ)) := by
      rw [Finset.coe_image]
    rw [eq,Module.finrank_pi]
    exact lt_of_le_of_lt ((finrank_span_finset_le_card (R := ℝ) (Z.image v)).trans
      Finset.card_image_le) (by omega)
  obtain ⟨w,hw,ker⟩ := U.exists_le_ker_of_lt_top small
  let c := fun i => w (Pi.single i 1)
  have nz : ∃ i ∈ Finset.univ, c i ≠ 0 := by
    by_contra h
    apply hw
    apply LinearMap.ext
    intro x
    change w x = 0
    rw [← Finset.univ_sum_single x,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have e : c i = 0 := by by_contra n; exact h ⟨i,hi,n⟩
    have s : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i (1:ℝ) := by
      ext j
      by_cases eq : j = i <;> simp [eq]
    rw [s,map_smul,show w (Pi.single i 1) = 0 from e,smul_zero]
  have inside (k) (hk : k ∈ Z) : v k ∈ U := Submodule.subset_span ⟨k,hk,rfl⟩
  refine fun k => ⟨fun hk => ?_,inside k⟩
  by_contra no
  have b := roots Finset.univ a c ha.injOn nz (insert k Z) (by
    intro x hx
    have m : v x ∈ U := by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hk
      · exact inside x h
    have e : w (v x) = 0 := ker m
    unfold v at e
    rw [map_sum] at e
    simpa only [c,map_smul,smul_eq_mul,mul_comm] using e)
  rw [Finset.card_insert_of_notMem no,sz,Finset.card_univ] at b
  exact lt_irrefl _ b

/-- Proposition 23 after cancelling the fixed DY factors. Only the null
space of the projection matters. Each uᵢ is the i-th slot of the signal. -/
theorem flavor [Fintype ι] (a : ι → ℝ) (y : ι → V)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (π : V →ₗ[ℝ] W)
    (ker : ∀ z, π z = 0 ↔ ∃ f, L f = z) :
    let D := fun t => ∑ i, exp (a i*t) • y i
    (∀ t, (∃ f, L f = D t) ↔ π (D t) = 0) ∧
    (Surjective L → ∀ t, ∃ f, L f = D t) ∧
    (π (∑ i, a i • y i) ≠ 0 → ∀ᶠ t in 𝓝[≠] (0:ℝ), ¬ ∃ f, L f = D t) := by
  intro D
  refine ⟨fun t => (ker _).symm,fun h t => h _,fun h => ?_⟩
  have der : HasDerivAt (fun t => π (D t)) (π (∑ i, a i • y i)) 0 := by
    simp only [D,map_sum,map_smul]
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul (a i)).exp).smul_const (π (y i)))
  exact (der.eventually_ne (c := 0) h).mono fun t ht hsol => ht ((ker _).mpr hsol)
/-- The fixed-energy test after division by the known nonzero factors.
The pair set may contain arbitrary off-diagonal rows. Each diagonal
is required. Both SIDIS and DY use the same proton multipliers. -/
def preserves (pairs : ι → ι → Prop) (r A S g g' : ι → ℝ) (t : ℝ) : Prop :=
  ∃ r' : ι → ℝ, (∀ i, 0 < r' i) ∧
    (∀ i j, pairs i j →
      (r' i * exp (A i * t)) * (r' j * exp (A j * t)) = r i * r j) ∧
    ∀ i, r' i * exp (S i * t) * g' i = r i * g i

theorem cancel_pairs (pairs : ι → ι → Prop) (diag : ∀ i, pairs i i)
    (r A S g g' : ι → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) :
    preserves pairs r A S g g' t ↔ g' = fun i => exp ((A i - S i)*t) * g i := by
  have sidis (i : ι) (p : ℝ) (hp : 0 < p) (h : p * exp (A i*t) = r i) :
      p * exp (S i*t) * g' i = r i * g i ↔ g' i = exp ((A i-S i)*t) * g i := by
    rw [← h]
    have e : exp (S i*t) * exp ((A i-S i)*t) = exp (A i*t) := by
      rw [← exp_add]
      ring_nf
    rw [← e, ← mul_assoc p, mul_assoc (p * exp (S i*t)),
      mul_right_inj' (mul_pos hp (exp_pos (S i*t))).ne']
  constructor
  · rintro ⟨r',pos,dy,eq⟩
    funext i
    have h := dy i i (diag i)
    have he : r' i * exp (A i*t) = r i := by
      nlinarith [mul_pos (pos i) (exp_pos (A i*t)),hr i]
    exact (sidis i _ (pos i) he).mp (eq i)
  · intro h
    let r' := fun i => r i / exp (A i*t)
    have pos (i) : 0 < r' i := div_pos (hr i) (exp_pos _)
    have he (i) : r' i * exp (A i*t) = r i := div_mul_cancel₀ _ (exp_pos _).ne'
    exact ⟨r',pos,fun i j _ => by rw [he,he],
      fun i => (sidis i _ (pos i) (he i)).mpr (congrFun h i)⟩

/-- Proposition 23 from the joint response equations. Only the kernel of
the supplied projector is used. No independent shift is allowed per row. -/
theorem flavor_responses [Fintype ι] (L' : X →ₗ[ℝ] (ι → ℝ))
    (pairs : ι → ι → Prop) (diag : ∀ i, pairs i i)
    (r A S : ι → ℝ) (hr : ∀ i, 0 < r i) (d : X)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (π : (ι → ℝ) →ₗ[ℝ] W)
    (ker : ∀ z, π z = 0 ↔ ∃ f, L' f = z) :
    let ok := fun t => ∃ d', preserves pairs r A S (L' d) (L' d') t
    ok 0 ∧ (∀ t, ok t ↔ π (fun i => exp ((A i - S i)*t) * L' d i) = 0) ∧
    (Surjective L' → ∀ t, ok t) ∧
    (π (fun i => (A i - S i) * L' d i) ≠ 0 → ∀ᶠ t in 𝓝[≠] (0:ℝ), ¬ok t) := by
  classical
  intro ok
  let a := fun i => A i - S i
  let y : ι → ι → ℝ := fun i => Pi.single i (L' d i)
  have embed (c : ι → ℝ) : ∑ i, c i • y i = fun i => c i * L' d i := by
    funext i
    simp [Finset.sum_apply, y, Pi.single_apply]
  have eq (t) : ok t ↔ ∃ f, L' f = fun i => exp (a i*t) * L' d i :=
    exists_congr fun f => cancel_pairs pairs diag r A S (L' d) (L' f) hr t
  refine ⟨(eq 0).mpr ⟨d,by simp⟩,fun t => (eq t).trans (ker _).symm,
    fun h t => (eq t).mpr (h _),?_⟩
  intro h
  have ne : π (∑ i, a i • y i) ≠ 0 := by rw [embed]; exact h
  apply ((flavor L' a y π ker).2.2 ne).mono
  intro t ht hsol
  apply ht
  change ∃ f, L' f = ∑ i, exp (a i*t) • y i
  rw [embed (fun i => exp (a i*t))]
  exact (eq t).mp hsol

end
end TypedCore.CPC.Rates
