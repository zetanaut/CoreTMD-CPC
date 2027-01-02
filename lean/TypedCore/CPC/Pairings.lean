import TypedCore.Sector.ChargeSigns

/-! Theorem 5. Extend the finite table test to independent SIDIS weights
and arbitrary reindexings of ensembles. -/
open TypedCore.FinitePairings
namespace TypedCore.CPC
noncomputable section
universe u
theorem ensemble {V W : Type u} (T : ∀ I : Type u, (I → V) → I → W) :
    (∀ (I J : Type u) (j : J → I) (x : I → V), T J (x ∘ j) = T I x ∘ j) ↔
      ∃! t : V → W, ∀ I x, T I x = t ∘ x := by
  constructor
  · intro h
    refine ⟨T V id,fun I x => h V I x id,fun t ht => ?_⟩
    exact (ht V id).symm
  · rintro ⟨t,h,_⟩ I J j x
    rw [h,h]
    rfl

variable {P : Plan} {w : Species P → P.radius → ℝ}
theorem weighted_iff (nw : ∀ a b, w a b ≠ 0) (m : Components P) (s : P.scale) :
    WeightedSIDIS m w ↔ PreservesSIDIS m s := by
  constructor
  · intro h v k d x z b
    unfold sidis
    exact Finset.sum_congr rfl fun a _ => congrArg (P.weight .sidis s b a.1 * ·)
      (weighted_product nw h a k d x z b (v.F a k) (v.D d a))
  · intro h v k d x z b
    exact Finset.sum_congr rfl fun a _ => congrArg (w a b * ·)
      (sidis_product h a k d x z b (v.F a k) (v.D d a))

theorem classify_tables (nw : ∀ a b, w a b ≠ 0) (m : Components P)
    (s : P.scale) (h : P.target) :
    WeightedSIDIS m w ∧ PreservesDYAt m s h ↔
      ∃! u : Multipliers P, m = rescale (expand u) := by
  rw [weighted_iff nw m s,self_maps_iff]

theorem multiplier_comp (u v : Multipliers P) :
    (rescale (expand (u*v))).act = (rescale (expand u)).act ∘ (rescale (expand v)).act := by
  have factor (a : Species P) (b : P.radius) :
      expand (u*v) a b = expand u a b * expand v a b := by
    simp only [expand,Pi.mul_apply]
    split <;> simp [mul_comm]
  funext x
  simp only [Function.comp_apply,Components.act,rescale,factor,mul_inv,Units.val_mul,mul_assoc]

theorem multiplier_unit (P : Plan) :
    (rescale (expand (1 : Multipliers P))).act = id := by
  funext x
  simp [Components.act,rescale,expand]

theorem multiplier_inverse (u : Multipliers P) :
    Function.LeftInverse (rescale (expand u⁻¹)).act (rescale (expand u)).act ∧
    Function.RightInverse (rescale (expand u⁻¹)).act (rescale (expand u)).act := by
  constructor
  · intro x
    exact congrFun (show (rescale (expand u⁻¹)).act ∘ (rescale (expand u)).act = id by
      rw [← multiplier_comp,inv_mul_cancel,multiplier_unit]) x
  · intro x
    exact congrFun (show (rescale (expand u)).act ∘ (rescale (expand u⁻¹)).act = id by
      rw [← multiplier_comp,mul_inv_cancel,multiplier_unit]) x

end
end TypedCore.CPC
