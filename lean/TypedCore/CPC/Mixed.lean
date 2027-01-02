module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Abel

/-! Mixed affine comparison in arbitrary dimensions. The certificate laws are
field identities, applicable to both rational and real linear maps. -/
@[expose] public section
namespace TypedCore.CPC.Mixed
variable {𝕜 X Y : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y] (L : X →ₗ[𝕜] Y) (d : Y) (m : X →ₗ[𝕜] 𝕜) (c : 𝕜)

theorem inverse : ∃ G : Y →ₗ[𝕜] X, ∀ z, L (G (L z)) = L z := by
  obtain ⟨s,hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨G,hg⟩ := s.exists_extend
  refine ⟨G,fun z => ?_⟩
  have e : G (L z) = s (L.rangeRestrict z) := LinearMap.congr_fun hg (L.rangeRestrict z)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict z))

theorem empty_iff :
    (¬ ∃ z, L z = d) ↔ ∃ h : Y →ₗ[𝕜] 𝕜, (∀ z, h (L z) = 0) ∧ h d = 1 := by
  constructor
  · intro h
    obtain ⟨g,hg,e⟩ := LinearMap.exists_extend_of_notMem
      (0 : LinearMap.range L →ₗ[𝕜] 𝕜) (show d ∉ LinearMap.range L from h) 1
    exact ⟨g,fun z => LinearMap.congr_fun hg (L.rangeRestrict z),e⟩
  · rintro ⟨f,hf,e⟩ ⟨z,rfl⟩
    exact zero_ne_one ((hf z).symm.trans e)

theorem lifts (G : Y →ₗ[𝕜] X) (hg : ∀ z, L (G (L z)) = L z)
    (z₀ : X) (hz : L z₀ = d) (z : X) :
    L z = d ↔ ∃ t, z = z₀ + (t - G (L t)) := by
  constructor
  · intro h
    refine ⟨z-z₀,?_⟩
    rw [map_sub,h,hz,sub_self,map_zero,sub_zero,add_sub_cancel]
  · rintro ⟨t,rfl⟩
    rw [map_add,map_sub,hg,sub_self,add_zero,hz]

/-- Tests in the order of solve_mixed: the origin, then a free
direction, then the common row. -/
theorem branches (G : Y →ₗ[𝕜] X) (hg : ∀ z, L (G (L z)) = L z)
    (hd : L (G d) = d) :
    (m (G d) + c ≠ 0) ∨
    (∃ t, L (G d + (t-G (L t))) = d ∧ m (G d + (t-G (L t))) + c ≠ 0) ∨
    ((m.comp G).comp L = m ∧ (m.comp G) d + c = 0) := by
  by_cases h : m (G d) + c = 0
  · right
    by_cases e : ∀ t, m (G (L t)) = m t
    · exact Or.inr ⟨LinearMap.ext e,h⟩
    push Not at e
    obtain ⟨t,ht⟩ := e
    refine Or.inl ⟨t,(lifts L d G hg _ hd _).mpr ⟨_,rfl⟩,?_⟩
    rw [map_add,map_sub,add_right_comm,h,zero_add]
    exact sub_ne_zero.mpr (Ne.symm ht)
  · exact Or.inl h

theorem certificates :
    (∃ h : Y →ₗ[𝕜] 𝕜, (∀ z, h (L z) = 0) ∧ h d = 1) ∨
    ∃ (G : Y →ₗ[𝕜] X) (z₀ : X), (∀ z, L (G (L z)) = L z) ∧ L z₀ = d ∧
      ((∃ w : Y →ₗ[𝕜] 𝕜, w.comp L = m ∧ w d + c = 0) ∨
       ∃ z, L z = d ∧ m z + c ≠ 0) := by
  by_cases h : ∃ z, L z = d
  · obtain ⟨z,rfl⟩ := h
    obtain ⟨G,hg⟩ := inverse L
    refine Or.inr ⟨G,G (L z),hg,hg z,?_⟩
    rcases branches L (L z) m c G hg (hg z) with a | ⟨t,b,e⟩ | f
    · exact Or.inr ⟨_,hg z,a⟩
    · exact Or.inr ⟨_,b,e⟩
    · exact Or.inl ⟨_,f⟩
  · exact Or.inl ((empty_iff L d).mp h)

theorem agreement (w : Y →ₗ[𝕜] 𝕜) (hw : w.comp L = m) (hc : w d + c = 0)
    (z : X) (h : L z = d) : m z + c = 0 := by
  rw [← hw,LinearMap.comp_apply,h,hc]

theorem common_rule {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    (u : Z →ₗ[𝕜] Y) (v : Z →ₗ[𝕜] 𝕜) (b : Y) (e : 𝕜)
    (w : Y →ₗ[𝕜] 𝕜) (rows : ∀ x y, w (L x - u y) = m x - v y)
    (off : w (b-d) + (c-e) = 0) :
    (∀ x, w (L x + d) + c - w d = m x + c) ∧
    (∀ y, w (u y + b) + c - w d = v y + e) := by
  constructor
  · intro x
    have a := rows x 0
    simp only [map_zero,sub_zero] at a
    rw [map_add,a]
    abel
  · intro y
    have a := rows 0 y
    simp only [map_zero,zero_sub,map_neg,neg_inj] at a
    rw [map_sub] at off
    rw [map_add,a]
    calc
      _ = v y + e + (w b - w d + (c-e)) := by abel
      _ = _ := by rw [off,add_zero]

/-- Read the certificate from a reduced augmented array. U records the
invertible row operations and P retains exactly the pivot rows. The pivot
columns give U L G = P U. No numerical rank tolerance enters the test. -/
theorem reduced (U : Y ≃ₗ[𝕜] Y) (P : Y →ₗ[𝕜] Y) (G : Y →ₗ[𝕜] X)
    (pivots : ∀ y, U (L (G y)) = P (U y))
    (zeros : ∀ z, P (U (L z)) = U (L z)) :
    (∀ z, L (G (L z)) = L z) ∧
    ((∃ z, L z = d) ↔ P (U d) = U d) ∧
    (P (U d) = U d → L (G d) = d) := by
  have lift (h : P (U d) = U d) := U.injective ((pivots d).trans h)
  refine ⟨fun z => U.injective ((pivots _).trans (zeros z)),⟨?_,fun h => ⟨_,lift h⟩⟩,lift⟩
  rintro ⟨z,rfl⟩
  exact zeros z

theorem zero_row (h : Y →ₗ[𝕜] 𝕜) (ann : ∀ z, h (L z) = 0) (nz : h d ≠ 0) :
    let w := (h d)⁻¹ • h
    (∀ z, w (L z) = 0) ∧ w d = 1 := by
  exact ⟨fun z => by simp [ann],by simp [nz]⟩
end TypedCore.CPC.Mixed
