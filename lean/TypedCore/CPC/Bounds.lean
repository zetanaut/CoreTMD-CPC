module
public import TypedCore.CPC.Recovery
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Finite.Set
public import Mathlib.Tactic.Linarith

/-! Proposition 14 and Theorem 22. Use a least uniform bound to allow
competitors with unbounded error. No finite sample replaces a supremum. -/
@[expose] public section
namespace TypedCore.CPC
open Set Function
variable {A Y : Type*} (o : A → Y) (j : A → ℝ)

def within (a : Y → ℝ) (e : ℝ) := ∀ x, |a (o x) - j x| ≤ e

section Radius
variable [Nonempty A] {M : ℝ} (bd : ∀ x, |j x| ≤ M)
include bd in
theorem radius :
    IsLeast {e | ∃ a, within o j a e}
      (sSup {d | ∃ s t, o s = o t ∧ d = |j s - j t|} / 2) := by
  let gaps := {d | ∃ s t, o s = o t ∧ d = |j s - j t|}
  let E := sSup gaps / 2
  have b : BddAbove gaps := by
    refine ⟨2*M,?_⟩
    rintro _ ⟨s,t,_,rfl⟩
    exact (abs_sub _ _).trans (by linarith [bd s,bd t])
  let F := fun y => {d | ∃ s, o s = y ∧ d = j s - E}
  have bf (y) : BddAbove (F y) := by
    refine ⟨M-E,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact by linarith [(abs_le.mp (bd x)).2]
  constructor
  · refine ⟨fun y => sSup (F y),fun t => ?_⟩
    change |sSup (F (o t)) - j t| ≤ E
    have hm : j t - E ∈ F (o t) := ⟨t,rfl,rfl⟩
    have up : sSup (F (o t)) ≤ j t + E := by
      refine csSup_le ⟨_,hm⟩ ?_
      rintro _ ⟨s,h,rfl⟩
      have w := le_csSup b (show |j s-j t| ∈ gaps from ⟨s,t,h,rfl⟩)
      unfold E
      linarith [(abs_le.mp w).2]
    exact abs_le.mpr ⟨by linarith [le_csSup (bf _) hm],by linarith⟩
  · rintro e ⟨a,ha⟩
    obtain ⟨x⟩ := ‹Nonempty A›
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    refine csSup_le ⟨_,x,x,rfl,rfl⟩ ?_
    rintro _ ⟨s,t,h,rfl⟩
    have l := abs_le.mp (ha s)
    rw [h] at l
    exact abs_le.mpr ⟨by linarith [abs_le.mp (ha t)],by linarith [abs_le.mp (ha t)]⟩

include bd in
theorem slope [MetricSpace Y] {L : ℝ} (hl : 0 ≤ L) :
    IsLeast {e | ∃ a, within o j a e ∧ ∀ y z, |a y-a z| ≤ L * dist y z}
      (sSup {d | ∃ s t, d = |j s-j t| - L*dist (o s) (o t)} / 2) := by
  let gaps := {d | ∃ s t, d = |j s-j t| - L*dist (o s) (o t)}
  let E := sSup gaps / 2
  have b : BddAbove gaps := by
    refine ⟨2*M,?_⟩
    rintro _ ⟨s,t,rfl⟩
    exact (sub_le_self _ (mul_nonneg hl dist_nonneg)).trans
      ((abs_sub _ _).trans (by linarith [bd s,bd t]))
  let F := fun y => range (fun x => j x - E - L*dist y (o x))
  have bf (y) : BddAbove (F y) := by
    refine ⟨M-E,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (sub_le_self _ (mul_nonneg hl dist_nonneg)).trans (by linarith [(abs_le.mp (bd x)).2])
  have lips (y z) : sSup (F y) ≤ sSup (F z) + L*dist y z := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x,rfl⟩
    have h : j x-E-L*dist z (o x) ≤ sSup (F z) := le_csSup (bf z) ⟨x,rfl⟩
    have tri := dist_triangle z y (o x)
    rw [dist_comm z y] at tri
    linarith [mul_le_mul_of_nonneg_left tri hl]
  constructor
  · refine ⟨fun y => sSup (F y),fun t => ?_,fun y z => ?_⟩
    · change |sSup (F (o t)) - j t| ≤ E
      have lo : j t-E-L*dist (o t) (o t) ≤ sSup (F (o t)) := le_csSup (bf _) ⟨t,rfl⟩
      rw [dist_self,mul_zero,sub_zero] at lo
      have up : sSup (F (o t)) ≤ j t + E := by
        refine csSup_le (range_nonempty _) ?_
        rintro _ ⟨s,rfl⟩
        have w := le_csSup b (show |j s-j t| - L*dist (o s) (o t) ∈ gaps from ⟨s,t,rfl⟩)
        rw [dist_comm (o s)] at w
        unfold E
        linarith [le_abs_self (j s-j t)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have rev := lips z y
      rw [dist_comm z] at rev
      exact abs_le.mpr ⟨by linarith,by linarith [lips y z]⟩
  · rintro e ⟨a,ha,lip⟩
    obtain ⟨x⟩ := ‹Nonempty A›
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    refine csSup_le ⟨_,x,x,rfl⟩ ?_
    rintro _ ⟨s,t,rfl⟩
    apply sub_le_iff_le_add.mpr
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (ha s),abs_le.mp (ha t),abs_le.mp (lip (o s) (o t))]
end Radius

section Shift
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J C : A → V)

omit [NormedSpace ℝ V] in
theorem translated (constant : ∀ x y, o x = o y → J x - C x = J y - C y)
    (full : ∀ x c, ∃ t, o t = o x ∧ C t = c) :
    ∃ a : range o → V, ∀ c x, {v | ∃ t, o t = o x ∧ C t = c ∧ J t = v} =
      {a (hit o x) + c} := by
  obtain ⟨a,h,_⟩ := descend (hit_onto o) (fun x => J x - C x)
    (fun _ _ e => constant _ _ (congrArg Subtype.val e))
  refine ⟨a,fun c x => ?_⟩
  rw [h]
  have eq (t) (ht : o t = o x) (hc : C t = c) : J t = J x - C x + c := by
    rw [← constant t x ht,hc,sub_add_cancel]
  ext v
  constructor
  · rintro ⟨t,ht,hc,rfl⟩
    exact eq t ht hc
  · rintro (rfl : v = _)
    obtain ⟨t,ht,hc⟩ := full x c
    exact ⟨t,ht,hc,eq t ht hc⟩

/-- The classifier can be the whole satisfaction set. Ledger and grade are
functions of that set for fixed laws and labels. -/
theorem unbounded_gap [Nontrivial V] {I : Type*} [Finite I]
    (cls : V → I) (a : range o → V) (B : ℝ) :
    ∃ c d, cls c = cls d ∧ B < ‖c - d‖ ∧ ∀ y, B < ‖(a y + c) - (a y + d)‖ := by
  classical
  choose rep hp using hit_onto cls
  obtain ⟨b,hb⟩ := (finite_range (fun i => ‖rep i‖)).bddAbove
  obtain ⟨c,hc⟩ := NormedSpace.exists_lt_norm ℝ V (B+b)
  let d := rep (hit cls c)
  have w : ‖d‖ ≤ b := hb ⟨_,rfl⟩
  have gap : B < ‖c-d‖ := by linarith [norm_sub_norm_le c d]
  refine ⟨c,d,(congrArg Subtype.val (hp (hit cls c))).symm,gap,fun y => ?_⟩
  rwa [add_sub_add_left_eq_sub]

/-- Use the satisfaction set as the finite classifier. The function report
can bundle the assumption ledger with its grade at fixed laws and labels. -/
theorem same_ledger [Nontrivial V] {ι R : Type*} [Finite ι]
    (catalogue : ι → Set A) (report : Set ι → R) (a : range o → V) (B : ℝ) :
    let sat := fun c => {i | {x | C x = c} ⊆ catalogue i}
    ∃ c d, sat c = sat d ∧ report (sat c) = report (sat d) ∧
      ∀ y, B < ‖(a y + c) - (a y + d)‖ := by
  intro sat
  obtain ⟨c,d,h,_,gap⟩ := unbounded_gap o sat a B
  exact ⟨c,d,h,congrArg report h,gap⟩
/-- Theorem 22. Simultaneous full images, singleton target slices and
arbitrary separation at equal reports. The catalogue need only be finite. -/
theorem translated_recoveries [Nontrivial V] [Nonempty A] {ι R : Type*} [Finite ι]
    (constant : ∀ x y, o x = o y → J x - C x = J y - C y)
    (full : ∀ x c, ∃ t, o t = o x ∧ C t = c)
    (catalogue : ι → Set A) (report : Set ι → R) :
    let sat := fun c => {i | {x | C x = c} ⊆ catalogue i}
    (range o).Nonempty ∧ (∀ c, o '' {x | C x = c} = range o) ∧
    ∃ a : range o → V,
      (∀ c (y : range o), {v | ∃ t, o t = y.val ∧ C t = c ∧ J t = v} = {a y + c}) ∧
      ∀ B : ℝ, ∃ c d, sat c = sat d ∧ report (sat c) = report (sat d) ∧
        ∀ y, B < ‖(a y + c) - (a y + d)‖ := by
  intro sat
  obtain ⟨a,ha⟩ := translated o J C constant full
  refine ⟨range_nonempty _,?_,a,?_,fun B => same_ledger o C catalogue report a B⟩
  · intro c
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,e,h⟩ := full x c
    exact ⟨t,h,e⟩
  · rintro c ⟨_,x,rfl⟩
    exact ha c x

end Shift
end TypedCore.CPC
