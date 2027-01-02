/-
SPEC Part F: labels, ledgers and grades.

Every declaration that carries a SPEC ID says so in its docstring.
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WithBot
import TypedCore.Constraint
import TypedCore.Contextual

namespace TypedCore

universe u v w

/-! ### D-F1: status labels -/

/-- D-F1. The default chain of status labels, from most to least justified. (Constructor names
are capitalised because `exact`, `theorem` and `assumption` are Lean keywords.) -/
inductive Status
  /-- operator identity or exact symmetry -/
  | Exact
  /-- all-order theorem in the declared regime -/
  | Theorem
  /-- finite-order matching relation at the declared accuracy -/
  | Matching
  /-- holds under a stated hypothesis; includes scheme-tagged statements -/
  | Conditional
  /-- phenomenological assumption -/
  | Assumption
  deriving DecidableEq, Repr

namespace Status

/-- The position of a label in the chain. -/
def rank : Status → ℕ
  | Exact => 0
  | Theorem => 1
  | Matching => 2
  | Conditional => 3
  | Assumption => 4

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- D-F1. The labels form a chain. -/
instance : LinearOrder Status := LinearOrder.lift' rank rank_injective

theorem le_iff_rank {a b : Status} : a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl

/-- D-F1. The chain has a least element, `Exact`. -/
instance : OrderBot Status where
  bot := Exact
  bot_le a := Nat.zero_le a.rank

/-- D-F1. The chain is finite. -/
instance : Fintype Status where
  elems := {Exact, Theorem, Matching, Conditional, Assumption}
  complete a := by cases a <;> decide

/-- `Assumption` is the top of the chain. -/
theorem le_assumption (a : Status) : a ≤ Assumption := by cases a <;> decide

theorem exact_lt_theorem : Exact < Theorem := by decide
theorem theorem_lt_matching : Theorem < Matching := by decide
theorem matching_lt_conditional : Matching < Conditional := by decide
theorem conditional_lt_assumption : Conditional < Assumption := by decide

end Status

/-! ### D-F2, D-F3: labelled catalogues, ledgers, grade -/

/-- D-F2 after the situation and labels have been fixed. `Req` selects catalogue laws
for the original sector API. The full lawful set `K` in `entailed` and `gradeAt` may
also enforce axioms outside this catalogue. -/
structure LabelledCatalogue (I : Type v) (X : Type u) (Λ : Type w) where
  /-- the generators -/
  g : Catalogue I X
  /-- the status label of each generator -/
  label : I → Λ
  /-- the catalogue laws used by the original sector API -/
  Req : Set I

/-- D-F3. Evidence levels for an inclusion `h(Θ) ⊆ g_i`. -/
inductive Evidence
  | byConstruction
  | proved
  | certified
  | sampled
  | unknown
  deriving DecidableEq, Repr

/-- D-F3. The reported status of a required law. -/
inductive LawStatus
  /-- the law holds, at the given evidence level -/
  | holds (e : Evidence)
  /-- the law could not be established -/
  | notEstablished
  /-- the law fails, with a witness -/
  | violated
  deriving DecidableEq, Repr

namespace LabelledCatalogue

variable {I : Type v} {X : Type u} {Λ : Type w} {Θ : Type*} (Γ : LabelledCatalogue I X Λ)

/-- The type `g_Req` cut out by the required generators. -/
def required : Set X := Γ.g.type Γ.Req

/-- D-F3 (law ledger). The required law `i` holds for the model `h`. -/
def LawHolds (h : Θ → X) (i : I) : Prop := i ∈ Γ.g.satisfied h

/-- Legacy name for violation of a catalogue law. The family still has its D-E2
principal type and D-F3 grade. -/
def TypeFailure (h : Θ → X) : Prop := ∃ i ∈ Γ.Req, ¬ Γ.LawHolds h i

/-- Legacy name for satisfaction of every law in `Req`. -/
def WellTyped (h : Θ → X) : Prop := Γ.Req ⊆ Γ.g.satisfied h

theorem wellTyped_iff_not_typeFailure (h : Θ → X) : Γ.WellTyped h ↔ ¬ Γ.TypeFailure h := by
  simp only [WellTyped, TypeFailure, LawHolds, Set.subset_def, not_exists, not_and, not_not]

theorem wellTyped_iff_range_subset (h : Θ → X) : Γ.WellTyped h ↔ Set.range h ⊆ Γ.required :=
  (Γ.g.range_subset_type_iff).symm

/-- D-F3 (law ledger). A law may be reported as violated only with a witness: a parameter value
at which the model leaves `g_i`. This is the same as `i ∉ S_h`. -/
theorem not_lawHolds_iff_witness (h : Θ → X) (i : I) :
    ¬ Γ.LawHolds h i ↔ ∃ θ, h θ ∉ Γ.g i := by
  simp only [LawHolds, Catalogue.mem_satisfied, Set.range_subset_iff, not_forall]

/-- D-F3 (law ledger). A reported law status is sound for a model when `holds` is reported
only if the inclusion holds and `violated` only if there is a witness. `notEstablished` claims
nothing. (Whether the stated evidence level was actually reached is an obligation on the tool
and is not expressible here.) -/
def LawStatus.SoundFor (h : Θ → X) (i : I) : LawStatus → Prop
  | .holds _ => Γ.LawHolds h i
  | .notEstablished => True
  | .violated => ∃ θ, h θ ∉ Γ.g i

/-- D-F3. A witnessed violation refutes satisfaction of the catalogue laws. -/
theorem typeFailure_of_violated {h : Θ → X} {i : I} (hi : i ∈ Γ.Req)
    (hv : LawStatus.SoundFor Γ h i .violated) : Γ.TypeFailure h :=
  ⟨i, hi, (Γ.not_lawHolds_iff_witness h i).2 hv⟩

/-- D-F3 (law ledger). The law `i` is secured through the sufficient constraint `k`: the model
satisfies `g_k` and `g_k ⊆ g_i`. The ledger records `k`. -/
def SecuredBy (h : Θ → X) (i k : I) : Prop := k ∈ Γ.g.satisfied h ∧ Γ.g k ⊆ Γ.g i

theorem SecuredBy.lawHolds {h : Θ → X} {i k : I} (hk : Γ.SecuredBy h i k) : Γ.LawHolds h i :=
  Set.Subset.trans hk.1 hk.2

/-- D-F2. `W` consists of all generators entailed by the fixed joint lawful set `K`. -/
def entailed (K : Set X) : Set I := {i | K ⊆ Γ.g i}

/-- D-F2. A counterexample to entailment must satisfy the whole frame. -/
theorem not_entailed_iff_witness {K : Set X} {i : I} :
    i ∉ Γ.entailed K ↔ ∃ x ∈ K, x ∉ Γ.g i := Set.not_subset

/-- D-F2. If the frame is inconsistent, all entailments are vacuous. -/
theorem entailed_empty : Γ.entailed ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ => Set.empty_subset _

/-- D-F3. The additional restrictions in `S` relative to the fixed lawful set `K`. -/
def asmAt (K : Set X) (S : Set I) : Set I := S \ Γ.entailed K

/-- Specialization to a frame cut out by the catalogue laws alone. -/
def asmOf (S : Set I) : Set I := Γ.asmAt Γ.required S

/-- D-F3. The assumption ledger for `K = Γ.required`. -/
def asm (h : Θ → X) : Set I := Γ.asmOf (Γ.g.satisfied h)

theorem mem_asm {h : Θ → X} {i : I} :
    i ∈ Γ.asm h ↔ i ∈ Γ.g.satisfied h ∧ ¬ Γ.required ⊆ Γ.g i := Iff.rfl

theorem asmOf_mono {S S' : Set I} (hS : S ⊆ S') : Γ.asmOf S ⊆ Γ.asmOf S' :=
  fun _ hi => ⟨hS hi.1, hi.2⟩

/-- A required generator is never an assumption. -/
theorem not_mem_asmOf_of_mem_req {S : Set I} {i : I} (hi : i ∈ Γ.Req) : i ∉ Γ.asmOf S :=
  fun h => h.2 (Γ.g.type_subset_generator hi)

section Grade

variable [Finite I] [SemilatticeSup Λ] [OrderBot Λ]

/-- D-F3. `B(J)` joins fixed labels directly, including on incomplete ledger bounds. -/
noncomputable def joinLabels (J : Set I) : Λ := (Set.toFinite J).toFinset.sup Γ.label

theorem joinLabels_le_iff {J : Set I} {t : Λ} :
    Γ.joinLabels J ≤ t ↔ ∀ i ∈ J, Γ.label i ≤ t := by
  simp only [joinLabels, Finset.sup_le_iff, Set.Finite.mem_toFinset]

theorem joinLabels_mono {J J' : Set I} (hJ : J ⊆ J') :
    Γ.joinLabels J ≤ Γ.joinLabels J' :=
  Γ.joinLabels_le_iff.2 fun i hi => Γ.joinLabels_le_iff.1 le_rfl i (hJ hi)

/-- D-F3. Grade of the satisfied indices `S` at the joint lawful set `K`. -/
noncomputable def gradeAt (K : Set X) (S : Set I) : Λ := Γ.joinLabels (Γ.asmAt K S)

/-- Specialization to the frame generated by `Req`. -/
noncomputable def gradeOf (S : Set I) : Λ := Γ.gradeAt Γ.required S

/-- D-F3 (grade). `grade(h) = ⋁_{i ∈ Asm_h} ℓ_i`, the least element if `Asm_h` is empty. -/
noncomputable def grade (h : Θ → X) : Λ := Γ.gradeOf (Γ.g.satisfied h)

theorem gradeOf_le_iff {S : Set I} {t : Λ} : Γ.gradeOf S ≤ t ↔ ∀ i ∈ Γ.asmOf S, Γ.label i ≤ t :=
  Γ.joinLabels_le_iff

theorem label_le_gradeOf {S : Set I} {i : I} (hi : i ∈ Γ.asmOf S) : Γ.label i ≤ Γ.gradeOf S :=
  (Γ.gradeOf_le_iff).1 le_rfl i hi

/-- D-F3. The grade is the least upper bound of the labels in the assumption ledger. -/
theorem grade_le_iff {h : Θ → X} {t : Λ} : Γ.grade h ≤ t ↔ ∀ i ∈ Γ.asm h, Γ.label i ≤ t :=
  Γ.gradeOf_le_iff

theorem label_le_grade {h : Θ → X} {i : I} (hi : i ∈ Γ.asm h) : Γ.label i ≤ Γ.grade h :=
  Γ.label_le_gradeOf hi

/-- D-F3. The grade is the least element when the assumption ledger is empty. -/
theorem grade_eq_bot {h : Θ → X} (he : Γ.asm h = ∅) : Γ.grade h = ⊥ := by
  refine le_bot_iff.1 ((Γ.grade_le_iff).2 fun i hi => ?_)
  rw [he] at hi
  exact absurd hi (Set.notMem_empty i)

/-- A grade computed from fewer established inclusions is a lower bound on the grade computed
from more. See `QUESTIONS.md`, item Q-1. -/
theorem gradeOf_mono {S S' : Set I} (hS : S ⊆ S') : Γ.gradeOf S ≤ Γ.gradeOf S' :=
  (Γ.gradeOf_le_iff).2 fun _ hi => Γ.label_le_gradeOf (Γ.asmOf_mono hS hi)

/-- Lower bound on the grade from established inclusions: if every inclusion in `S` holds for
`h`, the grade computed from `S` is at most the grade of `h`. -/
theorem gradeOf_le_grade {h : Θ → X} {S : Set I} (hS : S ⊆ Γ.g.satisfied h) :
    Γ.gradeOf S ≤ Γ.grade h :=
  Γ.gradeOf_mono hS

/-- Upper bound on the grade from refuted inclusions: if every generator outside `S'` fails
for `h`, the grade of `h` is at most the grade computed from `S'`. -/
theorem grade_le_gradeOf {h : Θ → X} {S' : Set I} (hS' : Γ.g.satisfied h ⊆ S') :
    Γ.grade h ≤ Γ.gradeOf S' :=
  Γ.gradeOf_mono hS'

/-- D-F3. The identity family adds no restriction to any lawful baseline. -/
theorem gradeAt_id (K : Set X) : Γ.gradeAt K (Γ.g.satisfied id) = ⊥ := by
  refine le_bot_iff.1 (Γ.joinLabels_le_iff.2 fun i hi => ?_)
  exact (hi.2 fun x _ => hi.1 ⟨x, rfl⟩).elim

end Grade

/-- T-F1 (soundness of a reported type). If `S ⊆ S_h` then `h` factors through `g_S` and
`type(h) ⊆ g_S`. -/
theorem reported_type_sound (h : Θ → X) (S : Set I) (hS : S ⊆ Γ.g.satisfied h) :
    Set.range h ⊆ Γ.g.type S ∧ Γ.g.principalType h ⊆ Γ.g.type S :=
  ⟨(Γ.g.range_subset_type_iff).2 hS, Γ.g.type_anti hS⟩

/-- D-F3. A report: the inclusions a tool places in `S_h`, each with an evidence level, and the
generators it has refuted with a witness. -/
structure Report (I : Type v) where
  /-- the generators reported as satisfied -/
  established : Set I
  /-- the evidence level of each reported inclusion -/
  evidence : I → Evidence
  /-- the generators reported as not satisfied, each with a witness -/
  refuted : Set I

/-- A report is sound for a model when every reported inclusion holds and every refuted
generator fails. -/
def Report.Sound (ρ : Report I) (h : Θ → X) : Prop :=
  ρ.established ⊆ Γ.g.satisfied h ∧ ∀ i ∈ ρ.refuted, i ∉ Γ.g.satisfied h

/-- T-F1 (1) for reports: the type of a sound report is never too strong. -/
theorem Report.type_sound {ρ : Report I} {h : Θ → X} (hρ : ρ.Sound Γ h) :
    Set.range h ⊆ Γ.g.type ρ.established ∧ Γ.g.principalType h ⊆ Γ.g.type ρ.established :=
  Γ.reported_type_sound h ρ.established hρ.1

/-- D-F3. `S⁺ ∩ W⁻` consists of established restrictions with lawful counterexamples. -/
def Report.asmLower (ρ : Report I) (Wneg : Set I) : Set I := ρ.established ∩ Wneg

/-- D-F3. Exclude refuted restrictions and known consequences of the frame. -/
def Report.asmUpper (ρ : Report I) (Wpos : Set I) : Set I := (ρ.refuted ∪ Wpos)ᶜ

/-- D-F3. Partial evidence about the family and the lawful set bounds the true ledger.
The refutations in `ρ` concern model outputs, whereas `Wneg` needs lawful tuples. -/
theorem Report.asm_bounds {ρ : Report I} {h : Θ → X} {K : Set X} {Wpos Wneg : Set I}
    (hρ : ρ.Sound Γ h) (hp : Wpos ⊆ Γ.entailed K)
    (hn : ∀ i ∈ Wneg, ∃ x ∈ K, x ∉ Γ.g i) :
    ρ.asmLower Wneg ⊆ Γ.asmAt K (Γ.g.satisfied h) ∧
    Γ.asmAt K (Γ.g.satisfied h) ⊆ ρ.asmUpper Wpos :=
  ⟨fun i hi => ⟨hρ.1 hi.1, Γ.not_entailed_iff_witness.2 (hn i hi.2)⟩,
   fun i hi hbad => hbad.elim (fun hr => hρ.2 i hr hi.1) (fun hw => hi.2 (hp hw))⟩

section ReportedGrade

variable [Finite I] [SemilatticeSup Λ] [OrderBot Λ]

/-- D-F3. Apply `B` directly to the two ledger bounds. No lawful lift of `h` is needed. -/
theorem Report.grade_bounds_at {ρ : Report I} {h : Θ → X} {K : Set X} {Wpos Wneg : Set I}
    (hρ : ρ.Sound Γ h) (hp : Wpos ⊆ Γ.entailed K)
    (hn : ∀ i ∈ Wneg, ∃ x ∈ K, x ∉ Γ.g i) :
    Γ.joinLabels (ρ.asmLower Wneg) ≤ Γ.gradeAt K (Γ.g.satisfied h) ∧
    Γ.gradeAt K (Γ.g.satisfied h) ≤ Γ.joinLabels (ρ.asmUpper Wpos) := by
  obtain ⟨lo, hi⟩ := Report.asm_bounds Γ hρ hp hn
  exact ⟨Γ.joinLabels_mono lo, Γ.joinLabels_mono hi⟩

/-- D-F3. Equal grade bounds suffice even if the exact ledger is unknown. -/
theorem Report.grade_exact_at {ρ : Report I} {h : Θ → X} {K : Set X} {Wpos Wneg : Set I}
    (hρ : ρ.Sound Γ h) (hp : Wpos ⊆ Γ.entailed K)
    (hn : ∀ i ∈ Wneg, ∃ x ∈ K, x ∉ Γ.g i)
    (eq : Γ.joinLabels (ρ.asmLower Wneg) = Γ.joinLabels (ρ.asmUpper Wpos)) :
    Γ.gradeAt K (Γ.g.satisfied h) = Γ.joinLabels (ρ.asmLower Wneg) := by
  obtain ⟨lo, hi⟩ := Report.grade_bounds_at Γ hρ hp hn
  exact le_antisymm (hi.trans_eq eq.symm) lo

/-- D-F3 and T-F1. With exact entailment the endpoints are the grades of `S⁺` and
the complement of `S⁻`, even if some frame axioms are outside the catalogue. -/
theorem Report.exact_endpoints (ρ : Report I) (K : Set X) :
    Γ.joinLabels (ρ.asmLower (Γ.entailed K)ᶜ) = Γ.gradeAt K ρ.established ∧
    Γ.joinLabels (ρ.asmUpper (Γ.entailed K)) = Γ.gradeAt K ρ.refutedᶜ := by
  refine ⟨rfl, congrArg Γ.joinLabels ?_⟩
  ext i
  exact not_or

/-- T-F1 (2) (grade bounds). If `S ⊆ S_h ⊆ S'` then the grade computed from `S` is a lower
bound, and the grade computed from `S'` an upper bound, for `grade(h)`. -/
theorem grade_mem_interval {h : Θ → X} {S S' : Set I} (hS : S ⊆ Γ.g.satisfied h)
    (hS' : Γ.g.satisfied h ⊆ S') : Γ.gradeOf S ≤ Γ.grade h ∧ Γ.grade h ≤ Γ.gradeOf S' :=
  ⟨Γ.gradeOf_le_grade hS, Γ.grade_le_gradeOf hS'⟩

/-- T-F1 (2). The grade is exact when the two bounds agree. -/
theorem grade_eq_of_bounds_eq {h : Θ → X} {S S' : Set I} (hS : S ⊆ Γ.g.satisfied h)
    (hS' : Γ.g.satisfied h ⊆ S') (e : Γ.gradeOf S = Γ.gradeOf S') : Γ.grade h = Γ.gradeOf S :=
  le_antisymm (e ▸ Γ.grade_le_gradeOf hS') (Γ.gradeOf_le_grade hS)

/-- D-F3 (reported grade). The lower end of the reported grade interval. -/
noncomputable def Report.gradeLower (ρ : Report I) : Λ := Γ.gradeOf ρ.established

/-- D-F3 (reported grade). The upper end of the reported grade interval: the grade computed
from every generator that has not been refuted. -/
noncomputable def Report.gradeUpper (ρ : Report I) : Λ := Γ.gradeOf ρ.refutedᶜ

/-- T-F1 (2) for reports: the grade of the model lies in the reported interval. -/
theorem Report.grade_bounds {ρ : Report I} {h : Θ → X} (hρ : ρ.Sound Γ h) :
    ρ.gradeLower Γ ≤ Γ.grade h ∧ Γ.grade h ≤ ρ.gradeUpper Γ := by
  obtain ⟨lo, hi⟩ := ρ.exact_endpoints Γ Γ.required
  have bounds := Report.grade_bounds_at Γ hρ (Set.Subset.rfl : Γ.entailed Γ.required ⊆ _)
    (fun _ hi' => Γ.not_entailed_iff_witness.1 hi' :
      ∀ i ∈ (Γ.entailed Γ.required)ᶜ, ∃ x ∈ Γ.required, x ∉ Γ.g i)
  rw [lo, hi] at bounds
  exact bounds

/-- T-F1 (2) for reports: when the two ends agree the reported grade is the grade. -/
theorem Report.grade_exact {ρ : Report I} {h : Θ → X} (hρ : ρ.Sound Γ h)
    (e : ρ.gradeLower Γ = ρ.gradeUpper Γ) : Γ.grade h = ρ.gradeLower Γ :=
  Γ.grade_eq_of_bounds_eq (S' := ρ.refutedᶜ) hρ.1 (fun i hi hr => hρ.2 i hr hi) e

end ReportedGrade

/-! ### D-F4: a single function -/

/-- D-F4. The generators satisfied by a single point `x`. -/
def pointSatisfied (x : X) : Set I := Γ.g.satisfied (fun _ : Unit => x)

theorem mem_pointSatisfied {x : X} {i : I} : i ∈ Γ.pointSatisfied x ↔ x ∈ Γ.g i := by
  simp [pointSatisfied, Catalogue.mem_satisfied]

/-- D-F4. Declared provenance of a point: a model family and a parameter value giving it. -/
structure Provenance (x : X) where
  /-- the parameter space of the family -/
  Θ : Type*
  /-- the model family -/
  h : Θ → X
  /-- the fitted parameter value -/
  θ : Θ
  eq : h θ = x

/-- D-F4. The point satisfies every generator that its family satisfies. -/
theorem Provenance.satisfied_subset {x : X} (π : Provenance x) :
    Γ.g.satisfied π.h ⊆ Γ.pointSatisfied x := fun _ hi =>
  (Γ.mem_pointSatisfied).2 (π.eq ▸ hi ⟨π.θ, rfl⟩)

/-- D-F4. With declared provenance, a point inherits the assumption ledger of its family. -/
def Provenance.asm {x : X} (π : Provenance x) : Set I := Γ.asm π.h

/-- D-F4. With declared provenance, a point inherits the grade of its family. -/
noncomputable def Provenance.grade [Finite I] [SemilatticeSup Λ] [OrderBot Λ] {x : X}
    (π : Provenance x) : Λ := Γ.grade π.h

end LabelledCatalogue

/-! ### D-F5, T-F2: labelled expressions and dependency soundness -/

/-- D-F5. Expressions over a signature, built from leaves by its operations. -/
inductive Expr (Sig : Signature.{u, v}) (V : Sig.Srt → Type w) : Sig.Srt → Type (max u v w)
  | leaf {s : Sig.Srt} (v : V s) : Expr Sig V s
  | op (f : Sig.Op) (args : ∀ k : Fin (Sig.arity f), Expr Sig V (Sig.dom f k)) :
      Expr Sig V (Sig.cod f)

namespace Expr

variable {Sig : Signature.{u, v}} {V : Sig.Srt → Type w} {Λ : Type*}

/-- D-F5. The leaves occurring in an expression. -/
def leaves : ∀ {s : Sig.Srt}, Expr Sig V s → Set (Σ s, V s)
  | _, leaf v => {⟨_, v⟩}
  | _, op _ args => ⋃ k, (args k).leaves

/-- D-F5. The value of an expression in an environment. -/
def eval (A : Algebra Sig) (η : ∀ s, V s → A.carrier s) : ∀ {s : Sig.Srt}, Expr Sig V s → A.carrier s
  | _, leaf v => η _ v
  | _, op f args => A.op f fun k => (args k).eval A η

section

variable [SemilatticeSup Λ] [OrderBot Λ] (ℓ : ∀ s, V s → Λ)

/-- D-F5. The label of an expression: the join of the labels of its leaves. -/
def label : ∀ {s : Sig.Srt}, Expr Sig V s → Λ
  | _, leaf v => ℓ _ v
  | _, op _ args => Finset.univ.sup fun k => (args k).label

/-- D-F5. `ℓ(e)` is the least upper bound of the labels of the leaves occurring in `e`. -/
theorem label_le_iff {t : Λ} : ∀ {s : Sig.Srt} (e : Expr Sig V s),
    e.label ℓ ≤ t ↔ ∀ z ∈ e.leaves, ℓ z.1 z.2 ≤ t
  | _, leaf v => by simp [label, leaves]
  | _, op f args => by
    have ih := fun k => label_le_iff (t := t) (args k)
    simp only [label, leaves, Finset.sup_le_iff, Finset.mem_univ, true_implies, Set.mem_iUnion,
      forall_exists_index, ih]
    exact ⟨fun h z k hz => h k z hz, fun h k z hz => h z k hz⟩

/-- T-F2 (dependency soundness). If two environments agree on every leaf labelled `≤ t`, every
expression labelled `≤ t` has the same value in both. -/
theorem eval_eq_of_agree (A : Algebra Sig) (t : Λ) (η η' : ∀ s, V s → A.carrier s)
    (hη : ∀ s (v : V s), ℓ s v ≤ t → η s v = η' s v) :
    ∀ {s : Sig.Srt} (e : Expr Sig V s), e.label ℓ ≤ t → e.eval A η = e.eval A η'
  | _, leaf v, h => hη _ v h
  | _, op f args, h => by
    have h' : ∀ k, (args k).label ℓ ≤ t := fun k =>
      (Finset.sup_le_iff.1 h) k (Finset.mem_univ k)
    simp only [eval]
    congr 1
    funext k
    exact eval_eq_of_agree A t η η' hη (args k) (h' k)

end

end Expr

/-! ### D-F6, T-F3: identifiability grade -/

section Identifiability

variable {P : Type v} {Λ : Type*} {D D' Y Y' : Type*}

/-- D-F6, for a subset `K` of the core: the functional `J` is determined on `K` by the
response `R`. -/
def DeterminedOn (K : Set P) (R : P → D) (J : P → Y) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, R a = R b → J a = J b

theorem DeterminedOn.subset {K K' : Set P} {R : P → D} {J : P → Y} (h : DeterminedOn K R J)
    (hK : K' ⊆ K) : DeterminedOn K' R J := fun a ha b hb => h a (hK ha) b (hK hb)

theorem DeterminedOn.refine {K : Set P} {R' : P → D'} {J : P → Y} (c : D' → D)
    (h : DeterminedOn K (c ∘ R') J) : DeterminedOn K R' J := fun a ha b hb hab =>
  h a ha b hb (congrArg c hab)

theorem DeterminedOn.coarsen {K : Set P} {R : P → D} {J : P → Y} (h : DeterminedOn K R J)
    (c : Y → Y') : DeterminedOn K R (c ∘ J) := fun a ha b hb hab =>
  congrArg c (h a ha b hb hab)

variable [LinearOrder Λ]

/-- An element of `WithTop Λ` lies below another when every label above the second is above
the first. -/
private theorem le_of_forall_coe {a b : WithTop Λ} (h : ∀ t : Λ, b ≤ t → a ≤ t) : a ≤ b := by
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe t => exact h t le_rfl

variable [Fintype Λ]

open Classical in
/-- D-F6, for a family of tiers `T : Λ → Set P`: the least `t` at which `J` is determined on
`T t`, or `⊤` (the SPEC's `∞`) if there is none. -/
noncomputable def idGradeOf (T : Λ → Set P) (R : P → D) (J : P → Y) : WithTop Λ :=
  (Finset.univ.filter fun t => DeterminedOn (T t) R J).inf fun t => (t : WithTop Λ)

theorem idGradeOf_le_coe_iff {T : Λ → Set P} (hT : Antitone T) {R : P → D} {J : P → Y} {t : Λ} :
    idGradeOf T R J ≤ (t : WithTop Λ) ↔ DeterminedOn (T t) R J := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb, hbt⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top t)).1 h
    exact ((Finset.mem_filter.1 hb).2).subset (hT (WithTop.coe_le_coe.1 hbt))
  · intro h
    exact Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ t, h⟩)

theorem idGradeOf_eq_top_iff {T : Λ → Set P} (hT : Antitone T) {R : P → D} {J : P → Y} :
    idGradeOf T R J = ⊤ ↔ ∀ t, ¬ DeterminedOn (T t) R J := by
  classical
  constructor
  · intro h t ht
    have := (idGradeOf_le_coe_iff hT).2 ht
    rw [h] at this
    exact absurd this (not_le.2 (WithTop.coe_lt_top t))
  · intro h
    have : (Finset.univ.filter fun t => DeterminedOn (T t) R J) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun t _ => h t
    simp [idGradeOf, this]

/-- T-F3 (2) for a family of tiers. -/
theorem idGradeOf_refine {T : Λ → Set P} (hT : Antitone T) (R' : P → D') (J : P → Y)
    (c : D' → D) : idGradeOf T R' J ≤ idGradeOf T (c ∘ R') J :=
  le_of_forall_coe fun _ ht =>
    (idGradeOf_le_coe_iff hT).2 (((idGradeOf_le_coe_iff hT).1 ht).refine c)

/-- T-F3 (3) for a family of tiers. -/
theorem idGradeOf_coarsen {T : Λ → Set P} (hT : Antitone T) (R : P → D) (J : P → Y)
    (c : Y → Y') : idGradeOf T R (c ∘ J) ≤ idGradeOf T R J :=
  le_of_forall_coe fun _ ht =>
    (idGradeOf_le_coe_iff hT).2 (((idGradeOf_le_coe_iff hT).1 ht).coarsen c)

/-- Smaller tiers can only lower the grade. -/
theorem idGradeOf_le_of_subset {T T' : Λ → Set P} (hT : Antitone T) (hT' : Antitone T')
    (h : ∀ t, T' t ⊆ T t) (R : P → D) (J : P → Y) : idGradeOf T' R J ≤ idGradeOf T R J :=
  le_of_forall_coe fun t ht =>
    (idGradeOf_le_coe_iff hT').2 (((idGradeOf_le_coe_iff hT).1 ht).subset (h t))

end Identifiability


namespace CoreSetting

variable {X : Type u} {P : Type v} {O : Type w} (C : CoreSetting X P O)
variable {I : Type*} {Λ : Type*} (Γ : LabelledCatalogue I X Λ)
variable {D D' Y Y' : Type*}

section

variable [Preorder Λ]

/-- D-F6. `K_t ⊆ P`: the image in the core of the constraint obtained by imposing every
generator labelled `≤ t`. -/
def tier (t : Λ) : Set P := C.q '' ⋂ i ∈ {i | Γ.label i ≤ t}, Γ.g i

/-- More assumptions give a smaller set. -/
theorem tier_anti {t t' : Λ} (h : t ≤ t') : C.tier Γ t' ⊆ C.tier Γ t := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
  exact fun i hi => hx i (hi.trans h)

theorem tier_antitone : Antitone (C.tier Γ) := fun _ _ h => C.tier_anti Γ h

/-- The intersection of `q(g_i)` over the invariant generators labelled `≤ t`: the tier of
SPEC v0.1, kept for comparison (D-F6, remark). -/
def tierInv (t : Λ) : Set P := ⋂ i ∈ {i | C.Invariant (Γ.g i) ∧ Γ.label i ≤ t}, C.q '' Γ.g i

theorem mem_tierInv {t : Λ} {a : P} :
    a ∈ C.tierInv Γ t ↔ ∀ i, C.Invariant (Γ.g i) → Γ.label i ≤ t → a ∈ C.q '' Γ.g i := by
  simp [tierInv]

theorem tierInv_anti {t t' : Λ} (h : t ≤ t') : C.tierInv Γ t' ⊆ C.tierInv Γ t := fun _ ha =>
  (C.mem_tierInv Γ).2 fun i hi hl => (C.mem_tierInv Γ).1 ha i hi (hl.trans h)

theorem tierInv_antitone : Antitone (C.tierInv Γ) := fun _ _ h => C.tierInv_anti Γ h

/-- D-F6, remark. The tier is contained in the intersection over invariant generators. -/
theorem tier_subset_tierInv (t : Λ) : C.tier Γ t ⊆ C.tierInv Γ t := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
  exact (C.mem_tierInv Γ).2 fun i _ hl => ⟨x, hx i hl, rfl⟩

/-- D-F6, remark. When every generator labelled `≤ t` is invariant, the tier is the
intersection of the `q(g_i)`. -/
theorem tier_eq_tierInv {t : Λ} (hinv : ∀ i, Γ.label i ≤ t → C.Invariant (Γ.g i)) :
    C.tier Γ t = C.tierInv Γ t := by
  refine Set.Subset.antisymm (C.tier_subset_tierInv Γ t) fun a ha => ?_
  obtain ⟨x, rfl⟩ := C.q_surjective a
  refine ⟨x, ?_, rfl⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  intro i hi
  obtain ⟨y, hy, hxy⟩ := (C.mem_tierInv Γ).1 ha i (hinv i hi) hi
  exact (C.invariant_iff).1 (hinv i hi) y x hxy hy

/-- D-F6. The functional `J` is determined at `t` by the response `R`. -/
def Determined (R : P → D) (J : P → Y) (t : Λ) : Prop := DeterminedOn (C.tier Γ t) R J

/-- T-F3 (1). If `J` is determined at `t` and `t ≤ t'`, it is determined at `t'`. -/
theorem Determined.mono {R : P → D} {J : P → Y} {t t' : Λ} (h : C.Determined Γ R J t)
    (htt' : t ≤ t') : C.Determined Γ R J t' :=
  DeterminedOn.subset h (C.tier_anti Γ htt')

/-- T-F3 (2), pointwise. If `R = c ∘ R'` then determination by `R` implies determination
by `R'`. -/
theorem Determined.refine {R' : P → D'} {J : P → Y} {t : Λ} (c : D' → D)
    (h : C.Determined Γ (c ∘ R') J t) : C.Determined Γ R' J t :=
  DeterminedOn.refine c h

/-- T-F3 (3), pointwise. If `J` is determined at `t` then so is `c ∘ J`. -/
theorem Determined.coarsen {R : P → D} {J : P → Y} {t : Λ} (h : C.Determined Γ R J t)
    (c : Y → Y') : C.Determined Γ R (c ∘ J) t :=
  DeterminedOn.coarsen h c

end

section

variable [LinearOrder Λ] [Fintype Λ]

/-- D-F6. The identifiability grade: the least `t` at which `J` is determined, or `⊤` (the
SPEC's `∞`) if there is none. -/
noncomputable def idGrade (R : P → D) (J : P → Y) : WithTop Λ := idGradeOf (C.tier Γ) R J

/-- D-F6. The grade is `≤ t` exactly when `J` is determined at `t`; so it is the least such
`t`. -/
theorem idGrade_le_coe_iff {R : P → D} {J : P → Y} {t : Λ} :
    C.idGrade Γ R J ≤ (t : WithTop Λ) ↔ C.Determined Γ R J t :=
  idGradeOf_le_coe_iff (C.tier_antitone Γ)

/-- D-F6. The grade is `⊤` exactly when `J` is determined at no `t`. -/
theorem idGrade_eq_top_iff {R : P → D} {J : P → Y} :
    C.idGrade Γ R J = ⊤ ↔ ∀ t, ¬ C.Determined Γ R J t :=
  idGradeOf_eq_top_iff (C.tier_antitone Γ)

/-- T-F3 (2). If `R'` refines `R` (`R = c ∘ R'`) then `grade(J; R') ≤ grade(J; R)`: more data
never raises the grade. -/
theorem idGrade_refine (R' : P → D') (J : P → Y) (c : D' → D) :
    C.idGrade Γ R' J ≤ C.idGrade Γ (c ∘ R') J :=
  idGradeOf_refine (C.tier_antitone Γ) R' J c

/-- T-F3 (3). If `J' = c ∘ J` then `grade(J'; R) ≤ grade(J; R)`: a coarser claim never needs
more assumption. -/
theorem idGrade_coarsen (R : P → D) (J : P → Y) (c : Y → Y') :
    C.idGrade Γ R (c ∘ J) ≤ C.idGrade Γ R J :=
  idGradeOf_coarsen (C.tier_antitone Γ) R J c

/-- D-F6. The grade of the whole object: `J = id`. -/
noncomputable def objectGrade (R : P → D) : WithTop Λ := C.idGrade Γ R (id : P → P)

/-- The grade computed with the tier of SPEC v0.1 (invariant generators only), kept for
comparison. -/
noncomputable def idGradeInv (R : P → D) (J : P → Y) : WithTop Λ := idGradeOf (C.tierInv Γ) R J

theorem idGradeInv_eq_top_iff {R : P → D} {J : P → Y} :
    C.idGradeInv Γ R J = ⊤ ↔ ∀ t, ¬ DeterminedOn (C.tierInv Γ t) R J :=
  idGradeOf_eq_top_iff (C.tierInv_antitone Γ)

/-- The grade is never larger than the one computed from invariant generators only. -/
theorem idGrade_le_idGradeInv (R : P → D) (J : P → Y) :
    C.idGrade Γ R J ≤ C.idGradeInv Γ R J :=
  idGradeOf_le_of_subset (C.tierInv_antitone Γ) (C.tier_antitone Γ)
    (C.tier_subset_tierInv Γ) R J

end

end CoreSetting

end TypedCore
