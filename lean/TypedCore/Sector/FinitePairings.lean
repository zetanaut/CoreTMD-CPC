/-
Roadmap K-1, working note §8.17, decision 1. The inputs are independent
real tables. Repeated slots use the same input. The three outputs retain
every ordered row before any bin map. The two U-1 results concern the
real prediction formula on these tables.
-/
import TypedCore.Sector.DrellYanConjugate
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace TypedCore.FinitePairings

noncomputable section

/-- A nonempty finite index set. The formulas use labels of sampled points. -/
structure Grid where
  point : Type
  [finite : Fintype point]
  [populated : Nonempty point]

attribute [instance] Grid.finite Grid.populated
instance : CoeSort Grid Type := ⟨Grid.point⟩

abbrev Grid.of (α : Type) [Fintype α] [Nonempty α] : Grid := { point := α }

inductive Process where
  | dy | sidis | ee

inductive Staple where
  | past | future

/-- The weight sees the flavour only, so conjugate species have equal weights. -/
structure Plan where
  flavour : Grid
  target : Grid
  detected : Grid
  x : Grid
  z : Grid
  radius : Grid
  scale : Grid
  conjugateTarget : target → target
  conjugateDetected : detected → detected
  target_inv : Function.Involutive conjugateTarget
  detected_inv : Function.Involutive conjugateDetected
  weight : Process → scale → radius → flavour → ℝ
  weight_ne : ∀ r s b q, weight r s b q ≠ 0

variable (P : Plan)

/-- The Boolean is false for a quark, true for its antiquark. -/
abbrev Species := P.flavour × Bool

def conjugate (a : Species P) : Species P := (a.1, !a.2)

theorem conjugate_involutive : Function.Involutive (conjugate P) := by
  rintro ⟨q, a⟩
  simp [conjugate]

abbrev Distribution := Species P → P.target → P.x → P.radius → ℝ
abbrev Fragmentation := P.detected → Species P → P.z → P.radius → ℝ

structure Inputs where
  F : Distribution P
  D : Fragmentation P

/-- The two slots are distinct types. In the approved O9 coordinates they
receive the same real table, with no second free distribution. -/
structure Slot (o : Staple) where
  table : Distribution P

def slot (v : Inputs P) (o : Staple) : Slot P o := ⟨v.F⟩

theorem slot_eq (v : Inputs P) :
    (slot P v .future).table = (slot P v .past).table := rfl

abbrev DYRow := P.scale × P.target × P.target × P.x × P.x × P.radius
abbrev SIDISRow := P.scale × P.target × P.detected × P.x × P.z × P.radius
abbrev EERow := P.scale × P.detected × P.detected × P.z × P.z × P.radius

structure Output where
  dy : DYRow P → ℝ
  sidis : SIDISRow P → ℝ
  ee : EERow P → ℝ

abbrev Node := DYRow P × Species P

def left (v : Inputs P) : Node P → ℝ
  | ((_, h, _, x, _, b), a) => (slot P v .past).table a h x b

def right (v : Inputs P) : Node P → ℝ
  | ((_, _, h', _, x', b), a) => (slot P v .past).table (conjugate P a) h' x' b

def dyWeight : Node P → ℝ
  | ((s, _, _, _, _, b), a) => P.weight .dy s b a.1

def dy (v : Inputs P) (i : DYRow P) : ℝ :=
  ∑ a : Species P, dyWeight P (i, a) * (left P v (i, a) * right P v (i, a))

def sidis (v : Inputs P) : SIDISRow P → ℝ
  | (s, h, d, x, z, b) =>
    ∑ a : Species P, P.weight .sidis s b a.1 * ((slot P v .future).table a h x b * v.D d a z b)

def ee (v : Inputs P) : EERow P → ℝ
  | (s, d, d', z, z', b) =>
    ∑ a : Species P, P.weight .ee s b a.1 * (v.D d a z b * v.D d' (conjugate P a) z' b)

def predict (v : Inputs P) : Output P := ⟨dy P v, sidis P v, ee P v⟩

variable {Bin : Type}

def binDY (W : Matrix Bin (DYRow P) ℝ) (v : Inputs P) (β : Bin) : ℝ :=
  ∑ i, W β i * (predict P v).dy i

def expanded (W : Matrix Bin (DYRow P) ℝ) : Matrix Bin (Node P) ℝ :=
  fun β j => W β j.1 * dyWeight P j

/-- Expand each DY row by species. The expanded factors retain all shared entries. -/
theorem binDY_eq_predict (W : Matrix Bin (DYRow P) ℝ) (v : Inputs P) :
    binDY P W v = DrellYan.Conjugate.predict (expanded P W) (left P v) (right P v) := by
  funext β
  unfold binDY DrellYan.Conjugate.predict
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [predict, dy, expanded, Finset.mul_sum, mul_assoc]

/- Conversely, choose a new plan with one radius per U-1 node. -/
variable (J : Type) [Fintype J] [Nonempty J]

abbrev chartPlan : Plan where
  flavour := Grid.of Unit
  target := Grid.of Bool
  detected := Grid.of Unit
  x := Grid.of Unit
  z := Grid.of Unit
  radius := Grid.of J
  scale := Grid.of Unit
  conjugateTarget := Bool.not
  conjugateDetected := id
  target_inv := Bool.not_not
  detected_inv := fun _ => rfl
  weight := fun _ _ _ _ => 1
  weight_ne := fun _ _ _ _ => one_ne_zero

variable {J}

def chartInputs (g₁ g₂ : J → ℝ) : Inputs (chartPlan J) where
  F := fun a h _ j => if h then (if a.2 then g₂ j else 0) else (if a.2 then 0 else g₁ j)
  D := 0

/-- Read the mixed row in one order only. -/
def chartBins (κ : Matrix Bin J ℝ) : Matrix Bin (DYRow (chartPlan J)) ℝ :=
  fun β (_, h, h', _, _, j) => if !h && h' then κ β j else 0

theorem predict_eq_binDY (κ : Matrix Bin J ℝ) (g₁ g₂ : J → ℝ) :
    DrellYan.Conjugate.predict κ g₁ g₂ =
      binDY (chartPlan J) (chartBins κ) (chartInputs g₁ g₂) := by
  funext β
  unfold binDY predict dy chartBins chartInputs left right dyWeight slot conjugate
  unfold DYRow Species chartPlan Grid.of
  simp [Fintype.sum_prod_type, DrellYan.Conjugate.predict]

/-- The two-flavour, two-tag, three-node example in decision 4. -/
def examplePlan : Plan where
  flavour := Grid.of Bool
  target := Grid.of Bool
  detected := Grid.of Bool
  x := Grid.of (Fin 3)
  z := Grid.of (Fin 3)
  radius := Grid.of (Fin 3)
  scale := Grid.of Unit
  conjugateTarget := Bool.not
  conjugateDetected := Bool.not
  target_inv := Bool.not_not
  detected_inv := Bool.not_not
  weight := fun _ _ _ q => if q then 1 / 9 else 4 / 9
  weight_ne := by intros; split <;> norm_num

def ones : Inputs examplePlan := ⟨fun _ _ _ _ => 1, fun _ _ _ _ => 1⟩

theorem example_all_rows :
    predict examplePlan ones = ⟨fun _ => 10 / 9, fun _ => 10 / 9, fun _ => 10 / 9⟩ := by
  unfold predict dy sidis ee dyWeight left right slot ones
  unfold Species examplePlan Grid.of
  congr 1 <;> funext i <;> rcases i with ⟨s, h, d, x, z, b⟩ <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool] <;> rw [Fintype.sum_bool] <;> norm_num

end
end TypedCore.FinitePairings
