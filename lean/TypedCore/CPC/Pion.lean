module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-! Theorem 15. The model parameter q is positive, with K = log₄ q. -/
@[expose] public section
namespace TypedCore.CPC.Pion
noncomputable section
open Real Set
abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ
def rows (r s q x y : ℝ) : Data := (r^2,r*s*q,s^2*q^2,q*r*x,q*s*y)
def a (z : Data) := logb 4 (z.2.1*z.2.2.2.1 / (z.1*z.2.2.2.2))
def width := logb 4 (13/9)
def attainable (z : Data) :=
  ∃ r s q x y : ℝ, 0 < r ∧ 0 < s ∧ 0 < q ∧ 0 < x ∧ 0 < y ∧ rows r s q x y = z

/-- The positive prediction image. One lift suffices here. The fixed-ratio
result below then supplies lifts at all compatible evolution factors. -/
theorem image_iff (u v w z t : ℝ) :
    attainable (u,v,w,z,t) ↔ 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧ 0 < t ∧ v^2 = u*w := by
  constructor
  · rintro ⟨r,s,q,x,y,hr,hs,hq,hx,hy,e⟩
    simp only [rows,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,?_⟩
    ring
  · rintro ⟨hu,hv,hw,hz,ht,e⟩
    have hr := Real.sqrt_pos_of_pos hu
    have hs := Real.sqrt_pos_of_pos hw
    have h : Real.sqrt u * Real.sqrt w = v := by
      rw [← Real.sqrt_mul hu.le, ← e, Real.sqrt_sq hv.le]
    refine ⟨Real.sqrt u,Real.sqrt w,1,z / Real.sqrt u,t / Real.sqrt w,hr,hs,
      one_pos,div_pos hz hr,div_pos ht hs,?_⟩
    simp [rows,Real.sq_sqrt hu.le,Real.sq_sqrt hw.le,h,
      mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hs.ne']

/-- Signed inputs always require positive contractions. The extra flag demands
positive amplitudes as well. -/
def fits (pos : Bool) (z : Data) (k c : ℝ) :=
  ∃ r s q x y f l d : ℝ, 0 < r ∧ 0 < s ∧ 0 < q ∧ 0 < x ∧ 0 < y ∧
    x = 9*f+5*l+2*d ∧ y = 13*f+5*l+2*d ∧
    (pos = true → 0 < f ∧ 0 < l ∧ 0 < d) ∧ rows r s q x y = z ∧
    logb 4 q = k ∧ logb 4 (y/x) = c

theorem contrast {r s q x y : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) :
    a (rows r s q x y) = logb 4 q - logb 4 (y/x) := by
  have e : r*s*q*(q*r*x)/(r^2*(q*s*y)) = q/(y/x) := by field_simp
  unfold a rows
  dsimp only
  rw [e, logb_div hq.ne' (div_pos hy hx).ne']

theorem bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logb 4 (y/x) ∈ Ioo 0 width ↔ x < y ∧ 9*y < 13*x := by
  unfold width
  rw [mem_Ioo, logb_pos_iff (by norm_num : (1:ℝ) < 4) (div_pos hy hx),
    logb_lt_logb_iff (by norm_num : (1:ℝ) < 4) (div_pos hy hx) (by norm_num),
    lt_div_iff₀ hx,div_lt_iff₀ hx,one_mul]
  constructor <;> rintro ⟨h,e⟩ <;> exact ⟨h,by linarith⟩

/-- All five predictions, the kernel and the ratio are imposed simultaneously. -/
theorem fixed_ratio (pos : Bool) {z : Data} (hz : attainable z) (k c : ℝ) :
    fits pos z k c ↔ k = a z + c ∧ (pos = true → c ∈ Ioo 0 width) := by
  constructor
  · rintro ⟨r,s,q,x,y,f,l,d,hr,hs,hq,hx,hy,ex,ey,h,rfl,rfl,rfl⟩
    rw [contrast hr hs hq hx hy, sub_add_cancel]
    refine ⟨rfl,fun hp => (bounds hx hy).mpr ?_⟩
    obtain ⟨hf,hl,hd⟩ := h hp
    constructor <;> linarith
  · rintro ⟨rfl,hc⟩
    obtain ⟨r,s,q,x,y,hr,hs,hq,hx,hy,rfl⟩ := hz
    let w := (4:ℝ) ^ (a (rows r s q x y) + c)
    have hw : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
    have kw : logb 4 w = a (rows r s q x y) + c :=
      logb_rpow (by norm_num) (by norm_num)
    let t := s*q/w
    let u := q*x/w
    have ht : 0 < t := div_pos (mul_pos hs hq) hw
    have hu : 0 < u := div_pos (mul_pos hq hx) hw
    have e : rows r t w u y = rows r s q x y := by
      unfold rows t u
      simp only [Prod.mk.injEq]
      refine ⟨trivial,?_,?_,?_,?_⟩ <;> field_simp
    have ec : logb 4 (y/u) = c := by
      have h := contrast hr ht hw hu hy
      rw [e,kw] at h
      linarith
    refine ⟨r,t,w,u,y,(y-u)/4,(13*u-9*y)/40,(13*u-9*y)/16,hr,ht,hw,hu,hy,
      by ring,by ring,?_,e,kw,ec⟩
    intro hp
    have hh := hc hp
    rw [← ec] at hh
    obtain ⟨h1,h2⟩ := (bounds hu hy).mp hh
    exact ⟨by linarith,by linarith,by linarith⟩

theorem sharp_interval {z : Data} (hz : attainable z) :
    {k | ∃ c, fits true z k c} = Ioo (a z) (a z + width) := by
  ext k
  simp only [mem_ofPred_eq,fixed_ratio true hz,mem_Ioo, true_implies]
  constructor
  · rintro ⟨c,e,u,v⟩
    constructor <;> linarith
  · rintro ⟨u,v⟩
    exact ⟨k - a z,by ring,by linarith,by linarith⟩
end
end TypedCore.CPC.Pion
