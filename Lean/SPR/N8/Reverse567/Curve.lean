import SPR.N8.Reverse567.Order

/-!
# Positive second differences of the same even width

Dividing by a positive decreasing affine function preserves monotonicity
and makes a nonnegative second difference strictly positive.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

def slopeAt (f : ℝ → ℝ) (x y : ℝ) := (f y-f x)/(y-x)

/-- Only the secant inequalities on the three displayed arguments are used. -/
structure Bend (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  ab : a < b
  bc : b < c
  start : 0 < f a
  first : 0 ≤ slopeAt f a b
  second : slopeAt f a b ≤ slopeAt f b c

def divide (f : ℝ → ℝ) (r t : ℝ) := f t / (r-t)

private theorem div_slope {x y r : ℝ} (f : ℝ → ℝ) (h : x < y) (k : y < r) :
    slopeAt (divide f r) x y = (slopeAt f x y + divide f r x) / (r - y) := by
  have hr := sub_pos.mpr (h.trans k)
  have hy := sub_pos.mpr k
  have hx := sub_pos.mpr h
  unfold slopeAt divide
  field_simp
  ring

variable {f : ℝ → ℝ} {a b c r : ℝ}

theorem Bend.strict (h : Bend f a b c) (hr : c < r) :
    0 < slopeAt (divide f r) a b ∧ slopeAt (divide f r) a b < slopeAt (divide f r) b c := by
  have hb := h.bc.trans hr
  have ha : 0 < divide f r a := div_pos h.start (sub_pos.mpr (h.ab.trans hb))
  have hp := add_pos_of_nonneg_of_pos h.first ha
  have hd : 0 < slopeAt (divide f r) a b := by
    rw [div_slope _ h.ab hb]
    exact div_pos hp (sub_pos.mpr hb)
  have he : divide f r a < divide f r b :=
    sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h.ab)).mp hd)
  refine ⟨hd,?_⟩
  rw [div_slope _ h.ab hb,div_slope _ h.bc hr]
  exact div_lt_div₀ (add_lt_add_of_le_of_lt h.second he) (sub_lt_sub_left h.bc r).le
    (hp.trans (add_lt_add_of_le_of_lt h.second he)).le (sub_pos.mpr hr)

theorem Bend.next (h : Bend f a b c) (hr : c < r) : Bend (divide f r) a b c :=
  ⟨h.ab,h.bc,div_pos h.start (sub_pos.mpr (h.ab.trans (h.bc.trans hr))),
    (h.strict hr).1.le,(h.strict hr).2.le⟩

namespace Frame

/-- Convexity of the actual even width on the physical ray. -/
def Curved (B : Frame) : Prop := ∀ {a b c : ℝ}, 0 < a → a < b → b < c → Bend B.E a b c

def divideTail (B : Frame) := divide (divide B.E B.Y) B.O

theorem tailValue (B : Frame) {t : ℝ} (ht : t < B.Y) :
    B.divideTail t = (t - B.ρ) * (t - B.π) * (B.f * (B.γ - t) * (B.δ - t) / ((B.Y - t) *
      (B.O - t))) -
      (t - B.α) * (t - B.i) := by
  have hy := sub_pos.mpr ht
  have ho := sub_pos.mpr (ht.trans B.YO)
  unfold divideTail divide E Layout.highE Layout.lowE
  field_simp
  ring

/-- Tail product at any admissible pivot, with the actual unequal scales. -/
theorem Curved.tail {B : Frame} (h : B.Curved) {w : ℝ} (hw : B.π < w) (hy : w < B.Y) :
    1 < B.f * (B.γ - w) * (B.δ - w) / ((B.Y - w) * (B.O - w)) := by
  have he := (((h B.ρp B.ρπ hw).next hy).strict (hy.trans B.YO)).2
  change slopeAt B.divideTail B.ρ B.π < slopeAt B.divideTail B.π w at he
  rw [slopeAt,slopeAt,div_lt_div_iff₀ (sub_pos.mpr B.ρπ) (sub_pos.mpr hw),
    tailValue _ B.ρY,tailValue _ B.πY,tailValue _ hy] at he
  simp only [sub_self,zero_mul,mul_zero] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (sub_pos.mpr B.ρπ)
    (sub_pos.mpr hw)) (sub_pos.mpr (B.ρπ.trans hw))).le
  linarith only [he]

end Frame

end
end SPR.N8.Reverse567
