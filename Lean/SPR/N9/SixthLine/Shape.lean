import SPR.N9.TerminalGap.Balance

/-!
# The part of the factored height that still needs a supporting line

All locations are original positive coordinates. The last weak root l
is deliberately absent from the shape.
-/
namespace SPR.N9.SixthLine
noncomputable section
open SPR.N8 Fourth

def square (a b m t : ℝ) := ((t - a) * (t - b) * (t - m)) ^ 2

def shape (r s j a b m t : ℝ) :=
  (t - r) * (t - s) * (j - t) / square a b m t

def slope (r s j a b m x : ℝ) := 1 / (x - r) + 1 / (x - s) + 1 / (x - j) -
  2 * (1 / (x - a) + 1 / (x - b) + 1 / (x - m))

/-- The only inequalities needed on the two shape readings. -/
def Supports (r s j a b m v x : ℝ) :=
  shape r s j a b m v ≤ shape r s j a b m x ∧
  shape r s j a b m x + (v - x) * (shape r s j a b m x * slope r s j a b m x)
    ≤ shape r s j a b m v

variable {t a b m r s j : ℝ}

theorem square_pos (ha : a < t) (hb : b < t) (hm : t < m) : 0 < square a b m t :=
  sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha.ne')
    (sub_ne_zero.mpr hb.ne')) (sub_ne_zero.mpr hm.ne))

theorem shape_pos (hr : r < t) (hs : s < t) (hj : t < j)
    (ha : a < t) (hb : b < t) (hm : t < m) : 0 < shape r s j a b m t :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs))
    (sub_pos.mpr hj)) (square_pos ha hb hm)

private theorem line {u : ℝ} (he : t ≠ u) :
    Rate t (fun z => z - u) (1 / (t - u)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_ne_zero.mpr he)]
  exact (hasDerivAt_id' t).sub_const u

private theorem quotient {f g : ℝ → ℝ} {u w : ℝ} (hf : Rate t f u) (hg : Rate t g w)
    (hp : g t ≠ 0) : Rate t (fun z => f z / g z) (u - w) := by
  unfold Rate at *
  convert hf.div hg hp using 1
  field_simp

theorem shape_rate (hr : r < t) (hs : s < t) (hj : t < j)
    (ha : a < t) (hb : b < t) (hm : t < m) :
    Rate t (shape r s j a b m) (slope r s j a b m t) := by
  have hn := ((line hr.ne').mul (line hs.ne')).mul (Rate.linear hj.ne)
  have hd := (((line ha.ne').mul (line hb.ne')).mul (line hm.ne)).square
  exact quotient hn hd (square_pos ha hb hm).ne'

end
end SPR.N9.SixthLine
