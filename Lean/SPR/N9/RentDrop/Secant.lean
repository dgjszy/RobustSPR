import SPR.N9.Origin115.Bill

/-!
# A secant comparison closed under products

Only the denominator of each factor enters the common scale.
-/
namespace SPR.N9.RentDrop
noncomputable section

structure Falls (r a b k : ℝ) : Prop where
  rp : 0 < r
  bp : 0 < b
  left : a < r
  right : b < a
  cost : k * (a - b) ≤ r - a

namespace Falls

theorem mul {r a b u v w k : ℝ} (h : Falls r a b k) (g : Falls u v w k) :
    Falls (r * u) (a * v) (b * w) k := by
  have ha := h.bp.trans h.right
  have hv := g.bp.trans g.right
  refine ⟨mul_pos h.rp g.rp, mul_pos h.bp g.bp,
    mul_lt_mul h.left g.left.le hv h.rp.le,
    mul_lt_mul h.right g.right.le g.bp ha.le, ?_⟩
  have h₂ := mul_le_mul_of_nonneg_left g.cost h.bp.le
  have h₃ := mul_nonneg (sub_pos.mpr (h.right.trans h.left)).le (sub_pos.mpr g.left).le
  have h₄ := mul_le_mul_of_nonneg_right h.cost hv.le
  linarith only [h₄,h₂,h₃]

theorem scale {r a b k d : ℝ} (h : Falls r a b k) (hd : 0 < d) :
    Falls (d * r) (d * a) (d * b) k := by
  refine ⟨mul_pos hd h.rp,mul_pos hd h.bp,mul_lt_mul_of_pos_left h.left hd,
    mul_lt_mul_of_pos_left h.right hd,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.cost hd.le]

end Falls

def scale (z a b v : ℝ) := (a - z) / (b - a) * ((v - b) / (v - z))

private theorem falls {x y p q : ℝ} (h : x < y) (hy : y < p) (hp : p < q) :
    (p - y) / (q - y) < (p - x) / (q - x) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hy.trans hp)) (sub_pos.mpr (h.trans (hy.trans hp)))]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hp)]

theorem step {z a b v p q : ℝ} (hz : z < a) (ha : a < b) (hv : b < v)
    (hp : v ≤ p) (hq : p < q) :
    Falls ((p - z) / (q - z)) ((p - a) / (q - a)) ((p - b) / (q - b)) (scale z a b v) := by
  have h := hv.trans_le hp
  have hx := hz.trans (ha.trans h)
  refine ⟨div_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans hq)),
    div_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hq)),falls hz (ha.trans h) hq,
    falls ha h hq,?_⟩
  have h₁ := sub_pos.mpr (hz.trans (ha.trans hv))
  have h₂ := sub_pos.mpr (h.trans hq)
  have h₃ := sub_pos.mpr (ha.trans (h.trans hq))
  have h₄ := sub_pos.mpr (hx.trans hq)
  have h₅ := sub_pos.mpr ha
  unfold scale
  field_simp
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg h₅.le (sub_pos.mpr hz).le) (sub_pos.mpr hq).le)
    (mul_nonneg (sub_pos.mpr (hz.trans ha)).le (sub_pos.mpr (hp.trans_lt hq)).le)]

end
end SPR.N9.RentDrop
