import Mathlib.Tactic

/-!
# Convexity of products on just three points
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- Three values at gaps b,d. The first two arguments record the actual distances. -/
structure Rising (b d x y z : ℝ) : Prop where
  pos : 0 < x
  xy : x ≤ y
  yz : y ≤ z
  turn : d * (y - x) ≤ b * (z - y)

variable {b d x y z u v w : ℝ}

theorem Rising.mul (h : Rising b d x y z) (g : Rising b d u v w)
    (hb : 0 < b) (hd : 0 < d) : Rising b d (x * u) (y * v) (z * w) := by
  have hy := h.pos.trans_le h.xy
  have hv := g.pos.trans_le g.xy
  refine ⟨mul_pos h.pos g.pos,mul_le_mul h.xy g.xy g.pos.le hy.le,
    mul_le_mul h.yz g.yz hv.le (hy.trans_le h.yz).le,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right h.turn hv.le
  have h₂ := mul_le_mul_of_nonneg_right g.turn hy.le
  have h₃ := mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr h.xy) (sub_nonneg.mpr g.xy))
  have h₄ := mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr h.yz) (sub_nonneg.mpr g.yz))
  linarith only [h₁,h₂,h₃,h₄]

theorem Rising.pow (h : Rising b d x y z) (hb : 0 < b) (hd : 0 < d) (j : ℕ) :
    Rising b d (x^j) (y^j) (z^j) := by
  induction j with
  | zero => simp only [pow_zero]; exact ⟨one_pos,le_rfl,le_rfl,by simp⟩
  | succ j ih => simp only [pow_succ]; exact ih.mul h hb hd

/-- Reverse all three readings to handle the decreasing factors as well. -/
theorem Rising.inv (h : Rising b d x y z) (hb : 0 < b) (_hd : 0 < d)
    (hlin : b * (z - y) = d * (y - x)) : Rising d b (1/z) (1/y) (1/x) := by
  have hx := h.pos
  have hy := hx.trans_le h.xy
  have hz := hy.trans_le h.yz
  refine ⟨one_div_pos.mpr hz,one_div_le_one_div_of_le hy h.yz,
    one_div_le_one_div_of_le hx h.xy,?_⟩
  have ht := mul_le_mul_of_nonneg_left (h.xy.trans h.yz)
    (mul_nonneg hb.le (sub_nonneg.mpr h.yz))
  rw [hlin] at ht
  field_simp
  linarith only [ht,congrArg (fun r => r * x) hlin]

end
end SPR.N9.RatioCost
