import SPR.N9.Opposed.Window

/-!
# Additive control of a product of five ratios
-/

namespace SPR.N9.Opposed

noncomputable section


/-- Loss of a fraction scaled by the common smallest denominator. -/
structure Fee (s r c : ℝ) : Prop where
  pos : 0 < r
  high : r ≤ 1
  bill : s*(1-r) ≤ c

namespace Fee

variable {s r c x y : ℝ}

theorem times (hs : 0 < s) (a : Fee s r c) (b : Fee s x y) :
    Fee s (r*x) (c+y) := by
  refine ⟨mul_pos a.pos b.pos,mul_le_one₀ a.high b.pos.le b.high,?_⟩
  linarith only [a.bill,b.bill,mul_nonneg hs.le (mul_nonneg (sub_nonneg.mpr a.high)
    (sub_nonneg.mpr b.high))]

theorem ratio (hs : s ≤ y) (hx : 0 < x) (h : x ≤ y) : Fee s (x/y) (y-x) := by
  have hy := hx.trans_le h
  refine ⟨div_pos hx hy,(div_le_one hy).mpr h,?_⟩
  have hh := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ((div_le_one hy).mpr h))
  rwa [mul_sub y,mul_one,mul_div_cancel₀ _ hy.ne'] at hh

theorem tail {w j : ℝ} (hs : s ≤ 1) (hj : 0 < j) (hw : j < w) :
    Fee s ((1+j)/(1+w)^2) (2*w-j) := by
  have hp := hj.trans hw
  have hc : 1+j ≤ (1+w)^2 := by linarith only [sq_nonneg w,hp,hw]
  have hd := sq_pos_of_pos (add_pos one_pos hp)
  have ht := (div_le_one hd).mpr hc
  refine ⟨div_pos (add_pos one_pos hj) hd,ht,?_⟩
  refine (mul_le_of_le_one_left (sub_nonneg.mpr ht) hs).trans ?_
  apply le_of_mul_le_mul_right _ hd
  rw [sub_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [sq_nonneg w,mul_pos hp (sub_pos.mpr hw),
    mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hw),pow_pos hp 3]

end Fee

end
end SPR.N9.Opposed

