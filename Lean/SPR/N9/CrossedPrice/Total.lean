import SPR.N9.CrossedPrice.Width

/-!
# Cost of the fourth - cell pair at the two outside contacts
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8

variable {z x c d u v s j b : ℝ} {M W : ℝ[X]}

theorem total (hw : Middle.Width W) (hb : 0 < b) (hd : M.natDegree ≤ 4)
    (hz : 0 < z) (hc : z < c) (hdz : z < d) (hu : z < u) (hv : z < v)
    (hx : z < x) (hj : x < j) (hp : 0 < ratio c d u v z) (hq : 0 < ratio c d u v x)
    (h₁ : Jet M W c d u v j b z) (h₂ : Jet M W c d u v j b x) :
    b * W.eval x * balance c d u v z x <
      (x - z) ^ 3 * (M.coeff 4 - M.eval j / (j - x) ^ 2 / (j - z) ^ 2) := by
  have a := mul_lt_mul_of_pos_left (start hw hz hx hc hdz hu hv) (mul_pos hb hp)
  have b₁ := mul_le_mul_of_nonneg_left (finish hw (hz.trans hx) hx c d u v)
    (mul_pos hb hq).le
  have e := hermite hd (hx.trans hj) hj
  rw [h₁.value, h₂.value, h₁.deriv, h₂.deriv] at e
  unfold balance
  linarith only [a, b₁, e]

theorem left_pos (hc : z < c) (hd : z < d) (hu : z < u) (hv : z < v) :
    0 < ratio c d u v z :=
  div_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd))
    (sq_pos_of_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)))

theorem right_pos (hc : c < x) (hd : d < x) (hu : u < x) (hv : v < x) :
    0 < ratio c d u v x :=
  div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hc) (sub_neg.mpr hd))
    (sq_pos_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hv)))

theorem weaken (hw : Middle.Width W) (hb : 0 < b) (hz : z < x)
    (hv : 0 < v) (hx : v < x) (hk : 0 < M.coeff 4) (ha : 0 ≤ M.eval j)
    (h : b * W.eval x * balance c d u v z x <
      (x - z) ^ 3 * (M.coeff 4 - M.eval j / (j - x) ^ 2 / (j - z) ^ 2)) :
    b * W.eval v * balance c d u v z x < (x - z) ^ 3 * M.coeff 4 := by
  have ht := pow_pos (sub_pos.mpr hz) 3
  rcases le_total (balance c d u v z x) 0 with hh|hh
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (mul_pos hb (hw.pos _ hv)).le hh)
      (mul_pos ht hk)
  have he := mul_le_mul_of_nonneg_left (hw.mono hv.le hx.le) hb.le
  exact ((mul_le_mul_of_nonneg_right he hh).trans_lt h).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg
      (div_nonneg ha (sq_nonneg _)) (sq_nonneg _))) ht.le)

end
end SPR.N9.CrossedPrice
