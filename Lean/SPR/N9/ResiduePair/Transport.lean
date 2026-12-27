import SPR.N9.ResiduePair.Difference

/-!
# Eliminate the contact positions in the reciprocal comparison

The low residues are brought to opposite sides first. Both multiplying
ratios increase, so the gain in the second term is strict even when
the positive part of the high saving is zero.
-/

noncomputable section
namespace SPR.N9.ResiduePair

variable {r s v z f L A B D S C : ℝ}

def share (r s z : ℝ) := (z - s) / (z - r)

theorem move (hr : r < s) (hv : s < v) (hz : v < z) :
    share r s v < share r s z := by
  rw [share,share,div_lt_div_iff₀ (sub_pos.mpr (hr.trans hv))
    (sub_pos.mpr ((hr.trans hv).trans hz))]
  linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hz)]

theorem retained (hr : r < s) (hv : s < v) (hz : v < z)
    (hf : z < f) (hl : f < L) (hs : 0 < S) (hb : 0 < B)
    (he : S * (A / ((v - s) * (f - s)) - B / ((v - r) * (f - r))) ≤
        (s - r) * max 0 C) :
    S * (A - B * share r s z * share r s L) <
      (s - r) * ((v - s) * (f - s) * max 0 C) := by
  have h₁ := hz.trans hf
  have h₂ := hv.trans h₁
  have hm := mul_pos (sub_pos.mpr hv) (sub_pos.mpr h₂)
  have ht := mul_le_mul_of_nonneg_right he hm.le
  rw [mul_assoc S,sub_mul,div_mul_cancel₀ A hm.ne'] at ht
  have hu : B / ((v - r) * (f - r)) * ((v - s) * (f - s)) =
      B * (share r s v * share r s f) := by
    rw [share,share,div_mul_div_comm,div_mul_eq_mul_div,← mul_div_assoc]
  rw [hu] at ht
  have hx := mul_lt_mul (move hr hv hz) (move hr h₂ hl).le
    (div_pos (sub_pos.mpr h₂) (sub_pos.mpr (hr.trans h₂)))
    (div_pos (sub_pos.mpr (hv.trans hz)) (sub_pos.mpr ((hr.trans hv).trans hz))).le
  linarith only [ht,mul_lt_mul_of_pos_left hx (mul_pos hs hb)]

def saving (s z L D : ℝ) := max 0 (1 - D / ((L - s) * (L - z)))

theorem window (hv : s < v) (hz : v < z) (hf : z < f) (hl : f < L) (hd : 0 < D) :
    (v - s) * (f - s) * max 0 (1 - D / ((L - v) * (L - f))) ≤
      (z - s) * (L - s) * saving s z L D := by
  have hf' := (hv.trans hz).trans hf
  have hu := mul_le_mul (sub_le_sub_left hv.le L) (sub_le_sub_left hf.le L)
    (sub_pos.mpr hl).le (sub_pos.mpr (hf'.trans hl)).le
  have hm := mul_le_mul (sub_le_sub_right hz.le s) (sub_le_sub_right hl.le s)
    (sub_pos.mpr hf').le (sub_pos.mpr (hv.trans hz)).le
  exact mul_le_mul hm (max_le_max le_rfl (sub_le_sub_left
    (div_le_div_of_nonneg_left hd.le (mul_pos
      (sub_pos.mpr ((hz.trans hf).trans hl)) (sub_pos.mpr hl)) hu) _))
    (le_max_left _ _) (mul_pos (sub_pos.mpr (hv.trans hz)) (sub_pos.mpr (hf'.trans hl))).le

end SPR.N9.ResiduePair
end
