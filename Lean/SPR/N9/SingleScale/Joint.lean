import SPR.N9.SingleScale.Domain

/-!
# Eliminate the third - contact distance in two distinct ways
-/
noncomputable section
namespace SPR.N9.SingleScale
namespace Layout

theorem distance_floor {s b c : ℝ} (hs : c < s) (hb : b < c) (hc : c < 1) :
    (Real.sqrt (s - c) + Real.sqrt (1 - c))^2 ≤ (s - b) * (1 - b) / (c - b) := by
  rw [le_div_iff₀ (sub_pos.mpr hb)]
  have hp := Real.sq_sqrt (sub_pos.mpr hs).le
  have hq := Real.sq_sqrt (sub_pos.mpr hc).le
  linarith only [congrArg (fun x : ℝ => x * (c - b)) hp,congrArg (fun x : ℝ => x * (c - b)) hq,
    congrArg (fun x : ℝ => x * (Real.sqrt (1 - c))^2) hp,congrArg (fun x : ℝ => x * (s - c)) hq,
    sq_nonneg (c - b - Real.sqrt (s - c) * Real.sqrt (1 - c))]

namespace Outer
variable {t : Layout} (h : t.Outer)
include h

theorem first_charge :
    t.rise * ((t.b - t.r) / t.b) * (Real.sqrt (t.s - t.c) + Real.sqrt (1 - t.c))^2 <
      t.μ * t.i :=
  (mul_le_mul_of_nonneg_left (distance_floor t.cs t.bc t.cw)
    (mul_pos (one_pos.trans t.gain) (div_pos (sub_pos.mpr t.rb) t.bp)).le).trans_lt h.charge

theorem intermediate :
    t.rise * (t.b - t.r) * (t.s - t.b) < t.μ * t.i * t.b := by
  have hc := sub_pos.mpr t.bc
  have hu : t.s - t.b < (t.s - t.b) * (1 - t.b) / (t.c - t.b) := by
    rw [lt_div_iff₀ hc]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right t.cw _) (sub_pos.mpr t.bs)
  have hm := (mul_lt_mul_of_pos_left hu (mul_pos (one_pos.trans t.gain)
    (div_pos (sub_pos.mpr t.rb) t.bp))).trans h.charge
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ t.bp] at hm
  exact hm

/-- Cancellation uses a>0 and b>0. Neither leading width is divided out. -/
theorem second_charge :
    t.rise * t.c * t.η * (t.b - t.r) * t.I <
      2 * t.q * t.s * (t.s - t.a) * (1 - t.s * t.N) := by
  have hh := h.intermediate
  have hn := sub_pos.mpr (t.sx.trans t.xn)
  have hs := sub_pos.mpr (t.ab.trans t.bs)
  have hr := mul_pos (one_pos.trans t.gain) (sub_pos.mpr t.rb)
  have hm := mul_lt_mul_of_pos_left h.box hr
  have hl := mul_lt_mul_of_pos_right hh (mul_pos hs hn)
  have ha := t.ap
  have he := t.ep
  have hc := t.cp
  have hi := one_pos.trans t.wi
  have hp := t.np
  unfold μ at hl
  unfold I q N
  field_simp at hl ⊢
  apply (mul_lt_mul_iff_left₀ t.bp).mp
  linarith only [mul_lt_mul_of_pos_right hl (mul_pos hs hn),mul_lt_mul_of_pos_right hm (mul_pos hc he)]

end Outer
end Layout
end SPR.N9.SingleScale
end
