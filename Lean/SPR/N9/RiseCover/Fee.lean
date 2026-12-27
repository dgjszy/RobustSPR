import SPR.N9.RiseCover.Rate

/-!
# Both caps for the odd displacement factor

When a denominator vanishes the estimate reverts to the unit bound.
At the second cap the ratio (1−p x)/(1−x) is monotone, not each
individual factor in the same direction.
-/

noncomputable section
namespace SPR.N9.RiseCover.Inside

variable {s : State} {b : Cell ℝ} (h : Inside s b)
include h

theorem Cp : 0 < b.C := s.cp.trans_le h.c_cap
theorem Ep : 0 < b.E := s.ep.trans_le h.e_cap

theorem V_le : b.V ≤ s.v := by
  apply max_le s.base.le
  rw [div_le_iff₀ (mul_pos h.Ep h.Cp)]
  have h₁ : (s.p-s.d)*s.x ≤ (b.P-b.d)*b.X :=
    mul_le_mul (sub_le_sub h.hi.le h.dm) h.xM.le s.xp.le (sub_nonneg.mpr h.small.le)
  have ht : (b.P-b.d)*b.X < 1 := by
    linarith only [show 0 < 1 - b.P*b.X from h.y_pos,mul_nonneg h.nd h.x_pos.le]
  exact (mul_le_mul (add_le_add_right h.dm 1) (sub_le_sub_left h₁ 1)
    (sub_nonneg.mpr ht.le) (add_pos one_pos s.dp).le).trans
    (s.early.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h.e_cap h.c_cap s.cp.le h.Ep.le) (one_pos.trans s.base).le))

theorem first_le : s.k ≤ b.firstCap := by
  unfold Cell.firstCap
  split
  next h₀ =>
    rw [le_div_iff₀ (sub_pos.mpr h₀)]
    linarith only [s.first,mul_le_mul_of_nonneg_left h.V_le s.kp,
      mul_nonneg (sub_nonneg.mpr h.xm) (sub_nonneg.mpr s.ku)]
  exact s.ku

theorem cap_ratio :
    (1 - b.P * b.u) * (1 - s.x) ≤ (1 - s.p * s.x) * (1 - b.u) := by
  have hx := sub_pos.mpr s.xi
  linarith only [mul_nonneg (sub_nonneg.mpr h.hi.le) (mul_nonneg h.nx hx.le),
    mul_nonneg (sub_nonneg.mpr h.xm) (sub_nonneg.mpr s.pi.le)]

theorem second_le : s.k ≤ b.secondCap := by
  unfold Cell.secondCap
  split
  next h₀ =>
    have h₁ : b.P * b.u < 1 :=
      (mul_lt_of_lt_one_right h.up_pos (h.xm.trans_lt s.xi)).trans h.up_lt
    have h₂ := sub_pos.mpr (h.xm.trans_lt s.xi)
    have h₃ := mul_le_mul h.xm h.dm h.nd s.xp.le
    have h₄ := sub_pos.mpr s.xi
    have h₅ : 1 - s.x - s.d*s.x ≤ 1 - b.u - b.d*b.u := by
      linarith only [h.xm,h₃]
    rw [le_div_iff₀ (mul_pos h₀ (sub_pos.mpr h₁))]
    apply le_of_mul_le_mul_right _ h₄
    linarith only [mul_le_mul_of_nonneg_left h.cap_ratio (mul_nonneg s.kp h₀.le),
      mul_le_mul_of_nonneg_right s.second h₂.le,
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg s.kp
        (mul_pos (sub_pos.mpr s.px) h₂).le),
      mul_le_mul_of_nonneg_left h₅ (mul_pos h₂ h₄).le]
  exact s.ku

theorem chi_le : s.k ≤ b.chi :=
  le_min s.ku (le_min h.first_le h.second_le)

theorem fee_le :
    b.fee ≤ 1 + (1-s.k)*s.x*(1-s.p+2*s.d)/2 := by
  have hh' : 0 < 1 - b.P + 2*b.d :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr h.up_lt) (by have := h.nd; positivity)
  unfold Cell.fee
  gcongr
  · exact mul_nonneg (sub_nonneg.mpr s.ku) s.xp.le
  · exact h.nx
  · exact sub_nonneg.mpr s.ku
  · exact h.chi_le
  · exact h.xm
  · exact h.hi.le
  exact h.dm

end SPR.N9.RiseCover.Inside
end
