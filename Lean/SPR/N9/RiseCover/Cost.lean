import SPR.N9.RiseCover.Upper

/-!
# Recovering a slope before moving the low pole

A stronger bound applies when the displacement alone pays for
the linear loss. Both bounds are capped at one.
-/

noncomputable section
namespace SPR.N9.RiseCover.Inside

variable {s : State} {b : Cell ℝ} (h : Inside s b) (q : Charge s)
include h

theorem unit_rate : b.rate ≤ 1 := by
  have hn := add_pos one_pos h.up_pos
  have hi : (if b.strong then 1 else b.Y) ≤ (1:ℝ) := by
    split
    · exact le_rfl
    exact h.y_lt.le
  exact (mul_le_of_le_one_right (mul_pos (div_pos one_pos hn) h.y_pos).le hi).trans
    ((mul_le_of_le_one_right (div_pos one_pos hn).le h.y_lt.le).trans
      ((div_le_one hn).mpr (le_add_of_nonneg_right h.up_pos.le)))

theorem nonneg_rate : 0 ≤ b.rate := by
  have hi : (0:ℝ) ≤ if b.strong then 1 else b.Y := by
    split
    · exact zero_le_one
    exact h.y_pos.le
  exact mul_nonneg (mul_pos (div_pos one_pos (add_pos one_pos h.up_pos)) h.y_pos).le hi

theorem joint_le :
    b.d + (s.e / (1 + b.P) * b.Y) * (1 - b.P * q.u) ≤ q.m := by
  have h₁ := div_le_div_of_nonneg_left s.ep.le (add_pos one_pos s.pp)
    (add_le_add_right h.hi.le 1)
  have h₂ := sub_le_sub_left (mul_le_mul_of_nonneg_right h.hi.le q.up.le) 1
  have h₃ := div_pos s.ep (add_pos one_pos h.up_pos)
  have h₄ := mul_le_mul h₁ h₂ (h.posU q).le (h₃.le.trans h₁)
  rw [mul_right_comm]
  exact (add_le_add h.dm (mul_le_mul h₄ h.y_low.le h.y_pos.le
    ((mul_pos h₃ (h.posU q)).le.trans h₄))).trans q.joint

theorem m_le : b.d ≤ q.m :=
  le_trans (le_add_of_nonneg_right
    (mul_pos (mul_pos (div_pos s.ep (add_pos one_pos h.up_pos)) h.y_pos)
      (h.posU q)).le) (h.joint_le q)

theorem strong_le (hs : b.strong) :
    b.d + s.e / (1 + b.P) * b.Y ≤ q.m / (1 - q.m * q.u) := by
  let k := s.e / (1 + b.P) * b.Y
  have kp : 0 < k := mul_pos (div_pos s.ep (add_pos one_pos h.up_pos)) h.y_pos
  have hk : k * (b.P - b.d) ≤ b.d ^ 2 := by
    unfold k
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (add_pos one_pos h.up_pos)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.e_cap h.y_pos.le) (sub_nonneg.mpr h.small.le)).trans hs
  have hh : k * b.P ≤ (b.d + k) * q.m := by
    linarith only [hk,mul_le_mul_of_nonneg_left (h.m_le q)
      (add_pos_of_nonneg_of_pos h.nd kp).le]
  rw [le_div_iff₀ (sub_pos.mpr q.mu)]
  change (b.d + k) * (1 - q.m * q.u) ≤ q.m
  have hm : b.d + k * (1 - b.P * q.u) ≤ q.m := h.joint_le q
  linarith only [hm,mul_le_mul_of_nonneg_right hh q.up.le]

theorem weak_le :
    b.d + s.e / (1 + b.P) * b.Y * b.Y ≤ q.m / (1 - q.m * q.u) := by
  have hh : b.Y ≤ 1 - b.P * q.u := sub_le_sub_left
    (mul_le_mul_of_nonneg_left (q.ux.trans h.xM).le h.up_pos.le) _
  have hm := h.nd.trans (h.m_le q)
  have hk := (mul_pos (div_pos s.ep (add_pos one_pos h.up_pos)) h.y_pos).le
  exact ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hk)).trans (h.joint_le q)).trans
    ((le_div_iff₀ (sub_pos.mpr q.mu)).mpr
      (mul_le_of_le_one_right hm (sub_le_self _ (mul_nonneg hm q.up.le))))

theorem actual_rate : cap b.d b.rate s.e ≤ q.m / (1 - q.m * q.u) := by
  refine (min_le_right _ _).trans ?_
  unfold Cell.rate
  split
  next hs =>
    convert h.strong_le q hs using 1
    ring
  convert h.weak_le q using 1
  ring

end SPR.N9.RiseCover.Inside
end
