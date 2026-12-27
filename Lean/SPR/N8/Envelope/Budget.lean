import SPR.N8.Envelope.Scene

/-!
# The cost lower bound shared by all pole lengths
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

theorem debtPos : 0 < S.debt :=
  pos_of_mul_pos_left ((mul_pos h.first (add_pos (zero_lt_one.trans h.og) h.ap)).trans
    h.debtCost) (sub_pos.mpr (h.ineq.trans h.nd)).le

theorem costLimit : S.debt ≤ S.J * (S.δ - S.Y) :=
  sub_nonneg.mp ((mul_nonneg (add_pos zero_lt_one h.Kp).le
    (sub_nonneg.mpr h.op)).trans h.reserve)

theorem omegaBound :
    (S.δ + S.Ω) * (1 + S.K) < S.δ * S.n + (S.δ + S.z) * S.K := by
  have hj : S.J < S.z := by
    have he := h.gn
    unfold J
    unfold n at he
    linarith only [h.bp, h.oy, he]
  have hx := mul_pos (sub_pos.mpr hj) (add_pos h.δp h.Kp)
  have hy := mul_pos h.jp (sub_pos.mpr h.oy)
  have he : S.n = 1 + S.z := rfl
  linarith only [h.reserve, h.debtPos, hx, hy, congrArg (fun x => S.δ * x) he]

theorem widthN : S.r * (S.n + S.k) < S.k * S.n := by
  have hr : S.r < S.k - S.i := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr h.ineq).le
    linarith only [h.width, mul_pos h.rp h.kp]
  linarith only [h.width, mul_pos h.ip (sub_pos.mpr (hr.trans (sub_lt_self _ h.ip))),
    mul_pos h.ip (sub_pos.mpr h.ineq)]

theorem priceN : S.n * S.bn / (S.n - S.k) >
    S.n / (S.n - S.k) - S.k / (S.n + 2 * S.k) := by
  have hn := h.np
  have hk := h.kp
  have hr := h.rp
  have hnk := sub_pos.mpr h.kn
  have he : S.n + S.k * S.r / S.n < S.n * S.ratio := by
    have hx := sub_pos.mpr h.ineq
    exact (add_lt_add_right (div_lt_div_of_pos_left (mul_pos hk hr) hx
      (sub_lt_self _ h.ip)) _).trans h.price
  have hf : (S.n ^ 2 + S.k * S.r) / (S.n + S.r) < S.n * S.bn := by
    have ha := mul_le_mul_of_nonneg_left h.y hn.le
    refine lt_of_lt_of_le ?_ ha
    field_simp at he ⊢
    linarith only [he]
  have hg : S.r / (S.n + S.r) < S.k / (S.n + 2 * S.k) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h.widthN]
  refine (sub_lt_sub_left hg _).trans ?_
  refine lt_of_eq_of_lt ?_ (div_lt_div_of_pos_right hf hnk)
  field_simp
  ring

theorem costN : S.b₁ / S.z < S.n * S.bn / (S.n - S.k) := by
  have hk := h.kp
  have hn := h.np
  have hz := h.zp
  have hnk := sub_pos.mpr h.kn
  have hz' : S.z = S.n - 1 := by unfold n; ring
  have hh := sub_pos.mpr h.no
  refine lt_trans ?_ h.priceN
  rw [b₁, hz']
  field_simp
  have hp := mul_pos hn (mul_pos (sub_pos.mpr h.ok)
    (sub_pos.mpr (mul_lt_mul_of_pos (show S.n - 1 < S.n + 2 by linarith)
      (show S.n - S.k < S.n + 2 * S.k by linarith only [hk]) hh (by positivity))))
  linarith only [hp]

theorem Cp : 0 < S.C := by
  have h₁ := h.np
  have h₂ := h.δp
  have h₃ := h.zp
  have h₄ := h.Kp
  have h₅ := h.dp
  unfold C b₁
  positivity

/-- The bound in (247) uses no long-segment assumption. -/
theorem terminalCost : S.C < S.terminal := by
  have hn := h.np
  have hz := h.zp
  have hk := h.Kp
  have hp := h.δp
  have hd := h.dp
  have ho := h.omegaP
  have hb : 0 < S.b₁ := by unfold b₁; positivity
  have hv : S.D < S.δ - S.γ := by
    unfold δ
    linarith only [h.gn]
  have hw : (1 + S.K) / (S.δ * S.n + (S.δ + S.z) * S.K) < 1 / (S.δ + S.Ω) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact h.omegaBound
  have hu := mul_lt_mul_of_pos (mul_lt_mul_of_pos h.costN hv (by positivity)
    (hd.trans hv)) hw (by positivity) (by positivity)
  unfold C terminal
  convert hu using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

end Scene.Valid

end
end SPR.N8.Envelope
