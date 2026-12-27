import SPR.N9.Descent.Early

/-!
# No loss of slope in the second middle row
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace FrameBound

variable (F : Frame) {Q f : ℝ}

theorem ucharge (h : F.Reads Q) (hq : 1 - F.α < Q)
    (hs : F.S.p * F.s < 1) :
    (1 - F.u) ^ 2 * (F.u - F.c) < (F.s - F.u) * F.S.p * (F.u - F.ρ) * slack F.S.p F.u := by
  have hv := mul_lt_mul_of_pos_left F.us F.S.gain
  have hr := F.S.L.rs.trans F.pu
  have hu := F.rb.trans F.bu
  have he := h.u
  rw [Frame.U,mul_right_comm F.S.p] at he
  have hc := cut h.pos F.up F.ui (sub_pos.mpr F.pu)
    (sub_lt_sub_left F.xp F.u)
    F.S.gain (sub_pos.mpr hr) (sub_pos.mpr F.cu) (eps_pos F F.up F.ui)
    (slack_pos F.good.p1 F.up F.ui) (eps_cap F F.up F.ui (hv.trans hs).le) he
  have hl : F.u - F.r < Q * F.u := by
    linarith only [mul_lt_mul_of_pos_right hq F.up,
      mul_le_of_le_one_right F.S.L.nonneg F.ui.le,F.ar,F.aa]
  have hh := mul_pos (pow_pos (sub_pos.mpr F.ui) 2) (sub_pos.mpr F.cu)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hu).le
  linarith only [hc,mul_lt_mul_of_pos_right hl hh]

theorem late (h : F.Reads Q) (hq : 1 - F.α < Q)
    (he : (span F).N * (F.s - F.π) < (1 - F.π) * (R F - P F)) :
    (1 - P F) * (F.π - F.c) < (R F - P F) * (F.π - F.b) := by
  have hv := ucharge F h hq ((span F).top (broad F he))
  have hi : F.S.p * (1 - P F) * (F.s - F.u) * slack F.S.p F.u <
      (R F - P F) * (1 - F.u) ^ 2 :=
    (span F).late (broad F he) he F.pu F.us F.ui
  have h₁ := mul_lt_mul_of_pos_left hv (show 0 < 1 - P F from sub_pos.mpr F.good.small)
  have h₂ := mul_lt_mul_of_pos_left hi (sub_pos.mpr (F.S.L.rs.trans F.pu))
  have hh : (1 - P F) * (F.u - F.c) < (R F - P F) * (F.u - F.ρ) := by
    apply lt_of_mul_lt_mul_right _ (pow_pos (sub_pos.mpr F.ui) 2).le
    linarith only [h₁,h₂]
  linarith only [hh,mul_pos (sub_pos.mpr (Ru F)) (sub_pos.mpr F.pu),
    mul_pos (sub_pos.mpr (PR F)) (sub_pos.mpr F.br)]

/-- The price shared by the actual first four contacts cannot pay
a fifth charge beyond the last lower root. -/
theorem fifth (h : F.Reads Q) (hf : 1 < f) : Q ≤ fee F f := by
  by_contra! hq
  have hg := reversal F h hf hq
  have hr := (floor F hf hg).trans hq
  have he := bound F h hr (one_u F hf hg)
  linarith only [early F h hr he,late F h hr he]

end FrameBound
end
end SPR.N9.Descent

