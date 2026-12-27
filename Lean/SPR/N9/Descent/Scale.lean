import SPR.N9.Descent.First

/-!
# Eliminate the first and fourth contacts from the middle estimates
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace FrameBound

variable (F : Frame) {Q f : ℝ}

theorem one_u (hf : 1 < f) (hg : g F f < g F F.v) :
    F.s - F.π < (1 - F.π) * U F := by
  rw [U,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr (ri F))]
  linarith only [shape F hf hg]

theorem centre (h : F.Reads Q) (hq : 1 - F.α < Q) :
    (1 - P F * F.b) * U F < (R F - P F) * F.s := by
  have hi := mul_pos (sub_pos.mpr (PR F)) (mul_pos (rp F) (sub_pos.mpr (si F)))
  rw [U,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (ri F))]
  linarith only [hi,first F h hq]

theorem cap_u (h : F.Reads Q) (hq : 1 - F.α < Q)
    (hs : F.s - F.π < (1 - F.π) * U F) :
    (span F).N * U F < R F - P F := by
  have hr := sub_pos.mpr (PR F)
  have hl := centre F h hq
  have hu := mul_pos (mul_pos (pp F) (sub_pos.mpr F.bx)) (Up F)
  have hv := mul_pos (sub_pos.mpr (Ru F)) (mul_pos (sub_pos.mpr F.S.L.lt) (Up F))
  apply lt_of_mul_lt_mul_left _ F.S.L.sp.le
  change F.π * ((F.S.p * (1 - F.π) + (1 - P F)) * U F) < _
  unfold P at hr hl hu ⊢
  linarith only [hu,hv,hl,mul_lt_mul_of_pos_left hs hr]

theorem bound (h : F.Reads Q) (hq : 1 - F.α < Q)
    (hs : F.s - F.π < (1 - F.π) * U F) :
    (span F).N * (F.s - F.π) < (1 - F.π) * (R F - P F) := by
  have hh := mul_lt_mul_of_pos_left hs (span F).np
  have hu := mul_lt_mul_of_pos_left (cap_u F h hq hs) (sub_pos.mpr F.S.L.lt)
  linarith only [hh,hu]

theorem broad (he : (span F).N * (F.s - F.π) < (1 - F.π) * (R F - P F)) :
    (span F).N * (F.s - F.π) < (span F).D * (span F).H :=
  he.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right (Ru F) _) (sub_pos.mpr F.S.L.lt))

end FrameBound
end
end SPR.N9.Descent

