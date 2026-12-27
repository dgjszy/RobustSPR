import SPR.N9.Descent.Cap

/-!
# The fifth contact forces a strict reversal if no descent occurs
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace FrameBound

variable (F : Frame) {Q f : ℝ}

/-- The same comparison on the two positions straddling the true band. -/
def g (x : ℝ) := (x - F.r) * (x - F.s) / ((x - F.c) * (x - F.ξ))

def fee (x : ℝ) := (1 - F.α / x) * g F x

theorem vc : F.c < F.v := F.cu.trans F.uv
theorem vx : F.ξ < F.v := F.xp.trans (F.pu.trans F.uv)
theorem vr : F.r < F.v := F.rb.trans (F.bu.trans F.uv)
theorem vp : 0 < F.v := F.up.trans F.uv
theorem va : F.α < F.v := F.aa.trans (F.ar.trans (vr F))
theorem xar : F.r < F.ξ := F.rb.trans (F.br.trans (F.re.trans F.ex))

theorem charge (h : F.Reads Q) : Q ≤ fee F F.v := by
  have hv := vp F
  have ha := sub_pos.mpr (va F)
  have hc := sub_pos.mpr (vc F)
  have hx := sub_pos.mpr (vx F)
  have hb := h.v
  unfold Frame.V at hb
  unfold fee g
  rw [show 1 - F.α / F.v = (F.v - F.α) / F.v by field_simp]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ha] at hb
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos hv (mul_pos hc hx))]
  linarith only [hb]

theorem pos_g (hf : 1 < f) : 0 < g F f := by
  have hl := F.last.trans hf
  exact div_pos
    (mul_pos (sub_pos.mpr ((vr F).trans hl)) (sub_pos.mpr (F.sv.trans hl)))
    (mul_pos (sub_pos.mpr ((vc F).trans hl)) (sub_pos.mpr ((vx F).trans hl)))

theorem reversal (h : F.Reads Q) (hf : 1 < f) (hq : fee F f < Q) :
    g F f < g F F.v := by
  have hv := vp F
  have hi := F.last.trans hf
  have ha : 0 < 1 - F.α / F.v := sub_pos.mpr ((div_lt_one hv).mpr (va F))
  have hl := div_le_div_of_nonneg_left F.S.L.nonneg hv hi.le
  apply lt_of_mul_lt_mul_left _ ha.le
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) (pos_g F hf).le).trans_lt
    (hq.trans_le (charge F h))

theorem reverse_dist (hf : 1 < f) (h : g F f < g F F.v) :
    (F.s - F.ξ) * (F.v - F.r) * (f - F.c) < (F.c - F.r) * (F.v - F.ξ) * (f - F.s) := by
  have hl := F.last.trans hf
  have he := mul_pos (sub_pos.mpr (vc F)) (sub_pos.mpr (vx F))
  have hh := mul_pos (sub_pos.mpr ((vc F).trans hl)) (sub_pos.mpr ((vx F).trans hl))
  rw [g,g,div_lt_div_iff₀ hh he] at h
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hl).le
  linarith only [h]

end FrameBound
end
end SPR.N9.Descent


