import SPR.N9.Span.Size
import SPR.N9.Span.Disk
import SPR.N9.Span.Shrink

/-!
# The forbidden circle is incompatible with the two charges
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


open SPR.N8.Twin Tilt

theorem disk (S : Prism.Split p) :
    0 ≤ (S.B.m-L.b)*(S.B.m-L.d)+S.B.p-S.B.m^2 := by
  by_contra! hb
  have hf : phi S.B L.d L.b < 0 := by
    unfold phi Pair.val quad
    linarith only [hb]
  have hm := h.ends_right S
  have hd := (between L.high.pos L.bd hf).2
  have hh : S.B.val L.c <
      (S.B.m-L.c)*(L.d-L.c)+(L.c-L.b)*(L.d-L.c-(S.B.m-L.c)) := by
    unfold Pair.val quad
    linarith only [hb]
  have he := small_second (sub_pos.mpr L.ac) (sub_pos.mpr L.bc) (sub_lt_sub_left L.ab _)
    (sub_pos.mpr L.cu) (sub_pos.mpr L.cv) (sub_pos.mpr hm) (sub_lt_sub_right hd _)
    (sub_lt_sub_right L.dx _) (sub_lt_sub_right L.xy _) L.shorter (S.A.nn L.cp.le)
    (S.B.nn L.cp.le) (h.limited S hf) hh (h.mass S)
  have hs := product_tight (sub_pos.mpr L.ac) (sub_pos.mpr L.cu) (sub_pos.mpr L.cv)
    (sub_pos.mpr L.cx) (sub_lt_sub_right L.xy _) L.terminal (S.A.nn L.cp.le)
    (S.B.nn L.cp.le) (h.limited S hf) he (h.mass S)
  rw [← L.B_eq] at hs
  exact hs.not_ge L.large

end Residual

end
end SPR.N9.Span.Layout

