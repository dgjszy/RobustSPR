import SPR.N9.RootMean.Costs

/-!
# The coefficient of degree three at a late real pole

The bound uses the true physical axis before translating its origin.
A positive surplus remains even if the leading width coefficient vanishes.
-/
namespace SPR.N9.Twelve.Frame.Matches
noncomputable section
variable {D : Frame} {A : Width115.Axis} {o : ℝ} (h : D.Matches A o)
include h

theorem higher {t : ℝ} (ht : 0 ≤ t) :
    D.δ - t < D.shiftedLead * (D.n - t) := by
  have hx := A.late (add_nonneg ht h.origin)
  have hp : 0 < A.opening := by
    unfold Width115.Axis.opening
    linarith only [A.room]
  apply lt_of_mul_lt_mul_left _ A.gp.le
  rw [← mul_assoc,h.amp,h.low₄,h.high₄]
  rw [sub_right_comm A.n,sub_right_comm A.δ,← sub_add_eq_sub_sub,← sub_add_eq_sub_sub]
  exact (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hp) A.gp).trans_le hx

end
end SPR.N9.Twelve.Frame.Matches

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

def lateChunk (t : ℝ) (k : ℝ) :=
  (t - C.α) * ((C.h - t) * (C.l - t)) * ((C.k - t) * (k * (C.n - t)))

theorem chunk_high (hs : C.row = 6) (L : Twin.Pair) {t : ℝ}
    (ht : C.τ < t) (hx : t < C.x) :
    (t - C.τ) * C.span t * (C.δ - t)^2 < C.lateChunk t (C.capture hs L).shiftedLead := by
  have hy := hx.trans C.xy
  have hd := (hy.trans C.yh).trans (C.hj.trans C.jδ)
  have h₁ := mul_lt_mul (sub_lt_sub_right C.yh t) (sub_le_sub_right (C.δp.trans C.pl).le t)
    (sub_pos.mpr hd) (sub_pos.mpr (hy.trans C.yh)).le
  have hl : C.δ - t < (C.capture hs L).shiftedLead * (C.n - t) :=
    (C.single_matches hs L).higher (C.τp.trans ht).le
  have h₂ := mul_lt_mul (sub_lt_sub_right (C.xβ.trans C.βk) t)
    hl.le
    (sub_pos.mpr hd) (sub_pos.mpr (hx.trans (C.xβ.trans C.βk))).le
  have h₃ := mul_lt_mul (sub_lt_sub_left C.ατ t) h₁.le
    (mul_pos (sub_pos.mpr hy) (sub_pos.mpr hd)) (sub_pos.mpr (C.ατ.trans ht)).le
  unfold lateChunk
  refine lt_of_eq_of_lt ?_ (mul_lt_mul h₃ h₂.le
    (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hd)) (mul_pos (sub_pos.mpr (C.ατ.trans ht))
      (mul_pos (sub_pos.mpr (hy.trans C.yh)) (sub_pos.mpr (hd.trans (C.δp.trans C.pl))))).le)
  rw [sq,span]
  ring

end
end SPR.N9.Pole44.Chart
