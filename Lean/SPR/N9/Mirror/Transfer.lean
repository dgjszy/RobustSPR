import SPR.N9.Mirror.Secant

/-!
# Reflected first pole and the transported chord

The comparison uses the reflection r = u + v - x in the midpoint of
the early pair. There is no positivity requirement on r.
-/

namespace SPR.N9.Mirror

open Ratio

variable {g : ℝ → ℝ} {u v x p q r : ℝ}

theorem moved (hg : Ordered g) (hu : 0 < u) (huv : u < v) (hvp : v < p) (hpq : p < q)
    (hr : r < u) (h : (v - r) * g u < (u - r) * g v) :
    (q - r) * g p < (p - r) * g q := by
  have hup := huv.trans hvp
  have hp := hu.trans hup
  have h₁ : g u < (u - r) * slope g u v := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr huv)).mp
    rw [mul_left_comm, slope_mul g huv]
    linarith
  have h₂ := hg hu huv hu hup le_rfl hvp.le
  have h₃ := hg hu hup hp hpq hup.le hpq.le
  have h₄ := h₁.trans_le (mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr hr).le)
  have h₅ : g p < (p - r) * slope g u p := by
    linarith only [h₄,slope_mul g hup]
  have h₆ := h₅.trans_le (mul_le_mul_of_nonneg_left h₃ (sub_pos.mpr (hr.trans hup)).le)
  have h₇ := mul_lt_mul_of_pos_left h₆ (sub_pos.mpr hpq)
  rw [mul_left_comm,slope_mul g hpq] at h₇
  linarith

theorem reflected (huv : u < v) (hvx : v < x) (hxp : x < p) (hpq : p < q)
    (hr : r = u + v - x) :
    step p q u + step p q v < step p q r + step p q x := by
  have hu := huv.trans (hvx.trans hxp)
  have hv := hvx.trans hxp
  have hru : r < u := by linarith only [hr,hvx]
  have h₁ := sub_pos.mpr (hu.trans hpq)
  have h₂ := sub_pos.mpr (hv.trans hpq)
  have h₃ := sub_pos.mpr (hru.trans (hu.trans hpq))
  have h₄ := sub_pos.mpr (hxp.trans hpq)
  have h₅ := sub_pos.mpr hu
  have h₆ := sub_pos.mpr hv
  have h₇ := sub_pos.mpr (hru.trans hu)
  have h₈ := sub_pos.mpr hxp
  have he : (q - u) * (q - v) * ((p - r) * (p - x)) < (q - r) * (q - x) * ((p - u) * (p - v)) := by
    have hp := mul_pos (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr (huv.trans hvx)))
      (mul_pos (sub_pos.mpr hvx) (show 0 < p + q - u - v by linarith only [hu,hv,hpq]))
    rw [hr]
    linarith only [hp]
  have hl := change_lt (mul_pos h₅ h₆) (mul_pos h₁ h₂) (mul_pos h₇ h₈) (mul_pos h₃ h₄) he
  rw [change_mul h₅.ne' h₁.ne' h₆.ne' h₂.ne',change_mul h₇.ne' h₃.ne' h₈.ne' h₄.ne'] at hl
  exact hl

/-- The late gain bound uses only the given early pair and the first
removed root. The reflected point has been eliminated. -/
theorem transport (hg : Ordered g) (hu : 0 < u) (huv : u < v) (hvx : v < x)
    (hxp : x < p) (hpq : p < q)
    (gu : 0 < g u) (gv : 0 < g v) (gp : 0 < g p) (gq : 0 < g q)
    (h : -step u v x < changeLog (g u) (g v)) :
    step p q u + step p q v - step p q x < changeLog (g p) (g q) := by
  let r := u + v - x
  have hr : r < u := by dsimp [r]; linarith
  have hru := sub_pos.mpr hr
  have hrv := sub_pos.mpr (hr.trans huv)
  have hs : (v - r) * g u < (u - r) * g v := by
    rw [← Real.log_lt_log_iff (mul_pos hrv gu) (mul_pos hru gv),
      Real.log_mul hrv.ne' gu.ne',Real.log_mul hru.ne' gv.ne']
    rw [step,← neg_sub x u,← neg_sub x v,change_neg] at h
    rw [show v - r = x-u by dsimp [r]; ring,show u - r = x-v by dsimp [r]; ring]
    unfold changeLog at h
    linarith only [h]
  have hp := hvx.trans hxp
  have ht := moved hg hu huv hp hpq hr hs
  have hrp := sub_pos.mpr (hr.trans (huv.trans hp))
  have hrq := sub_pos.mpr (hr.trans (huv.trans (hp.trans hpq)))
  have hl : step p q r < changeLog (g p) (g q) :=
    change_lt hrp hrq gp gq (by rwa [mul_comm (g q)])
  linarith only [hl,reflected huv hvx hxp hpq (r := r) rfl]

end SPR.N9.Mirror

