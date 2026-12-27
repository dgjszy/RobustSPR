import SPR.N9.FreeChord.Chart

/-!
# The two physical terminal contacts give strict opposite bounds
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord

def rawZ (t : ℝ) := C.highRate * (t - C.d) * (t - C.j)
def endZ (t : ℝ) := C.rawZ t / ((C.l - C.q) * C.φ C.q)
def endBase (t : ℝ) := C.relRate t * (t - C.h) * (t - C.γ)

theorem rawZ_eq {t : ℝ} (ht : C.v ≤ t) (hz : (C.sheet false true).eval t = 0) :
    C.rawZ t * (t - C.N) = C.φ t * (t - C.h) * (t - C.γ) * (C.l - t) * (t - C.δ) := by
  have he := C.hp
  have hf := C.lead_pos true true
  have hp := C.vpos.trans_le ht
  have hc := sub_pos.mpr (C.cv.trans_le ht)
  have hx := sub_pos.mpr (C.ξv.trans_le ht)
  have hk := sub_pos.mpr (C.Kv.trans_le ht)
  rw [C.corner,eval_add,eval_mul,eval_mul,C.toFrame.high,C.toFrame.low,C.Fplus,C.Hplus] at hz
  unfold rawZ highRate φ upperShape
  field_simp
  linear_combination hz

theorem endBase_pos {t : ℝ} (ht : C.p ≤ t) : 0 < C.endBase t := by
  have hg := C.γn.trans (C.np.trans_le ht)
  have hh := C.hn.trans (C.np.trans_le ht)
  exact mul_pos (mul_pos (div_pos (C.φ_pos (C.vp.le.trans ht)) (C.φ_pos C.vq.le))
    (sub_pos.mpr hh)) (sub_pos.mpr hg)

theorem endZ_eq {t : ℝ} (ht : C.v ≤ t) (hz : (C.sheet false true).eval t = 0) :
    C.endZ t * (C.l - C.q) * (t - C.N) = C.endBase t * (C.l - t) * (t - C.δ) := by
  have ht' := C.φ_pos C.vq.le
  have hq := sub_pos.mpr C.ql
  unfold endZ endBase relRate
  field_simp
  exact C.rawZ_eq ht hz

theorem eighth_Z : C.endBase C.p < C.endZ C.p := by
  have hp : (C.sheet false true).eval C.p = 0 := by
    rw [sheet,taylor_eval,p,sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  have h := C.endZ_eq C.vp.le hp
  have he := mul_lt_mul (sub_lt_sub_left C.pq C.l)
    (sub_lt_sub_right C.Nδ C.p).le (sub_pos.mpr C.pN) (sub_pos.mpr (C.pq.trans C.ql)).le
  apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr C.ql) (sub_pos.mpr C.pN)).le
  linarith only [h,mul_lt_mul_of_pos_left he (C.endBase_pos le_rfl)]

theorem ninth_Z : C.endZ C.q < C.endBase C.q := by
  have hq : (C.sheet false true).eval C.q = 0 := by
    rw [sheet,taylor_eval,q,sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)
  have h := C.endZ_eq C.vq.le hq
  have hn := sub_pos.mpr (C.Nδ.trans C.δq)
  have hl := sub_pos.mpr C.ql
  apply lt_of_mul_lt_mul_right _ (mul_pos hl hn).le
  linarith only [h,mul_lt_mul_of_pos_left (sub_lt_sub_left C.Nδ C.q)
    (mul_pos (C.endBase_pos C.pq.le) hl)]


end SPR.N9.FreePin.Layout
end
