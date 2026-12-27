import SPR.N9.FreeChord.Chart

/-!
# A one-sided bound on the signed secant from four ordered root pairs
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

private theorem div_anti {r s p q : ℝ} (hr : r < s) (hs : s < p) (hp : p < q) :
    (q - r) / (q - s) < (p - r) / (p - s) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hs.trans hp)) (sub_pos.mpr hs)]
  linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hp)]

def φSecond (t : ℝ) := (t - C.s) / (t - C.v) * ((t - C.π) / (t - C.K))
def φThird (t : ℝ) := (t - C.ρ) / (t - C.ξ) / t

theorem φ_split {t : ℝ} (_ht : C.v < t) :
    C.φ t / (t - C.v) = (t - C.r) / (t - C.c) * C.φSecond t * C.φThird t := by
  unfold φ upperShape φSecond φThird
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem φSecond_pos {t : ℝ} (ht : C.v < t) : 0 < C.φSecond t :=
  mul_pos (div_pos (sub_pos.mpr (C.sv.trans ht)) (sub_pos.mpr ht))
    (div_pos (sub_pos.mpr (C.πv.trans ht)) (sub_pos.mpr (C.Kv.trans ht)))

theorem φThird_pos {t : ℝ} (ht : C.v < t) : 0 < C.φThird t :=
  div_pos (div_pos (sub_pos.mpr (C.ρv.trans ht)) (sub_pos.mpr (C.ξv.trans ht)))
    (C.vpos.trans ht)

theorem φ_step : C.φ C.q / (C.q - C.v) < C.φ C.p / (C.p - C.v) := by
  have h₁ := div_anti (C.ra.trans C.ac) (C.cv.trans C.vp) C.pq
  have h₂ : C.φSecond C.q < C.φSecond C.p := mul_lt_mul
    (div_anti C.sv C.vp C.pq) (div_anti C.πK (C.Kv.trans C.vp) C.pq).le
    (div_pos (sub_pos.mpr (C.πv.trans C.vq)) (sub_pos.mpr (C.Kv.trans C.vq)))
    (div_pos (sub_pos.mpr (C.sv.trans C.vp)) (sub_pos.mpr C.vp)).le
  have h₃ : C.φThird C.q < C.φThird C.p := div_lt_div₀
    (div_anti (C.ρη.trans C.ηξ) (C.ξv.trans C.vp) C.pq) C.pq.le
    (div_pos (sub_pos.mpr (C.ρv.trans C.vp)) (sub_pos.mpr (C.ξv.trans C.vp))).le
    (C.vpos.trans C.vp)
  have hr := div_pos (sub_pos.mpr (C.rv.trans C.vp)) (sub_pos.mpr (C.cv.trans C.vp))
  rw [C.φ_split C.vp,C.φ_split C.vq]
  exact mul_lt_mul (mul_lt_mul h₁ h₂.le (C.φSecond_pos C.vq) hr.le)
    h₃.le (C.φThird_pos C.vq) (mul_pos hr (C.φSecond_pos C.vp)).le


end SPR.N9.FreePin.Layout
end
