import SPR.N9.Tangent.Width
import SPR.N9.Tangent.Factors

/-!
# A two-contact obstruction for a spectrum of degree seven

After removal of three double roots the remaining factor is affine.
The chord of the other spectrum has strictly larger normalized slope.
-/

namespace SPR.N9.Tangent

open Polynomial SPR.General.RadiusBound Ratio

variable {Q W K : ℝ[X]} {x y a b c d e z : ℝ}

private theorem residual (hs : Sheet Q 7) (hd : 0 < d) (he : d < e) (hz : e < z)
    (zd : Q.eval d = 0) (ze : Q.eval e = 0) (zz : Q.eval z = 0) :
    ∃ L, Q = (nodeProduct ![d,e,z])^2 * L ∧ L.natDegree ≤ 1 := by
  have hr : StrictMono ![d,e,z] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact he
    exact hz
  have hp (i : Fin 3) : 0 < ![d,e,z] i := hd.trans_le (hr.monotone (Fin.zero_le i))
  have hall (i : Fin 3) : Q.eval (![d,e,z] i) = 0 := by
    fin_cases i
    · exact zd
    · exact ze
    exact zz
  obtain ⟨L,hL,h⟩ := Sheet.divide (m := 1) hs hr.injective hp hall
  exact ⟨L,hL,h.degree⟩

/-- The numerator of the ratio is a cubic times an ordinary width.
The denominator is the square of the three prescribed contact factors. -/
theorem excess (hx : 0 < x) (hy : x < y) (ha : y < a) (had : a < d)
    (he : d < e) (hb : e < b) (hc : b < c) (hz : c < z)
    (hk : K.natDegree ≤ 3) (ka : K.eval a = 0) (kb : K.eval b = 0) (kc : K.eval c = 0)
    (hw : ∀ i, 0 ≤ W.coeff i) (wp : 0 < W.eval x)
    (hs : Sheet Q 7) (hq : Q.eval x ≠ 0)
    (zd : Q.eval d = 0) (ze : Q.eval e = 0) (zz : Q.eval z = 0)
    (ht : Sheet (Q - K * W) 7)
    (zx : (Q - K * W).eval x = 0) (zy : (Q - K * W).eval y = 0)
    (hg : step x y d + step x y e < step x y a + step x y c) : False := by
  have hd := ha.trans had
  have hye := hd.trans he
  have hyc := hye.trans (hb.trans hc)
  have hyz := hyc.trans hz
  have hke : K.eval x ≠ 0 := by
    have h := zx
    rw [eval_sub,sub_eq_zero,eval_mul] at h
    exact left_ne_zero_of_mul (h ▸ hq)
  obtain ⟨L,hL,hdeg⟩ := residual hs ((hx.trans hy).trans hd) he
    (hb.trans (hc.trans hz)) zd ze zz
  have hl : L.eval x ≠ 0 := by
    rw [hL,eval_mul] at hq
    exact right_ne_zero_of_mul hq
  obtain ⟨t,tl⟩ := Reading.affine hl hdeg y
  have tq := (triple (hy.trans hd) (hy.trans hye) (hy.trans hyz) y).sq.mul tl
  rw [← hL,mul_pow,mul_pow] at tq
  have tk := cubic (hy.trans ha) (had.trans (he.trans hb)) hc y hk hke ka kb kc
  obtain ⟨v,s,tw,wg⟩ := width hw hx hy wp
  obtain ⟨vEq,sEq⟩ := tq.agree (tk.mul tw) ht hx zx zy
  obtain ⟨r,hr,hle⟩ := three_roots (gap_pos hy ha).le (gap_pos hy hyc).le
    (gap_pos hy hyz).le (gap_small hy hyz) (gap_anti hy hye hb).le
    (gap_pos hy hye).le (gap_anti hy hd he) (gap_small hy hd)
    (gap_product hy hd hye ha hyc hg)
  have hlt := (hr.mul wg).excess (k := t) (by linarith only [hle,sEq])
  rw [mul_one,mul_comm (1 + t),vEq] at hlt
  exact lt_irrefl _ hlt

end SPR.N9.Tangent
