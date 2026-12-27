import SPR.N8.Upper566.Spectra

/-!
# The first upper odd root by one finite difference
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

/- The cubic (t-e)(k-t)(n-t) must already be decreasing once
two copies of the first gap dominate the remaining distance. -/
omit V in
private theorem spacing {e i t k n : ℝ} (hi : i < t) (hk : t < k) (hn : k < n)
    (h : (i - e) * (k - i) * (n - i) < (t - e) * (k - t) * (n - t)) :
    3 * i - 2 * e < n := by
  have hp := sub_pos.mpr hk
  have ht := sub_pos.mpr hi
  have hq := sub_pos.mpr (hk.trans hn)
  have hw := sub_pos.mpr (hi.trans (hk.trans hn))
  have hb : (i - e) * ((k - t) + (n - i)) < (k - t) * (n - t) := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [h]
  by_contra! he
  have h₁ := mul_le_mul_of_nonneg_right (show n - i ≤ 2 * (i - e) by linarith)
    (add_pos hp hw).le
  linarith only [h₁, hb, mul_pos hp ht, mul_pos hw (sub_pos.mpr hn), mul_pos hw ht]

theorem spread : 3 * R.ξ - 2 * R.η < R.N := by
  have hei := R.eb.trans (R.bc.trans (R.cw.trans R.wi))
  have hip := R.ap.trans (R.ar.trans (R.re.trans hei))
  have hiv := R.ifr.trans R.fi
  have hvk := R.ix.trans R.xb
  have hkn := R.bk.trans (R.kg.trans R.gn)
  have hvb := R.ix.trans (R.xz.trans (R.zj.trans (R.jp.trans R.pB)))
  have h₁ : R.upperOdd R.ξ = 0 := by simp [Frame.upperOdd, Lower44.cubic]
  have h₂ : R.upperOdd R.i < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hiv) (sub_pos.mpr R.iA)) (sub_pos.mpr hvb)
  have hh : R.gap R.ξ ≤ R.gap R.i :=
    mul_le_mul_of_nonneg_left (R.dw.mono hip.le hiv.le) R.op.le
  rw [← V.odd, ← V.odd, h₁, mul_zero] at hh
  have he : R.lowerOdd R.i < R.lowerOdd R.ξ := by
    apply lt_of_mul_lt_mul_left _ R.gp.le
    linarith only [hh, mul_neg_of_pos_of_neg R.Gp h₂]
  apply spacing hiv hvk hkn
  unfold Frame.lowerOdd Lower44.cubic at he
  linarith only [he]

theorem distance : 2 * R.c < R.p + R.b := by
  linarith only [V.spread, R.eb, R.bc, R.cw, R.wi, R.nz, R.zj, R.jp]

end Reading.Valid

end
end SPR.N8.Upper566
