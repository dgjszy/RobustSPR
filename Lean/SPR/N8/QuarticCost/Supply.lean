import SPR.N8.QuarticCost.Decode
import SPR.N8.QuarticCost.Case
import SPR.N8.QuarticCost.Regions
import SPR.N8.QuarticCost.Raise

/-!
# Admissible prices for both sizes of the intercept
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

variable (W : Window)

theorem nearQuote (h : W.H < W.Z) (hj : 7 / 5 * (1 + W.a) ≤ 1 + W.J)
    (hm : 7 / 4 * (1 + W.a) ≤ 1 + W.M) (hf : 7 / 5 ≤ W.f) (hc : W.b ≤ (1 + W.z) * (1 + W.O)) :
    Nonempty (Quote W) := by
  have hb := hc.trans (mul_le_mul_of_nonneg_right (show 1+W.z ≤ 2 by linarith only [W.z1])
    (add_pos zero_lt_one W.po).le)
  have hs := rate W (by linarith only [hm,W.ap])
  have he := near (lower W h hj hm hb) (by linarith only [hm]) W.po W.om
    (by linarith only [W.width]) W.z1 (lowerZ W) W.upper
  apply decode W (by norm_num) hf hs (by norm_num : (0:ℝ) < 2)
    (add_pos zero_lt_one W.zp) le_rfl hb hc h
  · linarith only [mul_pos (sub_pos.mpr W.om) (add_pos zero_lt_one W.po),W.po,
      sq_nonneg W.O,sq_nonneg (W.O-1)]
  · exact raiseJ (by linarith only [W.pm]) (by linarith only [hj])
      (by linarith only [W.om,W.pm,W.ap]) W.zp W.po (by norm_num) hs he

theorem farQuote (h : W.H < W.Z) (ha : 7 / 10 ≤ W.a) (hz : W.z ≤ 1 / 2)
    (hc : W.b ≤ 1 + W.O) : Nonempty (Quote W) := by
  have ho : 2*W.a+2 < W.O := by
    linarith only [W.span,hz,mul_le_mul_of_nonneg_right hz W.po.le]
  have hs : 0 < S W.M W.z 1 := by
    unfold S
    linarith only [W.spanM,hz,W.ap]
  have he := distant ha (ho.trans W.om).le W.po W.om (lowerZ W) hz
  have hb : W.b ≤ 1*(1+W.O) := by simpa using hc
  apply decode W le_rfl W.pf hs zero_lt_one zero_lt_one (by norm_num) hb hb h
  · linarith only [mul_pos (sub_pos.mpr W.om) (add_pos zero_lt_one W.po),
      mul_lt_mul_of_pos_right (show 2 < W.O by linarith only [ho,ha]) W.po,W.po]
  · exact raiseJ (by linarith only [W.pm]) W.aj.le
      (by linarith only [W.om,W.pm,W.ap]) W.zp W.po zero_lt_one hs he

theorem supply (h : W.H < W.Z) (hc : W.b ≤ (1 + W.z) * (1 + W.O))
    (hl : W.f = 1 → W.b ≤ 1 + W.O) : Nonempty (Quote W) := by
  rcases W.branches with ⟨hf,hj,hm,_⟩|⟨hf,hj,hm,_⟩|⟨hf,ha,hz,_⟩
  · exact nearQuote W h hj hm hf.ge hc
  · exact nearQuote W h (by linarith only [hj,W.ap]) (by linarith only [hm,W.ap])
      (by linarith only [hf]) hc
  · exact farQuote W h ha hz (hl hf)

end
end SPR.N8.QuarticCost
