import SPR.N9.Laurent.Late
import SPR.N9.Laurent.Distance

/-!
# A common lower bound for the two logarithmic slopes at m
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


theorem fastRise (hs : ¬ F.Slow) : 2 < F.rise := by
  obtain ⟨hp,hv,hq⟩ := F.quick hs
  have he : 2 < F.A.m * F.B.L.rate F.B.m := by
    rw [Pair.rate,← mul_div_assoc,lt_div_iff₀ F.lm]
    change 2 * F.B.L.val F.B.m < (F.B.m + F.I.ρ) * (2 * (F.B.m - F.B.L.m))
    change F.B.L.val (-F.I.ρ) < (F.B.L.m + F.I.ρ) * (F.B.m + F.I.ρ) at hq
    unfold Pair.val quad at hq ⊢
    linarith only [hq]
  exact he.trans (lt_add_of_pos_left _ (div_pos (mul_pos two_pos F.A.ypos)
    (sub_pos.mpr F.B.ym)))

theorem slowRise (hs : F.Slow) : 1 + 2 * F.A.l / (5 * F.A.m) < F.rise := by
  have ht := F.A.pm'
  have hy := sub_pos.mpr F.B.ym
  rcases lt_or_ge F.B.L.p (F.B.v ^ 2) with hq|hq
  · have hv : F.B.L.m < F.B.m := by
      by_contra! hh
      have hk := F.B.vm.trans_le hh
      exact (F.B.L.bound (F.B.vpos.trans hk).le).not_gt
        (hq.trans (pow_lt_pow_left₀ hk F.B.vpos.le (by decide)))
    have he : 1 < F.A.m * F.B.L.rate F.B.m := by
      rw [Pair.rate,← mul_div_assoc,lt_div_iff₀ F.lm]
      change 1 * F.B.L.val F.B.m < (F.B.m + F.I.ρ) * (2 * (F.B.m - F.B.L.m))
      unfold Pair.val quad
      linarith only [hq,pow_lt_pow_left₀ F.B.vm F.B.vpos.le (show (2:ℕ) ≠ 0 by decide),
        mul_lt_mul_of_pos_left hv F.I.rp]
    have hf : 2 * F.A.l / (5 * F.A.m) < 2 * F.A.y / (F.B.m - F.B.y) := by
      rw [div_lt_div_iff₀ (by positivity) hy]
      linarith only [F.dist₁ hs]
    exact (add_lt_add he hf).trans_eq (add_comm _ _)
  rcases lt_or_ge F.B.m F.B.L.m with hh|hh
  · exact F.late hs hq hh
  have he := F.dist (k := 1) le_rfl (by
    rw [one_mul]
    exact F.R.near hs F.hm hq)
  have hf : 2 * F.A.l / F.A.m < 2 * F.A.y / (F.B.m - F.B.y) := by
    rw [div_lt_div_iff₀ ht hy]
    linarith only [he]
  have hg : 1 + 2 * F.A.l / (5 * F.A.m) < 2 * F.A.l / F.A.m := by
    field_simp
    linarith only [F.A.ml,F.A.lpos]
  exact (hg.trans hf).trans_le (le_add_of_nonneg_right (mul_nonneg ht.le
    (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hh)) F.lm.le)))

end Frame

end
end SPR.N9.Laurent

