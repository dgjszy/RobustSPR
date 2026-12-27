import SPR.N8.GainPrice33.ReadPrice
import SPR.N8.GainPrice33.Raise

/-!
# The price when the late odd gap is small
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem need_small (b : Bool) (p : R.AtPi) (hz : R.z < 1 / 3) (hd : R.early) :
    R.Need R.H R.m b := by
  rcases lt_or_ge R.D (3 / 8) with hu|hu
  · have hm := H.m_lt hd
    rcases lt_or_ge R.D (2 / 7) with hs|hs
    · exact H.need_lower b H.Hp H.H_lt (mul_le_mul_of_nonneg_left hm.le H.Hp.le)
        le_rfl (H.need_of_test false b hz hd hu hs H.Hp (H.H₀_le p) H.H_lt)
    rcases le_total R.M₀ R.H with h|h
    · exact H.need_lower b H.Hp H.H_lt (mul_le_mul_of_nonneg_left hm.le H.Hp.le)
        le_rfl (H.need_of_test true b hz hd hu hs H.Hp h H.H_lt)
    have hp := H.mp.trans hm
    have ht := H.M₀_lt hd
    apply H.need_lower b hp ht _ h (H.need_of_test true b hz hd hu hs hp le_rfl ht)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right H.mH.le hp.le
  · exact H.need_far b hz hu

theorem fee_small (p : R.AtPi) (hz : R.z < 1 / 3) (hd : R.early) :
    R.m * (R.C ^ 2 + (R.z - R.D) ^ 2 / (R.δ * (R.C + R.m)) * (R.C * R.Ω)) ≤
      4 * R.D * R.H * R.b₀ * (R.C ^ 2 + R.C * R.Ω) := by
  obtain ⟨b, hb⟩ := pay_eq (R := R)
  rw [hb]
  have he : squareCost R.H = R.i ^ 2 / 4 := by unfold squareCost Frame.H;ring
  have hu : squareCost R.H ≤ R.C * R.Ω := he.trans_le (H.Ω_lower p)
  apply le_trans _ (H.raise (by rw [he];positivity) hu (H.need_small b p hz hd))
  have ht : (R.z - R.D) ^ 2 / (R.δ * (R.C + R.m)) ≤ R.cut := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos H.Cp H.δp)
    linarith only [mul_pos H.δp H.mp]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ht (mul_pos H.Cp H.Ωpos).le)) H.mp.le

end Valid

end
end SPR.N8.Tail33
