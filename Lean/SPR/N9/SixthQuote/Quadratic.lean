import SPR.N9.SixthQuote.Retain

/-!
# A quadratic in the gap x-v

Keeping the two different charges replaces a moving upper root
by a fixed-coefficient discriminant test. All inputs are real readings.
-/
namespace SPR.N9.SixthQuote
noncomputable section

variable {A W U J Z F : ℝ}

structure Demand (A W U J F : ℝ) : Prop where
  base : (A + W) * J < F
  mixed : 4 * A * W * U * J < (F - (A + W) * J)^2

theorem demand (ha : 0 ≤ A) (hw : 0 < W) (hu : 0 < U) (hj : 0 < J) (hz : 0 < Z)
    (he : A * Z ^ 2 + W * U * J < (F - (A + W) * J) * Z) :
    Demand A W U J F := by
  have h₁ := add_pos_of_nonneg_of_pos (mul_nonneg ha (sq_nonneg Z)) (mul_pos (mul_pos hw hu) hj)
  have h₂ := pos_of_mul_pos_left (h₁.trans he) hz.le
  refine ⟨sub_pos.mp h₂,?_⟩
  rcases ha.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul,zero_mul,zero_mul]
    simpa only [h] using pow_pos h₂ 2
  have hs := sq_nonneg (2 * A * Z - (F - (A + W) * J))
  linarith only [hs,mul_lt_mul_of_pos_left he h]

theorem Demand.weaken {j : ℝ} (hc : Demand A W U J F) (ha : 0 ≤ A) (hw : 0 < W)
    (hu : 0 < U) (hj : j ≤ J) : Demand A W U j F := by
  have hb := mul_le_mul_of_nonneg_left hj (add_nonneg ha hw.le)
  exact ⟨hb.trans_lt hc.base, (mul_le_mul_of_nonneg_left hj
      (mul_nonneg (mul_nonneg (by positivity) hw.le) hu.le)).trans_lt
    (hc.mixed.trans_le (pow_le_pow_left₀ (sub_pos.mpr hc.base).le (sub_le_sub_left hb F) 2))⟩

end
end SPR.N9.SixthQuote

namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
open SixthQuote
variable {D : Frame} (F : D.Fifth)

def excess := (F.headFloor - D.mass) * (D.i - D.τ)
def foot := D.sideRatio * (F.v - D.τ)
def start := D.mass * (D.i - D.τ) * (F.v - D.τ)

theorem foot_pos : 0 < F.foot := mul_pos D.side_pos (sub_pos.mpr F.tv)

theorem quadratic (b : F.Budget) (h : D.Live) (hk : D.mass ≤ F.headFloor) :
    Demand F.excess F.foot (F.v - D.i) (D.h - D.x) F.start := by
  have hu := F.joint_charge b h
  unfold rateV rateX funds at hu
  apply demand (mul_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr D.τi).le)
    F.foot_pos (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr (D.xβ.trans D.βh)) (sub_pos.mpr F.vx)
  unfold foot start
  linear_combination hu

end
end SPR.N9.Twelve.Frame.Fifth
