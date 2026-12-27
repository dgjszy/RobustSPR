import SPR.N8.GainPrice33.Endpoints
import SPR.N8.Fee33.Read

/-!
# Choosing coordinates for the two short price tests
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)
def squareCost (h : ℝ) := (1 - h) ^ 2 / 4
def cut := (R.z - R.D) ^ 2 / (R.C * R.δ)
def pay (b : Bool) (h : ℝ) := if b then R.n / R.δ else 1 / (1 + R.D * (R.z + h))
def Need (h m : ℝ) (b : Bool) :=
  m * (R.C ^ 2 + R.cut * squareCost h) ≤ 4 * R.D * h * R.pay b h * (R.C ^ 2 + squareCost h)
def Large (h m : ℝ) (b : Bool) :=
  R.z * m ≤ h * R.pay b h * (R.C ^ 2 + squareCost h)
def feeBase (a : Bool) := if a then R.M₀ else R.H₀

end Frame

namespace Valid

open Fee33 Frame

variable {R : Frame} (H : Valid R)
include H

theorem price_point (a : Bool) {h : ℝ} (hd : R.early)
    (hl : R.feeBase a ≤ h) (hr : h < 1) :
    ∃ w : ℝ, 0 ≤ w ∧ w < 1 ∧ 0 < (coords a R.z R.D w).2 ∧
      (coords a R.z R.D w).1 = h * (coords a R.z R.D w).2 := by
  let K := if a then 1 - R.D else 4 * R.n + R.C
  let J := if a then R.n * R.D else 4 * R.n * (1 - R.z) - R.C ^ 2
  have hk : 0 < K := by
    cases a
    · exact add_pos (mul_pos (by norm_num) H.np) H.Cp
    · exact sub_pos.mpr (H.D_lt hd)
  have he : J / K = R.feeBase a := by cases a <;> rfl
  have hj := (div_le_iff₀ hk).mp (he.trans_le hl)
  have ht := mul_lt_of_lt_one_left hk hr
  have hp := sub_pos.mpr (hj.trans_lt ht)
  let w := (h * K - J) / (K - J)
  refine ⟨w, div_nonneg (sub_nonneg.mpr hj) hp.le,
    (div_lt_one hp).mpr (sub_lt_sub_right ht _), ?_⟩
  simp only [coords, R.n_eq, show R.z + R.D=R.C from R.gain_C]
  change 0 < K ∧ J + (K - J) * w = h * K
  exact ⟨hk, by unfold w;rw [mul_div_cancel₀ _ hp.ne'];ring⟩

end Valid

end
end SPR.N8.Tail33
