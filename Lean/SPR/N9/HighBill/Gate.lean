import SPR.N9.HighBill.Move

/-!
# Four scalar tests with no free last root
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair TwinFee

namespace Table
variable (P : Frame)

def floor := max (P.g^3 / P.d) ((b P)^2)

/-- The root W occurs only in auxiliary frame data, not in the scalar comparisons. -/
def Check (r : ℝ) := ∀ two moving,
  Safe (floor P - intercept P) (H P two moving r (floor P))
    (I P two moving r) (L P two moving)

theorem margin : 0 < floor P - intercept P := by
  have hb := Desk.bp P
  have h₁ : Desk.a P < Desk.b P := by
    unfold Desk.a Desk.b
    linarith only [P.Nq]
  apply sub_pos.mpr
  exact (mul_lt_mul_of_pos_right h₁ hb).trans_le
    (by rw [← sq]; exact le_max_right _ _)

theorem run {r : ℝ} (hr : 0 ≤ r) (hm : spaced P)
    (hf : floor P ≤ Desk.area P) (h : Check P r) (two moving : Bool) :
    Desk.value P (cap P two moving (Desk.area P)) (r + 1 / (2 * P.B)) ≤
      returned P two + premium P two := by
  rw [← sub_nonneg,movement P two moving r (floor P)]
  exact (h two moving).sound (inc P two moving hm hr)
    (margin P) (positive P two moving) (sub_nonneg.mpr hf)

theorem cover {r : ℝ} (hr : 0 ≤ r) (hm : spaced P)
    (hf : floor P ≤ Desk.area P) (h : Check P r) :
    Desk.Cover P (Desk.upper P (Desk.area P)) (r + 1 / (2 * P.B)) := by
  have lane := run P hr hm hf h
  left
  exact ⟨by simpa [cap,returned,premium] using lane false false,
    lane true false,by simpa [cap,returned,premium] using lane false true,
    lane true true⟩

end Table

end
end SPR.N9.HighBill
