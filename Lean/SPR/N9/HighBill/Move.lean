import SPR.N9.HighBill.Ray

/-!
# Ray decomposition including the pole term of the remote tail
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair TwinFee

namespace Table
variable (P : Frame)

def tail := Desk.a P * Desk.t P / 2
def H (two moving : Bool) (r X : ℝ) :=
  startCost P two + (X - intercept P) * income P two +
    premium P two - Desk.value P (cap P two moving X) r + speed P moving * tail P

def I (two moving : Bool) (r : ℝ) :=
  income P two - speed P moving * (1 - Desk.z P - r * Desk.t P)

def L (two moving : Bool) := cap P two moving (intercept P) * tail P

theorem inc (two moving : Bool) (hs : spaced P) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ I P two moving r := by
  cases moving
  · simpa [I,speed] using (income_positive P two).le
  have h := capacity P two hs
  have hd : 0 < drift P :=
    div_pos P.dp (mul_pos P.Vp (sq_pos_of_pos (Desk.gp P)))
  have hx : expense P = drift P * (1 - Desk.z P) := by unfold expense drift; ring
  rw [hx] at h
  simp only [I,speed,if_true]
  linarith only [h,mul_nonneg hd.le (mul_nonneg hr (Desk.tn P))]

theorem positive (two moving : Bool) : 0 ≤ L P two moving := by
  have ht := Desk.tn P
  have ha := Desk.ap P
  have hp : 0 ≤ cap P two moving (intercept P) := by
    unfold cap
    split
    · change 0 ≤ (P.d * (Desk.a P * Desk.b P) / P.g^2 + Desk.b P) / P.V
      have hd := P.dp
      have hv := P.Vp
      have hb := Desk.bp P
      positivity
    split
    · exact add_nonneg zero_le_one (div_nonneg
        ((Desk.kp P).le.trans (le_max_right _ _)) P.Vp.le)
    exact zero_le_one
  exact mul_nonneg hp (div_nonneg (mul_nonneg ha.le ht) (by norm_num))

theorem actual :
    Desk.area P - intercept P = Desk.a P * P.B := by
  unfold Desk.area intercept b Desk.b Frame.B
  ring

theorem movement (two moving : Bool) (r X : ℝ) :
    returned P two + premium P two -
      Desk.value P (cap P two moving (Desk.area P)) (r + 1 / (2 * P.B)) =
    H P two moving r X + I P two moving r * (Desk.area P - X) +
      L P two moving / (X - intercept P + (Desk.area P - X)) := by
  rw [exact_cost,H,I,L,change P two moving (Desk.area P) X,
    change P two moving (intercept P) X,
    show X - intercept P + (Desk.area P - X) = Desk.a P * P.B by
      linarith only [actual P]]
  have hb := P.Bp
  have ha := Desk.ap P
  unfold Desk.value tail
  field_simp
  linear_combination (Desk.t P * speed P moving) * (actual P)

end Table

end
end SPR.N9.HighBill
