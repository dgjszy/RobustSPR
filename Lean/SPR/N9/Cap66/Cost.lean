import SPR.N9.Power66.Bounds

/-!
# One signed price controls both lower bounds on R
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

def rate (G : Gaps) := C G-L₀ G-8*time G/5
def cut (G : Gaps) := C G-G.ℓ/Power66.U G.ℓ-charge G/(2-G.ℓ)
def k (G : Gaps) := (4-G.ℓ)/3
def n₀ (G : Gaps) := 1-G.X*G.Y-(G.ℓ-charge G)*(1-G.Y)/2
def n₁ (G : Gaps) := 1-G.X*G.Y-(1-G.Y)*cut G

theorem more : charge G < G.ℓ := by
  exact lt_of_le_of_lt (div_le_iff₀ G.ap |>.mpr (by
    linarith only [G.aq,G.ip] : G.B ≤ G.q * G.a)) G.ql

include S

theorem late_cost :
    1+(2-G.ω)*G.B-G.a-G.X*G.Y < G.i*(1-G.Y)+rate G*value G := by
  have h := core_lt S
  unfold core at h
  unfold rate
  linarith only [h,Power66.positive S,mul_lt_of_lt_one_right G.ip G.op]

theorem cut_upper : rate G+2*G.i ≤ cut G := by
  unfold rate cut
  linarith only [Power66.cover S (charge_bound S.toSource),time_pos G]

theorem more_i : 2*G.i < G.ℓ-charge G := by
  linarith only [S.price,div_pos G.sp G.vp,G.gp,G.iw,charge_bound S.toSource]

theorem coefficient : G.a < k G * G.R := by
  unfold k
  linarith only [Power66.advance S]

omit S in
theorem terms : G.R*charge G ≤ (2-G.ω)*G.B := by
  linarith only [scale (G := G),mul_le_mul_of_nonneg_right (Ra (G := G)).le
    (charge_nn (G := G)),mul_nonneg (sub_nonneg.mpr G.op.le) G.Bp]

end
end SPR.N9.Cap66
