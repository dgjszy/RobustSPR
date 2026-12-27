import SPR.N8.Projection566.Premium
import SPR.N8.Projection566.Middle

/-!
# Adding the two prices in the shared reciprocal window
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def t := 1-P.X/P.V
def costAt (h k t : ℝ) := (h+(1-h)*t)*(k+(1-k)*t)/t
def alpha := P.H/P.M * P.invf P.e P.X
def first := P.alpha * P.Z
def second := P.vPrice * costAt P.H P.K P.t

theorem XV : P.X < P.V := P.XD.trans P.DV

theorem tp : 0 < P.t := sub_pos.mpr ((div_lt_one P.Vp).mpr P.XV)
theorem t1 : P.t < 1 := sub_lt_self _ (div_pos P.Xp P.Vp)

theorem t_eq : P.t = z P.src.v P.src.x := by
  have hv := P.src.vp
  have hx := P.src.xp
  unfold t X V z
  field_simp

theorem leg (y : ℝ) (hy : 0 < y) :
    z P.src.x y + (1-z P.src.x y)*P.t = z P.src.v y := by
  rw [t_eq]
  have hx := P.src.xp
  unfold z
  field_simp
  ring

theorem ratio_one : (P.V-P.D)/(P.V-P.X) = z P.src.v P.src.d / P.t := by
  have hd := P.src.dp
  have hv := P.src.vp
  have hx := P.src.xp
  have hc {y : ℝ} (hy : 0 < y) : 1/P.src.v-1/y = z P.src.v y/P.src.v := by
    unfold z
    field_simp
  rw [D, X, V, hc hd, hc hx, div_div_div_cancel_right₀ hv.ne', t_eq]

theorem gain_v :
    P.invf 1 P.V = ((P.src.v-P.src.r)*(P.src.v-P.src.s))/((P.src.v-P.src.c)*(P.src.v-1)) := by
  have hv := P.src.vp
  have ht (a : ℝ) : 1-a*P.V = (P.src.v-a)/P.src.v := by rw [V]; field_simp
  rw [invf, ht, ht, ht, ht, div_mul_div_comm, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_pos hv hv).ne']
  rfl

theorem second_leg : P.second < P.μ*((P.V-P.D)/(P.V-P.X)) := by
  have ht := P.tp
  have hh := P.fee_pos
  have hc := sub_pos.mpr (P.src.cw.trans P.src.wv)
  have hv := sub_pos.mpr P.src.wv
  rw [second, costAt, vPrice, P.gain_v, H, K, P.leg _ (P.src.xp.trans P.src.xh),
    P.leg _ P.src.kp, P.ratio_one]
  field_simp
  unfold μ fee
  simpa only [mul_assoc, mul_left_comm, mul_comm] using P.valid.price_v

theorem first_leg : P.first * ((P.I-P.X)/(P.V-P.X)) < P.μ*((P.D-P.X)/(P.V-P.X)) := by
  have hv := sub_pos.mpr P.XV
  have hd := sub_pos.mpr P.XD
  have h := P.last_charge
  unfold first alpha
  field_simp at h ⊢
  exact h

theorem combined : P.first * ((P.I-P.X)/(P.V-P.X)) + P.second < P.μ := by
  have h := add_lt_add P.first_leg P.second_leg
  apply h.trans_eq
  rw [← mul_add, ← add_div, show P.D-P.X+(P.V-P.D) = P.V-P.X by ring,
    div_self (sub_pos.mpr P.XV).ne', mul_one]

end Profile

end
end SPR.N8.Projection566
