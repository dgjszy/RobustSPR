import SPR.N9.Beam.Base
import SPR.N9.Beam.Jet

/-!
# The second chart reads one value at u and the logarithmic derivative at v
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


def e := (P.L.v - P.L.a) / P.L.a
def z := (P.L.v - P.L.u) / (P.L.u * P.e)
theorem ep : 0 < P.e := div_pos (sub_pos.mpr P.av) P.L.ap
theorem ea : P.e * P.L.a = P.L.v - P.L.a := div_mul_cancel₀ _ P.L.ap.ne'
theorem zp : 0 < P.z := div_pos (sub_pos.mpr P.L.uv) (mul_pos P.L.up P.ep)
theorem ez : P.z * (P.L.u * P.e) = P.L.v - P.L.u :=
  div_mul_cancel₀ _ (mul_pos P.L.up P.ep).ne'
theorem z1 : P.z < 1 := by
  rw [z,div_lt_one (mul_pos P.L.up P.ep)]
  linarith only [P.ea,mul_lt_mul_of_pos_left P.L.au P.ep,P.L.au]

def drift : Axis :=
  ⟨P.L.v,P.L.u,P.L.v / P.L.u,-(P.L.v * P.e),-P.e,
    div_pos P.L.vp P.L.up,(neg_ne_zero.mpr (mul_pos P.L.vp P.ep).ne')⟩

def r (x : ℝ) := P.e * x / (x - P.L.v)
def k (x : ℝ) := P.e * x / (P.L.v - x)
def cost (x : ℝ) := 1 + P.r x * P.z
def loss (x : ℝ) := 1 - P.k x * P.z

theorem pay : P.drift.m * P.L.u = P.L.v := div_mul_cancel₀ _ P.L.up.ne'
theorem shift : P.drift.m = 1 + P.e * P.z := by
  apply mul_right_cancel₀ P.L.up.ne'
  rw [P.pay]
  linarith only [P.ez]

variable {x y : ℝ}

theorem r_eval (h : x ≠ P.L.v) : P.r x * (x - P.L.v) = P.e * x :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h)
theorem k_eval (h : x < P.L.v) : P.k x * (P.L.v - x) = P.e * x :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'
theorem r_drop (h : P.L.v < x) (g : x < y) : P.r y < P.r x := by
  rw [r,r,div_lt_div_iff₀ (sub_pos.mpr (h.trans g)) (sub_pos.mpr h)]
  linarith only [mul_pos (mul_pos P.ep P.L.vp) (sub_pos.mpr g)]
theorem k_rise (h : x < y) (g : y < P.L.v) : P.k x < P.k y := by
  rw [k,k,div_lt_div_iff₀ (sub_pos.mpr (h.trans g)) (sub_pos.mpr g)]
  linarith only [mul_pos (mul_pos P.ep P.L.vp) (sub_pos.mpr h)]
theorem e_r (h : P.L.v < x) : P.e < P.r x := by
  rw [r,lt_div_iff₀ (sub_pos.mpr h)]
  linarith only [mul_pos P.ep P.L.vp]
theorem r_k (x : ℝ) : P.r x = - P.k x := by rw [r,k,← neg_sub P.L.v,div_neg_eq_neg_div]
theorem ka : P.k P.L.a = 1 :=
  (div_eq_iff (sub_pos.mpr P.av).ne').mpr (by rw [P.ea,one_mul])
theorem kr : P.k P.L.r = P.O := by
  unfold k O p e
  ring
theorem loss_pos (hx : x < P.L.u) : 0 < P.loss x := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr (hx.trans P.L.uv)).le
  rw [loss,sub_mul,one_mul,mul_right_comm,P.k_eval (hx.trans P.L.uv)]
  linarith only [mul_lt_mul_of_pos_right hx (mul_pos P.ep P.zp),P.ez,hx]

end View

end
end SPR.N9.Beam

