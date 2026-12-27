import SPR.N9.Quartet.IncomingRate
import SPR.N9.Quartet.Price
import SPR.N9.Quartet.Reduction

/-!
# The movable left minimum with its original logarithmic derivative
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


open SPR.N8.Fourth (Rate)

def pot (t : ℝ) := I.factor t * I.b L.p ^ 2

theorem pot_m : 0 < I.pot L.m :=
  mul_pos (I.factor_pos L.mpos (L.mp.trans L.pl)) (sq_pos_of_pos I.bp)

theorem pot_p : 0 < I.pot L.p :=
  mul_pos (I.factor_pos L.pp L.pl) (sq_pos_of_pos I.bp)

theorem movement : (1 + I.cost) * I.pot L.m < I.pot L.p := by
  unfold pot
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right I.factor_ratio (sq_pos_of_pos I.bp)

theorem contact_bound {a W : ℝ}
    (hz : ∃ b, HasDerivAt I.Zed b L.m ∧ b / I.b L.p < W)
    (ha : HasDerivAt I.gamma a L.m) :
    L.gain * L.f L.m = I.pot L.m * (I.gamma L.m * I.r ^ 2) ∧
      I.gamma L.m * I.r ^ 2 * I.input <
        I.gamma L.m * (I.r ^ 2 * I.slope L.m + 2 * I.r * W) + a * I.r ^ 2 := by
  obtain ⟨b,hb,hb₀⟩ := hz
  have hh := (I.main L.mpos (L.mp.trans L.pl) ha).mul (hb.pow 2)
  obtain ⟨he,hg⟩ := I.input_rate I.left_product hh
  simp only [Pi.pow_apply] at he hg
  have hp := I.bp
  have hr : I.r * I.b L.p = I.Zed L.m := div_mul_cancel₀ _ hp.ne'
  have h₁ : L.gain * L.f L.m = I.pot L.m * (I.gamma L.m * I.r ^ 2) := by
    rw [←he,←hr,pot,G]
    ring
  refine ⟨h₁,?_⟩
  rw [h₁,←hr] at hg
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hg
  have h₂ := mul_lt_mul_of_pos_left hb₀
    (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) I.front_move.1) I.rp)
  have heq : I.gamma L.m * I.r ^ 2 * I.input =
      I.gamma L.m * I.r ^ 2 * I.slope L.m + a * I.r ^ 2 +
      2 * I.gamma L.m * I.r * (b / I.b L.p) := by
    apply mul_left_cancel₀ I.pot_m.ne'
    unfold pot at *
    unfold G at hg
    have hc := div_mul_cancel₀ b hp.ne'
    linear_combination -hg - 2 * I.factor L.m * I.gamma L.m * I.r * I.b L.p * hc
  linarith only [heq,h₂]

theorem in_contact {a : ℝ} (ha : HasDerivAt I.gamma a L.m) :
    L.gain * L.f L.m = I.pot L.m * (I.gamma L.m * I.r ^ 2) ∧
      I.gamma L.m * I.r ^ 2 * I.input <
        I.gamma L.m * (I.r ^ 2 * I.slope L.m + 2 * I.r * I.price) + a * I.r ^ 2 :=
  I.contact_bound I.z_rate ha

end Plot

end
end SPR.N9.Quartet
