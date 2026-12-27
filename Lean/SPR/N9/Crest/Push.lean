import SPR.N9.Crest.Move

/-!
# Move both readings to their outer endpoints simultaneously
-/
namespace SPR.N9.Crest
noncomputable section

namespace Descent
variable (P : Descent)

theorem extra_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    0 < P.extra x y := by
  have hp := hx.trans hxy
  have hk := (mul_lt_of_lt_one_left P.mp P.k1).trans P.m1
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr P.k1) P.mp)
    (div_pos (add_pos P.cp hx) (unit_mul hx (hxy.trans hy) hk.le)))
    (div_pos (add_pos_of_nonneg_of_pos P.sz hp) (unit_mul hp hy P.m1.le))

theorem extra_mono : P.extra P.t P.u ≤ P.extra P.b P.h := by
  have h {x y w d : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
      (hw : 0 ≤ w) (hp : 0 < d) (hd : d < 1) :
      (w + x) / (1 - d * x) ≤ (w + y) / (1 - d * y) :=
    div_le_div₀ (add_pos_of_nonneg_of_pos hw (hx.trans hxy)).le
      (add_le_add_right hxy.le _) (unit_mul (hx.trans hxy) hy hd.le)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy.le hp.le) _)
  have hk := (mul_lt_of_lt_one_left P.mp P.k1).trans P.m1
  have hi := h P.tp P.tb (P.bh.trans P.h1) P.cp.le (mul_pos P.kp P.mp) hk
  have hj := h P.up P.uh P.h1 P.sz P.mp P.m1
  unfold extra
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (mul_pos (sub_pos.mpr P.k1) P.mp).le)
    hj (div_pos (add_pos_of_nonneg_of_pos P.sz P.up)
      (unit_mul P.up (P.uh.trans P.h1) P.m1.le)).le
    (mul_pos (mul_pos (sub_pos.mpr P.k1) P.mp)
      (div_pos (add_pos P.cp P.bp) (unit_mul P.bp (P.bh.trans P.h1) hk.le))).le

theorem test_mono : P.test P.t P.u ≤ P.test P.b P.h := by
  have ht := add_pos_of_nonneg_of_pos P.sz P.tp
  have hb := add_pos_of_nonneg_of_pos P.sz P.bp
  have hu := add_pos P.cp P.up
  have hh := add_pos P.cp P.hp
  have hl : (P.t - P.a) / (P.s + P.t) ≤ (P.b - P.a) / (P.s + P.b) := by
    rw [div_le_div_iff₀ ht hb]
    linarith only [mul_pos (sub_pos.mpr P.tb) (add_pos_of_nonneg_of_pos P.sz P.ap)]
  have hr : P.u / (P.c + P.u) ≤ P.h / (P.c + P.h) := by
    rw [div_le_div_iff₀ hu hh]
    linarith only [mul_pos (sub_pos.mpr P.uh) P.cp]
  have hp := div_pos (sub_pos.mpr (P.at'.trans P.tb)) hb
  have he := mul_le_mul hl hr (div_pos P.up hu).le hp.le
  exact mul_le_mul he (add_le_add_right P.extra_mono _)
    (add_pos (sub_pos.mpr P.sc) (P.extra_pos P.tp P.tu (P.uh.trans P.h1))).le
    (mul_pos hp (div_pos P.hp hh)).le

theorem pushed :
    fee P.a P.k P.μ P.h * ((P.c + P.h) * (P.s + P.b)) <
    fee P.a P.k P.μ P.b * ((P.c + P.b) * (P.s + P.h)) :=
  (P.factor (P.at'.trans P.tb) P.bh P.h1).mpr
    (((P.factor P.at' P.tu (P.uh.trans P.h1)).mp P.dec).trans_le P.test_mono)

end Descent
end
end SPR.N9.Crest
