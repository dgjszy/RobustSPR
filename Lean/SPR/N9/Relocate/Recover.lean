import SPR.N9.Relocate.Fixed

/-!
# Reading the altered coefficient at actual zeros of its companion
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem same_side {t g : ℝ} (hs : C.second t = 0)
    (hb : 0 < C.base.eval t) (he : 0 < ((t-C.η)*(t-C.O))*Q C.η C.O C.v C.y g t) :
    0 < (C.probe g).eval t := by
  rw [C.probe_read,hs,add_zero]
  rw [C.base_read,hs,add_zero] at hb
  apply pos_of_mul_pos_right _ (sq_nonneg ((t-C.η)*(t-C.O)))
  convert mul_pos hb he using 1
  ring

theorem second_x : C.second C.x = 0 := by
  have hs : (C.sheet true false).eval C.x = 0 := by
    rw [sheet,taylor_eval,x,sub_add_cancel]
    exact C.five.zero _ _ (by decide) (by decide)
  rw [second,hs,mul_zero]

theorem second_z : C.second C.z = 0 := by
  have hs : (C.sheet true false).eval C.z = 0 := by
    rw [sheet,taylor_eval,z,sub_add_cancel]
    exact C.one.zero _ _ (by decide) (by decide)
  rw [second,hs,mul_zero]

theorem second_ρ : C.second C.ρ = 0 := by
  rw [second,C.Fplus,sub_self]
  simp only [zero_mul,mul_zero]

variable {t : ℝ} (D : Cut C.η C.O C.v C.y t) (ht : 0 < t) (he : t < C.η)
include ht he

theorem below {x : ℝ} (hx : 0 ≤ x) (hxt : x < t) (hs : C.second x = 0)
    (hb : 0 < C.base.eval x) : 0 < (C.probe D.g).eval x := by
  have hη := hxt.trans he
  have ho := hη.trans (C.ηv.trans (C.vy.trans C.yO))
  apply C.same_side hs hb
  rw [D.factor]
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hη) (sub_neg.mpr ho))
    (mul_pos (sub_pos.mpr hxt) (D.value ht (he.trans C.ηv) C.vy C.yO hx ho))

theorem above {x : ℝ} (hx : C.η < x) (ho : x < C.O) (hs : C.second x = 0)
    (hb : 0 < C.base.eval x) : 0 < (C.probe D.g).eval x := by
  have hh := he.trans hx
  apply C.same_side hs hb
  rw [D.factor]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hx) (sub_neg.mpr ho))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hh)
      (D.value ht (he.trans C.ηv) C.vy C.yO (ht.trans hh).le ho))

theorem between {x : ℝ} (hx : t < x) (hi : x < C.η) (hs : C.second x = 0)
    (hb : 0 < C.base.eval x) : (C.probe D.g).eval x < 0 := by
  have ho := hi.trans (C.ηv.trans (C.vy.trans C.yO))
  rw [C.probe_read,hs,add_zero,D.factor,mul_right_comm]
  rw [C.base_read,hs,add_zero,mul_right_comm] at hb
  exact mul_neg_of_pos_of_neg (pos_of_mul_pos_left hb
    (mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr ho)).le)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hx)
      (D.value ht (he.trans C.ηv) C.vy C.yO (ht.trans hx).le ho))

end Layout

end
end SPR.N9.Relocate
