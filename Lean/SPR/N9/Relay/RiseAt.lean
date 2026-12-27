import SPR.N9.Relay.Partial

/-!
# An ordered comparison through the first weak zero without derivatives
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def score (t : ℝ) := t-2*T.u+(T.u^2/T.c)*(1-T.parts t)

theorem score_lt {x y : ℝ} (h : x < y) (hy : y < T.c) : T.score x < T.score y :=
  add_lt_add (sub_lt_sub_right h _) (mul_lt_mul_of_pos_left
    (sub_lt_sub_left (T.parts_lt h hy) _) (div_pos (sq_pos_of_pos T.up) T.cp))

theorem identity {t : ℝ} (h : t < T.c) :
    (1-T.phi t)*(T.u-t)^2 = t*T.score t := by
  have ht : T.phi t = (1-t/T.c)/(1-t/T.u)^2 *
      (1+t*(T.price₁/(T.v-t)+T.price₂/(T.q-t))) := by
    rw [← T.partial_sum h,div_mul_div_comm,phi]
    congr 1 <;> ac_rfl
  have hp : T.parts t = (T.c-t)*(T.price₁/(T.v-t)+T.price₂/(T.q-t)) := by
    unfold parts
    ring
  have hu := T.up
  have hc := T.cp
  have hd := sub_pos.mpr (h.trans T.cu)
  rw [score,hp,ht,show 1-t/T.u = (T.u-t)/T.u by field_simp]
  generalize T.price₁/(T.v-t)+T.price₂/(T.q-t) = p
  field_simp
  ring

theorem score_pos : 0 < T.score T.r := by
  have h := mul_pos (sub_pos.mpr T.phi_lt_one) (sq_pos_of_pos (sub_pos.mpr T.ru))
  rw [T.identity T.F.rc] at h
  exact pos_of_mul_pos_right h T.rp.le

theorem left {t : ℝ} (ht : 0 < t) (h : t < T.r) : T.phi T.r < T.phi t := by
  by_contra! hn
  have hu := pow_le_pow_left₀ (sub_pos.mpr T.ru).le (sub_le_sub_left h.le T.u) 2
  have hs := mul_le_mul (sub_le_sub_left hn 1) hu (sq_nonneg _)
    (sub_pos.mpr (hn.trans_lt T.phi_lt_one)).le
  rw [T.identity T.F.rc,T.identity (h.trans T.F.rc)] at hs
  exact ((mul_lt_mul_of_pos_left (T.score_lt h T.F.rc) ht).trans
    (mul_lt_mul_of_pos_right h T.score_pos)).not_ge hs

theorem right {t : ℝ} (hr : T.r < t) (h : t < T.c) : T.phi t < T.phi T.r := by
  by_contra! hn
  have hu := pow_le_pow_left₀ (sub_pos.mpr (h.trans T.cu)).le (sub_le_sub_left hr.le T.u) 2
  have hs := mul_le_mul (sub_le_sub_left hn 1) hu (sq_nonneg _)
    (sub_pos.mpr T.phi_lt_one).le
  rw [T.identity h,T.identity T.F.rc] at hs
  exact ((mul_lt_mul_of_pos_right hr T.score_pos).trans
    (mul_lt_mul_of_pos_left (T.score_lt hr h) (T.rp.trans hr))).not_ge hs

end Rows

end
end SPR.N9.Relay

