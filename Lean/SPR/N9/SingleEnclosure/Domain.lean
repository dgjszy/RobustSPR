import SPR.N9.SingleEnclosure.Laws

/-!
# Initial compact bounds and the positive gaps used for division
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale
variable {t : Layout}

theorem q_mul (t : Layout) : t.a * t.q = t.r := by
  rw [Layout.q,mul_div_cancel₀ _ t.ap.ne']

theorem p_mul (t : Layout) : t.p * t.η = t.a := by
  rw [Layout.p,div_mul_cancel₀ _ t.ep.ne']

theorem o_mul (t : Layout) : t.o * (1 - t.a) = t.s - 1 := by
  rw [Layout.o,div_mul_cancel₀ _ (sub_pos.mpr t.aw).ne']

theorem κ_eq (t : Layout) : t.X * (1 - t.K) = t.κ := by
  have hx := t.xp
  have hb := t.βp
  rw [Layout.X,Layout.K,Layout.κ]
  field_simp
  ring

theorem N_eq (t : Layout) : t.X * (1 - t.M) = t.N := by
  have hx := t.xp
  have hn := t.np
  rw [Layout.X,Layout.M,Layout.N]
  field_simp
  ring

theorem H_eq (t : Layout) : t.X * (1 - t.H) = 1 / t.h := by
  have hx := t.xp
  have hh := t.hp
  rw [Layout.X,Layout.H]
  field_simp
  ring

theorem overhead (t : Layout) : 1 ≤ t.overhead := by
  have hh : t.r ≤ t.q := by
    exact (q_mul t).symm.trans_le (mul_le_of_le_one_left t.qp.le t.aw.le)
  exact one_le_mul_of_one_le_of_one_le ((one_le_div (sub_pos.mpr t.q1)).mpr
    (sub_le_sub_left hh _)) ((le_add_of_nonneg_right
      (mul_pos (sub_pos.mpr t.aw) t.loss_pos).le).trans (t.amplifies t.aw le_rfl))

theorem κ1 (t : Layout) : t.κ < 1 := t.kX.trans t.X1
theorem N1 (t : Layout) : t.N < 1 := t.nk.trans (κ1 t)
theorem H1 (t : Layout) : t.H < 1 := t.HM.trans t.M1
theorem K1 (t : Layout) : t.K < 1 := t.KH.trans (H1 t)

namespace Laws
variable (h : Laws t)
include h

theorem half : t.q < 1 / 2 := by
  rw [Layout.q,div_lt_div_iff₀ t.ap (by norm_num)]
  linarith only [h.outer.first]

theorem σ1 : t.σ < 1 := by
  have he := mul_pos (sub_pos.mpr t.ew) (sub_pos.mpr t.q1)
  have hh : t.q < t.s * t.q / t.b := by
    rw [lt_div_iff₀ t.bp,mul_comm]
    exact mul_lt_mul_of_pos_right t.bs t.qp
  have hm := mul_lt_mul_of_pos_left (sub_lt_sub_left hh 1) (sub_pos.mpr t.bw)
  have hn := mul_lt_mul_of_pos_right (sub_lt_sub_left t.eb 1) (sub_pos.mpr t.q1)
  apply (mul_lt_mul_iff_left₀ he).mp
  linarith only [hm,hn,h.chord]

theorem o2 : t.o < 2 := by
  have hp : t.o ≤ t.fee := by
    rw [Layout.fee,le_div_iff₀ t.sigp]
    exact mul_le_mul_of_nonneg_left (h.σ1.le.trans (overhead t)) t.op.le
  have he := mul_pos (sub_pos.mpr t.ew) (add_pos
    (div_pos t.kp (sub_pos.mpr (κ1 t))) (div_pos t.Np (sub_pos.mpr (N1 t))))
  linarith only [hp,he,h.slope,t.ep]

end Laws
end SPR.N9.SingleEnclosure
end
