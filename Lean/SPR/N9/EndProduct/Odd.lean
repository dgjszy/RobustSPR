import SPR.N9.EndProduct.Translate

/-!
# The chord at the first two lower odd roots and the third power at the upper end
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem ξA : M.ξ < M.A := M.ξπ.trans (M.πi.trans M.iA)
theorem AB : M.A < M.B := M.Af.trans (M.fg.trans M.gB)
theorem ηB : M.η < M.B := M.ηξ.trans (M.ξA.trans M.AB)
theorem aB : M.a < M.B := M.ag.trans M.gB
theorem LN : M.L < M.N := M.Lw.trans (M.wj.trans (M.jy.trans M.yN))
theorem NW : M.N < M.W := M.Nδ.trans (M.δm.trans (M.mq.trans (M.qn.trans M.nW)))
theorem BL : M.B < M.L := M.Bp.trans M.pL
theorem BN : M.B < M.N := M.BL.trans M.LN

theorem paired :
    (M.L-M.a)*(M.o-M.a) < (M.N-M.a)*(M.W-M.a) := by
  have hp := sub_pos.mpr M.aη
  have hb := sub_lt_sub_right M.ηB M.a
  have hm := M.mono_width true (M.init.trans M.aη.le) M.ηB.le
  have hs : M.shift.eval (M.η-M.a) ≤ M.shift.eval (M.B-M.a) := by
    simp only [shift,taylor_eval,sub_add_cancel]
    exact hm
  have he := SPR.N9.Return.chord_zero M.shift_positive hp hb
  rw [M.shift_eta,M.shift_B,M.shift_zero,sub_sub_sub_cancel_right] at he
  rw [M.shift_eta,M.shift_B] at hs
  apply SPR.N9.Return.late_pair hp (sub_lt_sub_right M.ηξ M.a) (sub_lt_sub_right M.ξA M.a)
    (sub_lt_sub_right M.AB M.a) (sub_lt_sub_right M.BN M.a) (sub_lt_sub_right M.NW M.a)
  · simpa only [sub_sub_sub_cancel_right] using hs
  simpa only [sub_sub_sub_cancel_right] using he

theorem third_power {D : ℝ[X]} (hd : D.natDegree ≤ 3) (hc : ∀ i, 0 ≤ D.coeff i)
    {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    x^3*D.eval y ≤ y^3*D.eval x := by
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h : i ≤ 3 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd
  have he := pow_le_pow_left₀ hx.le hy.le (3-i)
  have ht := mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg (hc i) (pow_nonneg hx.le i)) (pow_nonneg (hx.trans hy).le i))
  conv_lhs => rw [← Nat.add_sub_of_le h, pow_add]
  conv_rhs => rw [← Nat.add_sub_of_le h, pow_add]
  convert ht using 1 <;> ring

end
end SPR.N9.LastSeven.Face
