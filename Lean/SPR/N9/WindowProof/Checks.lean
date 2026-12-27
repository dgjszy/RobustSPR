import SPR.N9.WindowProof.Credit

/-!
# Three real tests for the early price

Two follow by dropping a factor at most one. The last test keeps
the loss 1 - r before transferring the discounted share.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

def ask (v : Data9) := (1 - v.U) * v.θ
def savingTerm (v : Data9) := (1 - v.t) * (v.d * v.S / v.pair)
def den (v : Data9) := 1 - v.W * (v.e * v.x)

theorem ask_pos (v : Data9) : 0 < ask v := mul_pos (sub_pos.mpr v.Uu) v.θp

theorem den_pos (v : Data9) : 0 < den v :=
  sub_pos.mpr ((mul_lt_of_lt_one_left (mul_pos v.ep v.xp) v.Wu).trans v.ex)

theorem saving_pos (v : Data9) : 0 ≤ savingTerm v :=
  mul_nonneg (sub_pos.mpr v.tu).le (div_nonneg (mul_nonneg v.dp.le v.Sp) v.pairp.le)

theorem early_ask (h : Laws v) : ask v * v.d ≤ (1 - v.r) * v.t * (v.d + v.y) := by
  have ht := base_third h
  have hp : paid v ≤ v.t := div_le_div_of_nonneg_right (sub_le_sub_left v.eP.le _)
    (sub_pos.mpr v.eu).le
  have hs : v.s - v.r ≤ v.s * (1 - v.r) := by
    linarith only [mul_le_of_le_one_left v.rp.le v.su.le]
  have hr := sub_pos.mpr (v.rc.trans v.cs)
  have hd := add_pos v.dp v.yp
  apply le_of_mul_le_mul_left _ v.sp
  rw [ask]
  linarith only [ht,mul_le_mul_of_nonneg_right
    (mul_le_mul hs hp (paid_pos v).le (mul_pos v.sp (sub_pos.mpr v.ru)).le) hd.le]

theorem weak_ask (h : Laws v) : ask v * v.d ≤ v.t * (v.d + v.y) := by
  exact (early_ask h).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left v.tp.le (sub_le_self _ v.rp.le)) (add_pos v.dp v.yp).le)

theorem pair_high (v : Data9) : v.y ≤ v.pair := by
  rw [LowWindow.Chart.pair,add_sq,Real.sq_sqrt v.yp.le,Real.sq_sqrt v.np.le]
  have hn := v.np
  have hp := Real.sqrt_nonneg v.y
  have hq := Real.sqrt_nonneg v.n
  linarith only [hn,mul_nonneg hp hq]

theorem arc_rest (h : Laws v) :
    (v.t - savingTerm v) * (1 - v.c * v.x) ≤ v.W * v.V := by
  have ht : v.t - savingTerm v ≤ W₁ v := sub_le_iff_le_add.mpr (arc h)
  rwa [W₁,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr v.cx)] at ht

theorem first_test (h : Laws v) : (ask v - 1) * (1 - v.c * v.x) ≤ v.y * v.W := by
  have hy : v.d * v.S / v.pair * v.y ≤ v.d := by
    refine (mul_le_mul_of_nonneg_left (pair_high v)
      (div_nonneg (mul_nonneg v.dp.le v.Sp) v.pairp.le)).trans ?_
    rw [div_mul_cancel₀ _ v.pairp.ne']
    exact mul_le_of_le_one_right v.dp.le v.Su
  have hh : (ask v - 1) * v.d ≤ (v.t - savingTerm v) * v.y := by
    rw [savingTerm]
    linarith only [weak_ask h,mul_le_mul_of_nonneg_left hy (sub_pos.mpr v.tu).le]
  have hv : v.V ≤ v.d := sub_le_sub_left (mul_le_mul_of_nonneg_right v.es.le v.xp.le) _
  have ht := (arc_rest h).trans (mul_le_mul_of_nonneg_left hv v.Wp.le)
  apply le_of_mul_le_mul_right _ v.dp
  linarith only [mul_le_mul_of_nonneg_right hh (sub_pos.mpr v.cx).le,
    mul_le_mul_of_nonneg_right ht v.yp.le]

theorem pay_den (v : Data9) :
    (1 - v.r) * den v ≤ 1 - v.c * v.x + v.W * ((1 - v.e) * v.x) := by
  rw [den]
  have hw := mul_nonneg v.rp.le (mul_nonneg v.Wp.le
    (mul_nonneg (sub_pos.mpr v.eu).le v.xp.le))
  linarith only [hw,mul_nonneg v.rp.le (sub_pos.mpr v.xu).le,
    congrArg (fun a => a * v.x) (W_eq v)]

theorem offset (h : Laws v) :
    (1 - v.r) * v.t ≤ v.W * v.d / den v + savingTerm v := by
  suffices hh : (1 - v.r) * (v.t - savingTerm v) ≤ v.W * v.d / den v by
    linarith only [hh,mul_nonneg v.rp.le (saving_pos v)]
  rcases le_total v.t (savingTerm v) with h₀|h₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr v.ru).le
      (sub_nonpos.mpr h₀)).trans (div_nonneg (mul_pos v.Wp v.dp).le (den_pos v).le)
  have hv : v.V = v.d - (1 - v.e) * v.x * v.t := by
    rw [LowWindow.Chart.V,LowWindow.Chart.d]
    linarith only [congrArg (fun a => a * v.x) v.low]
  have hr := arc_rest h
  rw [hv] at hr
  rw [le_div_iff₀ (den_pos v)]
  have hn := mul_le_mul_of_nonneg_right (pay_den v) (sub_nonneg.mpr h₀)
  linarith only [hr,hn,mul_nonneg (saving_pos v)
    (mul_nonneg v.Wp.le (mul_nonneg (sub_pos.mpr v.eu).le v.xp.le))]

theorem last_test (h : Laws v) :
    ask v ≤ (v.d + v.y) * (v.W / den v + v.S * (1 - v.t) / v.pair) := by
  apply le_of_mul_le_mul_right _ v.dp
  apply (early_ask h).trans
  apply (mul_le_mul_of_nonneg_right (offset h) (add_pos v.dp v.yp).le).trans_eq
  rw [savingTerm]
  ring

end SPR.N9.WindowProof
end
