import SPR.N9.Panel667.First

/-!
# A strict square bound instead of an auxiliary radical
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

def cash := D.w-D.a*D.b*D.cost-D.L*D.chi
def firstCharge := D.chi+D.x*D.cost

theorem chp : 0 < D.firstCharge := add_pos D.chip (mul_pos D.x0 D.costp)

theorem charge_lt :
    D.r*(D.x+D.a)*(D.x+D.b)*D.firstCharge <
    D.w*(D.x*D.r-D.a*D.b)*(1+D.x) := by
  have he : D.R*D.firstCharge = D.T-D.u := by
    have h := D.Rp
    unfold firstCharge chi cost
    field_simp
    linarith only [D.eq]
  have hx : D.R*(1+D.x) = D.T-D.x := by linarith only [D.eq]
  apply lt_of_mul_lt_mul_right _ D.Rp.le
  rw [mul_assoc,mul_comm D.firstCharge,he,mul_assoc _ (1+D.x),mul_comm (1+D.x),hx]
  exact D.reduced_first

theorem wide :
    D.r*(D.a*D.b+D.L*D.x)*D.firstCharge < D.w*(D.x*D.r-D.a*D.b) := by
  have he : (D.a*D.b+D.L*D.x)*(1+D.x) < (D.x+D.a)*(D.x+D.b) := by
    unfold L
    linarith only [mul_pos (sq_pos_of_pos D.x0)
      (mul_pos (sub_pos.mpr D.au) (sub_pos.mpr D.bu))]
  apply lt_of_mul_lt_mul_right _ (add_pos zero_lt_one D.x0).le
  linarith only [D.charge_lt,mul_lt_mul_of_pos_left he (mul_pos D.rp D.chp)]

theorem extracted :
    D.a*D.b*(D.chi+D.w/D.r) + D.L*D.cost*D.x^2 < D.x*D.cash := by
  have he := D.wide
  unfold firstCharge at he
  unfold cash
  have hr := D.rp
  field_simp
  linarith only [he]

theorem paid : 0 < D.cash := by
  have hp := mul_pos (mul_pos D.ap D.bp) (add_pos D.chip (div_pos D.wp D.rp))
  have ht := mul_pos (mul_pos D.lp D.costp) (sq_pos_of_pos D.x0)
  exact pos_of_mul_pos_right ((add_pos hp ht).trans D.extracted) D.x0.le

theorem square : 4*D.a*D.b*D.a*D.cost*(D.chi+D.w/D.r) < D.cash^2 := by
  let A := D.a*D.b*(D.chi+D.w/D.r)
  let B := D.a*D.cost*D.x^2
  have ha : 0 < A := mul_pos (mul_pos D.ap D.bp) (add_pos D.chip (div_pos D.wp D.rp))
  have hb : 0 < B := mul_pos (mul_pos D.ap D.costp) (sq_pos_of_pos D.x0)
  have ht : A+B < D.x*D.cash := by
    unfold A B
    linarith only [D.extracted,mul_lt_mul_of_pos_right D.Lgt
      (mul_pos D.costp (sq_pos_of_pos D.x0))]
  have hs := pow_lt_pow_left₀ ht (add_pos ha hb).le (by decide : 2 ≠ 0)
  have he : 4*A*B < (D.x*D.cash)^2 := by linarith only [hs,sq_nonneg (A-B)]
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos D.x0).le
  unfold A B at he
  convert he using 1 <;> ring

end
end SPR.N9.LastSeven.Panel
