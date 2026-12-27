import SPR.N8.Stack.Cubic

/-!
# The true upper odd product and the last weak odd zero
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

theorem jn : (place W R h).j < (place W R h).n :=
  lt_of_le_of_lt (show (place W R h).j ≤ W.band o 6 true from R.le_band _ _ rfl)
    (W.band_lt o (by decide))

theorem upper_values :
    let A := place W R h
    let S := View.spectrum K W.poly o false true
    0 < S.eval A.j ∧ ∃ c, 0 < c ∧ S.eval A.h = c * oddProduct A A.h ∧
      c * oddProduct A A.x < S.eval A.x := by
  let A := place W R h
  let S := View.spectrum K W.poly o false true
  let P := ev o (evenAxis W.poly)
  let F := E K o false
  have hstart : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have hp : 0 < P.eval 0 := W.positive_at_start _ hstart
  have hf : 0 < F.eval 0 := E_zero W.stable _ _
  have pn : P ≠ 0 := by intro he; simp [he] at hp
  have fn : F ≠ 0 := by intro he; simp [he] at hf
  have h₁ := ((R.four o).top hp A.rp).1
  have h₂ := ((W.even_four o false).top hf A.αp).1
  obtain ⟨m,hm,hT⟩ := odd R h
  let c := m*(-(H K o true).coeff 3)
  have he (t : ℝ) : S.eval t = P.eval t*F.eval t+c*oddProduct A t := by
    change (P * F + X*od o (oddAxis W.poly)*H K o true : ℝ[X]).eval t = _
    rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X,hT,W.odd_factor]
    dsimp only [oddProduct,c,third,A,place,P,F]
    ring
  have hx := A.xy.trans (A.yh.trans A.hj)
  have hh : 0 < P.eval A.j*F.eval A.j := by
    rw [(R.four o).factor pn,(W.even_four o false).factor fn]
    have hp' := sub_neg.mpr (A.sx.trans hx)
    have hr := sub_neg.mpr (A.rs.trans (A.sx.trans hx))
    have ht := sub_neg.mpr A.hj
    have hk := sub_neg.mpr (A.ky.trans (A.yh.trans A.hj))
    have hl := sub_neg.mpr (A.iv.trans (A.vx.trans hx))
    have ha := sub_neg.mpr (A.αc.trans (A.ca.trans (A.ab.trans (A.bx.trans hx))))
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₁ hr) hp') ht) (sub_pos.mpr A.jl))
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₂ ha) hl) hk) (sub_pos.mpr (jn R h)))
  change 0 < S.eval A.j ∧ ∃ c, 0 < c ∧ S.eval A.h = c*oddProduct A A.h ∧
    c*oddProduct A A.x < S.eval A.x
  refine ⟨?_,c,mul_pos hm (neg_pos.mpr (H_top K _ W.stable _)),?_,?_⟩
  · rw [he,show oddProduct A A.j = 0 by simp [oddProduct],mul_zero,add_zero]
    exact hh
  · rw [he,show P.eval A.h = 0 from (R.four o).third,zero_mul,zero_add]
  · have cx := h.2.2.2.2.2.2.2.2.2.2.2.1
    have hx' := W.actual_odd o x
    rw [cx,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hx'
    obtain ⟨qx,_,ex⟩ := W.fourth_row o x cx
    have hv : (H K o false).eval A.x < 0 := hx'
    have hh' : 0 < P.eval A.x*F.eval A.x := by
      change P.eval A.x*F.eval A.x + _ = 0 at ex
      rw [eq_neg_of_add_eq_zero_left ex]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos A.xp qx) hv)
    rw [he]
    exact lt_add_of_pos_left _ hh'

end
end SPR.N8.Stack
