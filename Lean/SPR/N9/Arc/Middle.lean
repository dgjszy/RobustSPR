import SPR.N9.Arc.Layout

/-!
# The middle readings have opposite margins against the lower odd edge
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

variable (u : Pin L.D 3 false) (v : Pin L.D 3 true)

theorem cu : L.c < u.t := u.left 2 (by decide) (by decide)
theorem vd : v.t < L.d := v.right 4 (by decide) (by decide)
theorem uv : u.t < v.t := (u.before false false 1 (by decide) (by decide)).trans
  ((L.valid.bands false false true true 1 1 (by decide)).trans
    (v.after true true 1 (by decide) (by decide)))

theorem at_three {up : Bool} (t : Pin L.D 3 up) :
    L.S.eval t.t = -(t.t * (L.D.P true).eval t.t * L.W.eval t.t) := by
  have he := t.zero false true (by decide) (by decide)
  simp only [S,W,Data.Q,Data.W,eval_add,eval_mul,eval_sub,eval_X] at he ⊢
  linarith only [he]

theorem third_width :
    step u.t v.t L.η + step u.t v.t L.B + step u.t v.t L.N + step u.t v.t L.o <
      growth u.t v.t L.W := by
  have hu := L.ηb.trans (L.bc.trans (L.cu u))
  have hv := (L.vd v).trans (L.dx.trans L.xB)
  have ha := L.valid.second true false hu ((L.uv u v).trans hv)
  have hb := L.valid.second true false (hu.trans (L.uv u v)) hv
  have hc := L.valid.second true true
    (show L.D.z true true 0 < u.t from L.valid.after true true 0 3
      (by decide) (by decide) (by decide) (by decide) |>.trans (u.left 3 (by decide) (by decide)))
    ((u.before false false 1 (by decide) (by decide)).trans
      (L.valid.bands false false true true 1 1 (by decide)))
  have hd := L.valid.third true true (v.after true true 1 (by decide) (by decide))
    (v.before true true 2 (by decide) (by decide))
  have h₁ : L.W.eval u.t < -L.H.eval u.t := by
    rw [W,Data.W,H,eval_sub]
    linarith only [hc]
  have h₂ : -L.H.eval v.t < L.W.eval v.t := by
    rw [W,Data.W,H,eval_sub]
    linarith only [hd]
  have h₃ : 0 < L.W.eval u.t := L.valid.pos true _ u.pos
  have h₄ := neg_pos.mpr hb
  have h : growth u.t v.t L.H < growth u.t v.t L.W := by
    rw [growth,growth,← change_neg (L.H.eval u.t) (L.H.eval v.t)]
    exact change_lt (neg_pos.mpr ha) h₄ h₃ (h₄.trans h₂)
      ((mul_lt_mul_of_pos_left h₁ h₄).trans
        (mul_lt_mul_of_pos_right h₂ (neg_pos.mpr ha)))
  rw [H,factor_growth (L.valid.z_order true false).injective (L.valid.edge true false)
    (L.valid.root true false) ha.ne hb.ne,Fin.sum_univ_four] at h
  exact h

theorem middle :
    step u.t v.t 0 + (step u.t v.t L.c + step u.t v.t L.d + step u.t v.t L.j +
      step u.t v.t L.z) + (step u.t v.t L.η + step u.t v.t L.B + step u.t v.t L.N +
        step u.t v.t L.o) < growth u.t v.t L.S := by
  have hx := mul_ne_zero u.pos.ne' (u.sign true).ne
  have hy := mul_ne_zero v.pos.ne' (v.sign true).ne
  rw [growth,L.at_three u,L.at_three v,change_neg,change_mul hx hy
    (L.valid.pos true _ u.pos).ne' (L.valid.pos true _ v.pos).ne',
    change_mul u.pos.ne' v.pos.ne' (u.sign true).ne (v.sign true).ne]
  have he := u.weak_growth v L.valid true
  have hh := add_lt_add_right (L.third_width u v)
    (step u.t v.t 0 + growth u.t v.t (L.D.P true))
  rw [step,sub_zero,sub_zero,he] at hh
  rw [step,sub_zero,sub_zero]
  unfold growth at he
  rw [he]
  exact hh

end Layout

end
end SPR.N9.Arc

