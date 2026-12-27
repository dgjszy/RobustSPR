import SPR.N9.Pencil.Band

/-!
# The two middle contacts share all five large factors
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Middle
variable (M : Limit.Model ptn)

abbrev w := M.D.w
abbrev pe := (M.D.P false).coeff 4
abbrev po := (M.D.P true).coeff 4
def base := w M 7 * (E M).δ / ((H M).n * w M 6 * w M 8)
def common (t : ℝ) := ((H M).π-t) * ((H M).γ-t) * ((H M).δ-t) *
    (w M 6-t) * (w M 8-t)
def left (t : ℝ) := t * (t-w M 2) * (w M 4-t) * (t-(H M).ρ)
def right (u : Bool) (t : ℝ) := (t-w M 1) * (w M 3-t) * (w M 5-t) *
    (M.D.A false u).eval t

theorem bp : 0 < base M :=
  div_pos (mul_pos (M.wp 7 (by decide) (by decide)) (E M).dp)
    (mul_pos (mul_pos (H M).np (M.wp 6 (by decide) (by decide)))
      (M.wp 8 (by decide) (by decide)))

open SPR.General.RadiusBound

theorem weak_eval (e : Bool) (t : ℝ) :
    (M.D.P e).eval t = (M.D.P e).coeff 4 *
      ((t-w M (level e 0))*(t-w M (level e 1))*(t-w M (level e 2))*(t-w M (level e 3))) := by
  have ho : StrictMono (fun j ↦ M.D.w (level e j)) := by
    intro i j hij
    apply M.wm <;> unfold level <;> cases e <;> simp <;> omega
  have he := congrArg (eval t) (Shift.factor ho.injective (M.deg e) (M.weak e))
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

theorem equal {t : ℝ} {u : Bool} (h : (M.D.Q u true).eval t = 0) :
    pe M * right M u t * (w M 7-t) = po M * left M t * common M t := by
  simp only [Normal.Data.Q,eval_add,eval_mul,eval_X,weak_eval,edge_eval M true true,
    M.monic,one_mul] at h
  change pe M * ((t-w M 1)*(t-w M 3)*(t-w M 5)*(t-w M 7)) * (M.D.A false u).eval t +
    t * (po M * ((t-w M 2)*(t-w M 4)*(t-w M 6)*(t-w M 8))) *
    ((t-(H M).ρ)*(t-(H M).π)*(t-(H M).γ)*(t-(H M).δ)) = 0 at h
  unfold right left common
  simp only [← neg_sub (w M 3) t,← neg_sub (w M 4) t,← neg_sub (w M 5) t,
    ← neg_sub (w M 6) t,← neg_sub (w M 7) t,← neg_sub (w M 8) t,
    ← neg_sub (H M).π t,← neg_sub (H M).γ t,← neg_sub (H M).δ t] at h
  generalize t-w M 1 = a, t-w M 2 = b, w M 3-t = c, w M 4-t = d, w M 5-t = e,
    w M 6-t = f, w M 7-t = g, w M 8-t = j, t-(H M).ρ = r, (H M).π-t = p,
    (H M).γ-t = y, (H M).δ-t = z at h ⊢
  linarith only [h]

end Middle
end
end SPR.N9.Pencil

