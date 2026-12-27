import SPR.N9.DoubleFour.Normal

/-!
# Exact tangent readings at both 22 nodes
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain DoubleFour

noncomputable section

variable (L : Layout 5)


open Tilt

theorem jet44 {t : ℝ} (ha : L.c < t) (hb : t < L.d) :
    Jet L.R t (L.width44.line t +
      2 * (1/(t-L.a) + 1/(t-L.b) + 1/(t-L.x) + 1/(t-L.y))) := by
  have hp := L.line_pos (L.cp.trans ha)
  have hn : Jet (C L.lower * X + C L.intercept) t (L.width44.line t) := by
    refine ⟨?_,?_⟩
    · simp only [eval_add,eval_mul,eval_C,eval_X]
      exact hp.ne'
    · simp only [map_add,derivative_mul,derivative_C,zero_mul,derivative_X,mul_one,zero_add,
        add_zero,eval_add,eval_mul,eval_C,eval_X]
      exact (div_mul_cancel₀ _ hp.ne').symm
  rw [L.square]
  exact hn.mul ((((Jet.line (L.ac.trans ha).ne').mul (Jet.line (L.bc.trans ha).ne')).mul
    (Jet.line (hb.trans L.dx).ne)).mul (Jet.line (hb.trans L.dy₅).ne)).square

theorem read44 {up : Bool} (p : Pin L.D 2 up) :
    L.width44.rate p.t = actual L.geometry p.t - 2/(L.y-p.t) + L.extra44 p.t := by
  have hc : L.c < p.t := p.left 2 (by decide) (by decide)
  have hd : p.t < L.d := p.right 4 (by decide) (by decide)
  have hj := hd.trans (L.dγ.trans L.γj)
  have hz := hj.trans L.cz₅
  have hW := Jet.self (L.valid.pos true p.t p.pos).ne'
  have hh := ((Jet.at_X p.pos).mul (L.odd_jet hc.ne' hd.ne hj.ne hz.ne)).mul hW
  have hn : Jet (-(X * L.D.P true * L.W)) p.t
      (1/p.t+(1/(p.t-L.c)+1/(p.t-L.d)+1/(p.t-L.j)+1/(p.t-L.z))+L.width44.logW p.t) := by
    refine ⟨by rw [eval_neg]; exact neg_ne_zero.mpr hh.ne,?_⟩
    rw [map_neg,eval_neg,eval_neg,mul_neg]
    exact congrArg Neg.neg hh.value
  have e : L.R - -(X * L.D.P true * L.W) = L.Q := by rw [← L.R_eq]; ring
  have h := (L.jet44 hc hd).contact hn (m := 9)
    (by rw [e]; exact L.valid.sheet true true) p.pos
    (by rw [e]; exact p.zero true true (by decide) (by decide))
  rw [← neg_sub L.x p.t,← neg_sub L.y p.t,← neg_sub L.d p.t,← neg_sub L.j p.t,
    ← neg_sub L.z p.t] at h
  change _ = 2/(p.t-L.a)+2/(p.t-L.b)-1/(p.t-L.c)+1/(L.d-p.t)-2/(L.x-p.t) -
    2/(L.y-p.t)+L.extra44 p.t
  rw [Width.rate,extra44]
  simp only [div_eq_mul_inv,inv_neg] at h ⊢
  linarith only [h]


end
end SPR.N9.Crown.Layout


