import SPR.N9.Bend.FanOrder

/-!
# Strict growth at the lower corner using the actual width
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem Ef : 0 < L.E.eval L.f := L.ok.pos false L.f L.fp
theorem Eg : 0 < L.E.eval L.g := L.ok.pos false L.g L.gp
theorem Xf : 0 < L.X.eval L.f := L.low.sign false
theorem Xg : 0 < L.X.eval L.g := L.high.sign false

theorem read {up : Bool} (p : Pin L.D 4 up) :
    L.P.eval p.t = L.X.eval p.t * L.E.eval p.t := by
  have h := p.zero false false (by decide) (by decide)
  simp only [P,X,E,Data.W,Data.Q,eval_sub,eval_add,eval_mul] at h ⊢
  linarith only [h]

theorem Pf : 0 < L.P.eval L.f := by
  rw [f,L.read]
  exact mul_pos L.Xf L.Ef
theorem Pg : 0 < L.P.eval L.g := by
  rw [g,L.read]
  exact mul_pos L.Xg L.Eg

theorem positive : 0 < L.F₁.eval L.g :=
  L.ok.third false true (L.πf.trans L.fg) (L.gw.trans L.wγ)

theorem less : L.E.eval L.f < L.F₁.eval L.f := by
  have h : 0 < L.F.eval L.f := L.ok.third false false
    (L.low.after false false 1 (by decide) (by decide)) (L.fB.trans L.Bk)
  change (L.F₁ - L.F).eval L.f < _
  rw [eval_sub]
  exact sub_lt_self _ h

theorem more : L.F₁.eval L.g < L.E.eval L.g := by
  have hi := L.iA.trans (L.Av.trans (L.vd.trans (L.df.trans L.fg)))
  have ha := (L.ok.upper false false (by decide : (0 : Fin 4) < 1)).trans hi
  have hn : L.F.eval L.g < 0 := by
    rw [F,L.ok.edge_eval]
    exact mul_neg_of_pos_of_neg (L.ok.top false false)
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hi))
        (sub_pos.mpr L.kg)) (sub_neg.mpr L.gn))
  change _ < (L.F₁ - L.F).eval L.g
  rw [eval_sub]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hn)

abbrev rate (x : ℝ) := step L.f L.g x
abbrev energy := growth L.f L.g L.E

theorem strictly :
    L.rate L.ρ + L.rate L.π + L.rate L.γ + L.rate L.δ < L.energy := by
  have hp := L.Ef.trans L.less
  have h : growth L.f L.g L.F₁ < L.energy :=
    change_lt hp L.positive L.Ef L.Eg (mul_lt_mul L.more L.less.le L.Ef L.Eg.le)
  rw [factor_growth (L.ok.z_order false true).injective (L.ok.edge false true)
    (L.ok.root false true) hp.ne' L.positive.ne',Fin.sum_univ_four] at h
  exact h

theorem nonneg : 0 ≤ L.energy :=
  change_nonneg L.Ef (L.ok.width_mono false L.fp L.fg.le)

theorem balance :
    L.rate L.r + L.rate L.s + L.rate L.h + L.rate L.l+
      (L.rate L.α + L.rate L.i + L.rate L.k + L.rate L.n) =
    L.rate 0 + (L.rate L.c + L.rate L.d + L.rate L.j + L.rate L.z)+
      (L.rate L.η + L.rate L.B + L.rate L.L₃ + L.rate L.o) := by
  have h := L.low.balance L.high L.ok false false (by decide) (by decide)
  rw [L.low.weak_growth L.high L.ok false,L.low.weak_growth L.high L.ok true,
    L.low.edge_growth L.high L.ok false false (by decide),
    L.low.edge_growth L.high L.ok true false (by decide)] at h
  exact h

theorem energy_eq :
    growth L.f L.g L.P =
      L.rate L.r + L.rate L.s + L.rate L.h + L.rate L.l + L.energy := by
  have h : growth L.f L.g L.P = growth L.f L.g L.X + L.energy := by
    change changeLog (L.P.eval L.low.t) (L.P.eval L.high.t) = _
    rw [L.read L.low,L.read L.high]
    exact change_mul L.Xf.ne' L.Xg.ne' L.Ef.ne' L.Eg.ne'
  rw [h]
  exact congrArg (· + L.energy) (L.low.weak_growth L.high L.ok false)

end Fan

end
end SPR.N9.Bend

