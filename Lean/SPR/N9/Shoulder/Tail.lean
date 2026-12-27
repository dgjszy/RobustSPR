import SPR.N9.Shoulder.Signs

/-!
# All readings of a single translated source, including the selected terminal row
-/

namespace SPR.N9.Shoulder

noncomputable section


open Polynomial Origin Shift SPR.N8 SPR.N8.Stack

/-- Terminal growth with the actual translated constant. -/
def distance (A : Central.Layout) :=
  1 < (A.N - A.h) * slope (1 / (A.x - A.v)) (1 / (A.x - A.u))
    (1 / length (A.x - A.u) (A.x - A.v)) (A.h - A.x)

theorem witness (B : Block) (p : Pin B.D 7 true) :
    ∃ A : Central.Data, Nonempty (Tail A) ∧ distance A.toLayout := by
  have hn : B.N < p.t := p.after false false 3 (by decide) (by decide)
  have hg : B.k' < B.N' := B.valid.bands true true false true 2 3 (by decide)
  obtain ⟨A,hA,hS⟩ := B.actual
  refine ⟨A,?_,by rw [hA]; exact (source B).control⟩
  cases A with
  | mk L Q =>
    change L = B.shape at hA
    change Q = taylor B.ε B.S at hS
    subst L Q
    refine ⟨⟨p.t - B.ε,B.N' - B.ε,B.k' - B.ε,
      sub_lt_sub_right B.hN' _,sub_lt_sub_right B.N'N _,sub_lt_sub_right hg _,
      sub_lt_sub_right (B.raw.xk.trans B.kk') _,sub_lt_sub_right hn _,
      sub_lt_sub_right (p.left 7 (by decide) (by decide)) _,
      sub_lt_sub_right (p.right 8 (by decide) (by decide)) _,sub_lt_sub_right (jn B) _,
      main B,sharp B,(peaks B).crest_bound,(peaks B).peak_bound,taylor B.ε B.W,taylor B.ε B.E,
      translated B,B.good,(B.D.P false).coeff 3,B.P.coeff 4,lo_pos B,B.valid.lead,mark B p,?_,
      hit B B.late,hit B B.last,?_,sj B,tilt B⟩⟩
    · intro t ht
      exact (above B t).trans_ge ((B.valid.sheet false true).nonneg _ (add_pos ht B.ep).le)
    intro t ht
    rw [below]
    exact le_add_of_nonneg_left ((B.valid.sheet true false).nonneg _ (add_pos ht B.ep).le)
end
end SPR.N9.Shoulder

