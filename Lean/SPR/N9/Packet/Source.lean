import SPR.N9.Packet.Cost
import SPR.N8.Twin.Exclusion

/-!
# Six physical contacts give the two-width inequalities
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio SPR.N8

noncomputable section

variable (L : Layout 3)


abbrev M := L.D.Q false true

theorem gap (t : ℝ) :
    L.M.eval t + L.X₀.eval t * L.E.eval t = L.Q.eval t := by
  simp only [M,Q,E,X₀,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
  ring

theorem M_positive : 0 < L.M.eval 0 := by
  simp only [M,Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
  exact mul_pos L.valid.start (L.valid.initial false false)

/-- No spectrum or width in this datum is replaced by an outer rectangle. -/
theorem source : ∃ P : Twin.Data L.Q L.M, P.toLayout = L.shape := by
  obtain ⟨I,hI⟩ := L.initial
  have hm := L.valid.sheet false true
  refine ⟨⟨I,L.E,L.W,L.X₀.coeff 4,L.f,-((L.D.P true).coeff 3),L.valid.lead,L.fp,L.led,
    hm.degree,⟨L.M_positive,hm.nonneg⟩,?_,?_,?_,?_,?_,
    fun t ht => (L.valid.sheet true true).nonneg t ht.le,?_,?_,?_,?_,?_,?_,?_⟩,hI⟩
  · intro t
    rw [hI,← L.even_eval,L.gap]
  · rw [hI]
    exact L.late.zero false true (by decide) (by decide)
  · rw [hI]
    exact L.last.zero false true (by decide) (by decide)
  · rw [hI]
    exact L.m₁.zero true true (by decide) (by decide)
  · rw [hI]
    exact L.m₂.zero true true (by decide) (by decide)
  · rw [hI]
    exact L.buy
  · exact ⟨(natDegree_sub_le _ _).trans (max_le (L.valid.edge false true)
        (L.valid.edge false false)),L.valid.widths false,L.valid.pos false⟩
  · exact ⟨L.W_degree,L.valid.widths true,L.valid.pos true⟩
  · rw [hI]
    change L.Q.eval L.c = _ * Twin.even L.shape L.c * Twin.upper L.shape L.c
    rw [L.cross true L.cc,L.even_eval,L.price_at,L.led]
    ring
  · rw [hI]
    change L.Q.eval L.b = L.b * _ * L.W.eval L.b
    rw [L.at_one L.high,L.odd_eval]
    rfl
  · intro t ht
    rw [hI,← L.odd_eval]
    have hh : 0 ≤ L.R.eval t := (L.valid.sheet true false).nonneg t ht.le
    rw [← L.R_eq,eval_sub,eval_mul,eval_mul,eval_X] at hh
    exact hh
  · rw [hI]
    exact L.odd_three

theorem no_seven {up : Bool} (z : Pin L.D 7 up) : False := by
  obtain ⟨P,hP⟩ := L.source
  obtain ⟨N⟩ := Twin.from_seven P (t := z.t)
    (by rw [hP]; exact z.left 7 (by decide) (by decide))
    (z.zero false true (by decide) (by decide))
  exact N.conflict

end
end SPR.N9.Short.Layout

