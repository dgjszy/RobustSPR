import SPR.N9.Secant.Source
import SPR.N9.Descent.Physical

/-!
# The intercept bound uses the row that actually attains the maximum
-/

namespace SPR.N9.Secant

noncomputable section

open Pencil Split

variable (M : Face)

theorem reading (N : Node M) :
    (low M).full (pos M N) = Middle.quot M N * highPair M (pos M N) := by
  have h₂ := N.Bw 2 (by decide) (by decide)
  have h₄ := N.Bw 4 (by decide) (by decide)
  have h₅ := N.Bw 5 (by decide) (by decide)
  have hi := N.Bpos N.hi
  have ha := N.Bpos ((H M).ar.trans ((H M).rs.trans ((H M).si.trans N.hi)))
  rw [numerator,Middle.quot,den]
  field_simp

/-- The index belongs to the very same four rows used to compute the maximum. -/
structure Peak where
  j : Fin 10
  hj : 6 ≤ j
  hit : Middle.inverseMax M = Middle.quot M (row M j hj)

theorem exists_peak : Nonempty (Peak M) := by
  obtain ⟨j,hj,hit,-⟩ := Middle.attain M
  exact ⟨j,hj,hit⟩

abbrev y := pos M (Descent.fifthRow M)

namespace Peak

variable {M} (p : Peak M)

def x := pos M (row M p.j p.hj)

theorem xp : 0 < p.x := pp M _

theorem gap : p.x < y M := by
  apply div_lt_div_of_pos_left (ip M) (Descent.fifthRow M).tp
  exact M.strict (show 5 < p.j by have := p.hj; omega)

theorem cap : cut p.x (y M) (highPair M p.x) (highPair M (y M)) < 1 :=
  high p.xp p.gap (domain M _) (domain M _)
    (div_lt_div_of_pos_right (M.wm 4 5 (by decide) (by decide) (by decide)) (ip M))
    (div_lt_div_of_pos_right (hw M) (ip M))

theorem bound :
    cut p.x (y M) ((low M).full p.x) ((low M).full (y M)) < Middle.inverseMax M := by
  apply top p.xp p.gap (Middle.inv_pos M) _ _ p.cap
  · rw [x,reading,← p.hit]
  rw [y,reading]
  exact mul_lt_mul_of_pos_right (Descent.drop M) (high_pos M _)

end Peak
end
end SPR.N9.Secant

