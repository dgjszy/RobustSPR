import SPR.N9.Cross.Pair

/-!
# Anti-symmetry of the paired prices
-/

namespace SPR.N9.Cross

noncomputable section

namespace Half

variable {A B : Half}

theorem Reads.potential (h : Reads A B) (e : Reads B A) :
    6720 * (1 - A.q B) / (1 + A.q B) + 6720 * (1 - B.q A) / (1 + B.q A) = 0 := by
  have hy : A.q B * B.q A = 1 := by
    unfold q
    rw [h.eq,div_mul_div_comm,mul_comm (B.I - A.n),h.point,
      mul_comm (A.n + B.t),h.product,div_self]
    exact (mul_pos A.np (add_pos A.np one_pos)).ne'
  have := h.qp
  have := e.qp
  field_simp
  linarith only [hy]

/-- A pair of actual opposite charts cannot realize both chord bounds. -/
theorem impossible (h : Reads A B) (e : Reads B A) : False := by
  have a := h.positive e
  have b := e.positive h
  have am : A.m = f A.n B.b := e.mb.trans (by rw [h.eq])
  have bm : B.m = f B.n A.b := h.mb.trans (by rw [h.eq])
  unfold price at a b
  rw [← h.pa,← h.lo,← h.mb,← am] at a
  rw [← e.pa,← e.lo,← e.mb,← bm,h.eq] at b
  linarith only [a,b,A.cost,B.cost,h.potential e]

end Half
end
end SPR.N9.Cross

