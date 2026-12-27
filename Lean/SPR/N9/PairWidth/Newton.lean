import SPR.N9.PairWidth.Taylor

/-!
# Three positive Newton coefficients and a nonnegative line
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

variable (P : Stage)

def expand (L : Rates) : ℝ[X] :=
  C L.c + (C L.b + (C L.a + (C L.f*X+C L.e)*(X-C P.Y))*(X-C P.i))*(X-C P.α)

theorem expansion {E : ℝ[X]} (he : PositiveCoeffs E) (hd : E.natDegree ≤ 4)
    (hp : 0 ≤ P.α) : ∃ L, E = expand P L := by
  have hi := hp.trans P.αi.le
  have hy := hi.trans P.iY.le
  obtain ⟨U,hu,h₁,d₁⟩ := he.split hp
  obtain ⟨V,hv,h₂,d₂⟩ := h₁.split hi
  obtain ⟨T,ht,h₃,d₃⟩ := h₂.split hy
  have hn := d₃ 1 (d₂ 2 (d₁ 3 hd))
  refine ⟨⟨V.eval P.Y,U.eval P.i,E.eval P.α,T.coeff 0,T.coeff 1,
    h₂.eval hy,h₁.eval hi,he.eval hp,h₃ 0,h₃ 1⟩,?_⟩
  exact hu.trans (by
    conv_lhs =>
      rhs; lhs
      rw [hv]
      rhs; lhs
      rw [ht]
      rhs; lhs
      rw [eq_X_add_C_of_natDegree_le_one hn]
    rfl)

theorem eval_expand (L : Rates) (t : ℝ) : (expand P L).eval t =
    L.c + (L.b + (L.a + (L.f*t+L.e)*(t-P.Y))*(t-P.i))*(t-P.α) := by
  simp [expand]

theorem jet_expand (L : Rates) : jet P.toSpan (expand P L) =
    const L.c + (const L.b + (const L.a + (const L.f*P.X+const L.e)*P.shift P.Y)*
      P.shift P.i)*P.shift P.α := by
  simp [expand,Span.shift]

end
end SPR.N9.PairWidth
