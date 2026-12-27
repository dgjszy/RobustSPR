import SPR.N9.RightEven.Frame

/-!
# Zero constant controls the price of the low mark
-/
namespace SPR.N9.RightEven
noncomputable section

open Polynomial SecPair PairJet

open PairWidth
namespace Frame
variable (P : Frame)

def expand (L : Rates) : ℝ[X] :=
  C L.c + (C L.b + (C L.a + (C L.f*X+C L.e)*(X-C P.Y))*(X-C P.i))*(X-C P.α)

theorem expansion {E : ℝ[X]} (he : PositiveCoeffs E) (hd : E.natDegree ≤ 4)
    (hc : E.eval 0 = 0) : ∃ L, E = P.expand L ∧ L.c ≤ P.α * L.b := by
  have hp := P.low.le
  have hi := hp.trans P.αi.le
  have hy := hi.trans P.iY.le
  obtain ⟨U,hu,h₁,d₁⟩ := he.split hp
  obtain ⟨V,hv,h₂,d₂⟩ := h₁.split hi
  obtain ⟨T,ht,h₃,d₃⟩ := h₂.split hy
  have hn := d₃ 1 (d₂ 2 (d₁ 3 hd))
  refine ⟨⟨V.eval P.Y,U.eval P.i,E.eval P.α,T.coeff 0,T.coeff 1,
    h₂.eval hy,h₁.eval hi,he.eval hp,h₃ 0,h₃ 1⟩,?_,?_⟩
  · exact hu.trans (by
    conv_lhs =>
      rhs; lhs
      rw [hv]
      rhs; lhs
      rw [ht]
      rhs; lhs
      rw [eq_X_add_C_of_natDegree_le_one hn]
    rfl)
  have heq := congrArg (fun D : ℝ[X] => D.eval 0) hu
  simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X,hc] at heq
  have h₀ := congrArg (fun D : ℝ[X] => D.eval 0) hv
  simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at h₀
  have hm : U.eval 0 ≤ U.eval P.i := by
    linarith only [h₀,mul_nonneg hi (h₂.eval (le_refl 0))]
  dsimp only
  linarith only [heq,mul_le_mul_of_nonneg_left hm hp]

theorem eval_expand (L : Rates) (t : ℝ) : (expand P L).eval t =
    L.c + (L.b + (L.a + (L.f*t+L.e)*(t-P.Y))*(t-P.i))*(t-P.α) := by
  simp [expand]

theorem jet_expand (L : Rates) : jet P.toSpan (expand P L) =
    const L.c + (const L.b + (const L.a + (const L.f*P.X+const L.e)*P.shift P.Y)*
      P.shift P.i)*P.shift P.α := by
  simp [expand,Span.shift]

end Frame

end
end SPR.N9.RightEven
