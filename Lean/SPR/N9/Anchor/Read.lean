import SPR.N9.Anchor.Frame

/-!
# The selected and opposite values at all three early pins
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

theorem Pτ : 0 < L.P.eval L.τ := L.first.sign false
theorem Pa : L.P.eval L.a < 0 := L.low.sign false
theorem Pb : L.P.eval L.b < 0 := L.mid.sign false
theorem Cτ : 0 < L.C₀.eval L.τ := L.first.sign true
theorem Ca : 0 < L.C₀.eval L.a := L.low.sign true
theorem Cb : L.C₀.eval L.b < 0 := L.mid.sign true
theorem Fτ : 0 < L.F.eval L.τ := L.valid.first _ _ (L.τa.trans L.aρ)
theorem F₀τ : L.F₀.eval L.τ < 0 :=
  L.valid.second false false (L.first.after _ _ _ (by decide) (by decide))
    (L.first.before _ _ _ (by decide) (by decide))
theorem Fa : 0 < L.F.eval L.a := L.valid.first _ _ L.aρ
theorem Fb : 0 < L.F.eval L.b := L.valid.third _ _ L.πb L.bγ
theorem Hτ : 0 < L.H.eval L.τ := L.valid.first _ _ L.τξ
theorem H₀τ : 0 < L.H₀.eval L.τ := L.valid.first _ _ (L.τa.trans (L.aρ.trans L.ρη))
theorem H₀a : 0 < L.H₀.eval L.a := L.valid.first _ _ (L.aρ.trans L.ρη)
theorem Hb : L.H.eval L.b < 0 :=
  L.valid.second _ _ (L.ξπ.trans L.πb) (L.bu.trans L.uA)
theorem Gτ : 0 < L.G.eval L.τ := L.valid.pos _ _ L.τp
theorem Eτ : 0 < L.E.eval L.τ := L.valid.pos _ _ L.τp
theorem Eb : 0 < L.E.eval L.b := L.valid.pos _ _ L.mid.pos
theorem odds_pos : 0 < L.odds := div_pos L.H₀τ L.Gτ
theorem gain_pos : 0 < L.gain := div_pos L.Fτ (neg_pos.mpr L.F₀τ)
theorem α_pos : 0 < L.α := div_pos (mul_pos L.mid.pos L.Eτ) (mul_pos L.τp L.Eb)

theorem Qτ : L.Q.eval L.τ = L.τ * L.C₀.eval L.τ * L.G.eval L.τ := by
  have he := L.first.zero false false (by decide) (by decide)
  simp only [Q,G,C₀,τ,Data.Q,Data.W,eval_add,eval_mul,eval_X,eval_sub] at he ⊢
  linear_combination he

theorem Qb : L.Q.eval L.b = -L.P.eval L.b * L.E.eval L.b := by
  have he := L.mid.zero true true (by decide) (by decide)
  simp only [Q,P,E,b,Data.Q,Data.W,eval_add,eval_mul,eval_X,eval_sub] at he ⊢
  linear_combination he

theorem Qτp : 0 < L.Q.eval L.τ := L.Qτ.symm ▸ mul_pos (mul_pos L.τp L.Cτ) L.Gτ
theorem Qbp : 0 < L.Q.eval L.b := L.Qb.symm ▸ mul_pos (neg_pos.mpr L.Pb) L.Eb

theorem κ_pos : 0 < L.κ :=
  div_pos (mul_pos L.τp L.Qbp) (mul_pos L.mid.pos L.Qτp)

theorem τ_row : L.P.eval L.τ * (-L.F₀.eval L.τ) = L.τ * L.C₀.eval L.τ * L.H₀.eval L.τ := by
  have he := L.first.balance_row false false (by decide) (by decide)
  rw [eval_mul,eval_mul,eval_mul,eval_X] at he
  rw [mul_neg,show L.P.eval L.τ * L.F₀.eval L.τ = _ from he,neg_neg]

theorem a_row : -L.P.eval L.a * L.F.eval L.a = L.a * L.C₀.eval L.a * L.H₀.eval L.a := by
  have he := L.low.balance_row true false (by decide) (by decide)
  rw [eval_mul,eval_mul,eval_mul,eval_X] at he
  rw [neg_mul,show L.P.eval L.a * L.F.eval L.a = _ from he,neg_neg]

theorem b_row : -L.P.eval L.b * L.F.eval L.b = L.b * L.C₀.eval L.b * L.H.eval L.b := by
  have he := L.mid.balance_row true true (by decide) (by decide)
  rw [eval_mul,eval_mul,eval_mul,eval_X] at he
  rw [neg_mul,show L.P.eval L.b * L.F.eval L.b = _ from he,neg_neg]

end Frame

end
end SPR.N9.Anchor

