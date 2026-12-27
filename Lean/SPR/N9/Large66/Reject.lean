import SPR.N9.Large66.Large

/-!
# Exclusion of the full large-v strip
-/
namespace SPR.N9.Large66
noncomputable section

open Twin66 Twin66.Gaps Short66
variable {G : Gaps} (S : Source G)

include S

theorem ceiling (ht : 5 ≤ 7*G.H) (hv : 9 ≤ G.V*8) :
    G.cost < (1-G.σ)*(k G)^2/4 + G.σ*(f G)^2 + (1+G.V)*G.B := by
  have hk := pow_le_pow_left₀ (by linarith only [G.wp] : 0 ≤ 2*G.w) (wk S).le 2
  linarith only [S.short ht,cut_top G,low_f S,mul_le_mul_of_nonneg_left
    hk (sub_nonneg.mpr G.s1.le),mul_le_mul_of_nonneg_left (unit S hv) G.Bp]

theorem cost_of_price :
    price (z G) G.ℓ G.Y ≤ targetY G*(targetY G-debit G) := by
  have hn := (G.yp.trans_le (Short66.initial (G := G))).le
  unfold price
  apply mul_le_mul_of_nonneg_left _ hn
  rw [show z G*G.Y^2 = G.X*G.Y by rw [sq,← mul_assoc,zY]]
  apply sub_le_sub_left
  unfold debit
  apply mul_le_mul_of_nonneg_left _ (mul_pos (mul_pos G.xp G.yp) G.lp).le
  have hh : G.e*G.ℓ/2 ≤ z G*G.Y*G.ℓ/(2*(1+z G)) := by
    have hz := Short66.zp (G := G)
    have hl := G.lp
    have he := early_bound S.toCoeffs
    field_simp at he ⊢
    exact he.le
  linarith only [hh]

theorem reject (ht : 5 ≤ 7*G.H) (hv : 9 ≤ G.V*8) : False := by
  have hb := (tested_price S ht hv).trans (cost_of_price S)
  have hh : G.cost = G.R*(G.R-debit G) := rfl
  linarith only [ceiling S ht hv,hb,hh,absorb S ht hv]

theorem short (he : earlyReading G) (ht : 5 ≤ 7*G.H) :
    G.V*8 < 9 ∧ 8 < 9*G.ℓ ∧ 6*G.H < 5 := by
  have hv := lt_of_not_ge (reject S ht)
  exact ⟨hv,regions S he hv.le ht⟩

end
end SPR.N9.Large66
