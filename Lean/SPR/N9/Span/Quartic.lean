import SPR.N9.Span.Layout
import SPR.N9.Ratio.Residual

/-!
# The upper quartic after dividing at the two actual contacts
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

abbrev R := L.D.Q true true
abbrev X₀ := L.D.P true
def A := L.X₀.coeff 4 * L.F.coeff 4

theorem A_pos : 0 < L.A := mul_pos L.valid.lead (L.valid.top _ _)

theorem two_pos {up : Bool} (p : Pin L.D 2 up) : 0 < L.Q.eval p.t := by
  have he := p.zero true true (by decide) (by decide)
  have hv : L.Q.eval p.t = -((L.D.P false).eval p.t * L.W.eval p.t) := by
    simp only [Q,W,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at he ⊢
    linarith only [he]
  rw [hv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (p.sign false) (L.valid.pos false _ p.pos))

open SPR.General.RadiusBound

/-- Dividing the spectrum at the middle pair. -/
structure Residual (p : ℝ[X]) : Prop where
  sheet : Sheet p 4
  factor : L.Q = ((X - C L.u) * (X - C L.v)) ^ 2 * p

theorem extract : ∃ p, L.Residual p := by
  have hm : StrictMono ![L.u,L.v] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact L.uv
  have hp (i : Fin 2) : 0 < ![L.u,L.v] i := L.m₁.pos.trans_le (hm.monotone (Fin.zero_le i))
  have hz (i : Fin 2) : L.Q.eval (![L.u,L.v] i) = 0 := by
    fin_cases i
    · exact L.m₁.zero false true (by decide) (by decide)
    exact L.m₂.zero false true (by decide) (by decide)
  obtain ⟨p,he,hp⟩ := Sheet.divide (m := 4) (L.valid.sheet false true) hm.injective hp hz
  exact ⟨p,hp,by simpa only [nodeProduct,Fin.prod_univ_two] using! he⟩

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem top : p.coeff 4 = (L.D.P true).coeff 4 * L.F.coeff 4 := by
  let r := ((X - C L.u)*(X - C L.v))^2
  have hm : r.Monic := ((monic_X_sub_C L.u).mul (monic_X_sub_C L.v)).pow _
  have hd : r.natDegree = 4 := by
    rw [show r = _ from rfl,natDegree_pow,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have he := hm.coeff_natDegree
  rw [hd] at he
  have hc := L.valid.lead_eq false true
  change L.Q.coeff 8 = _ at hc
  rw [h.factor,show 8 = 4+4 from rfl,coeff_mul_add_eq_of_natDegree_le hd.le h.sheet.degree,
    he,one_mul] at hc
  exact hc

theorem top_pos : 0 < p.coeff 4 :=
  h.top.symm ▸ mul_pos L.valid.lead (L.valid.top true true)

theorem pos {z : ℝ} (hp : 0 < L.Q.eval z) : 0 < p.eval z := by
  rw [h.factor,eval_mul,eval_pow] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end Residual

end
end SPR.N9.Span.Layout

