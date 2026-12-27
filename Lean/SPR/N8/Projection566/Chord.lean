import SPR.N8.Projection566.Initial

/-!
# Normalized chord and reciprocal-root prices
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem chord :
    P.σ*P.ε*(1-P.q)*P.b < (1-P.b)*(P.b-P.g*P.q) := by
  have h := P.head.chord
  change (P.g-P.b)/(P.g-P.a)*((P.b-P.r)/(P.a-P.r)*(P.a/P.b)) *
    ((1-P.b)/(1-P.a)) < (P.c-P.b)/(P.c-P.a) at h
  have ha := P.ap
  have hb := P.bp
  have he := P.εp
  have h₁ := sub_pos.mpr P.ra
  have h₂ := sub_pos.mpr P.a1
  have h₃ := sub_pos.mpr (P.a1.trans P.g1)
  have h₄ := sub_pos.mpr (P.ae.trans (P.eb.trans P.bc))
  have h₅ := sub_pos.mpr (P.ae.trans P.eb)
  unfold σ
  field_simp at h ⊢
  rw [P.r_eq] at h
  apply lt_of_mul_lt_mul_left _ (mul_pos ha h₅).le
  linarith only [h]

theorem σ1 : P.σ < 1 := by
  have hq := sub_pos.mpr P.q1
  have hc := P.chord
  have hb := sub_pos.mpr (P.bc.trans P.c1)
  have hh : P.b-P.g*P.q < (1-P.q)*P.b := by
    linarith only [mul_pos (sub_pos.mpr ((P.bc.trans P.c1).trans P.g1)) P.qp]
  have hl := hc.trans (mul_lt_mul_of_pos_left hh hb)
  apply lt_of_mul_lt_mul_right _ (mul_pos P.εp (mul_pos hq P.bp)).le
  have he : 1-P.b < P.ε := sub_lt_sub_left P.eb _
  linarith only [hl, mul_lt_mul_of_pos_right he (mul_pos hq P.bp)]

theorem toll_eq : P.L = P.src.toll := by
  have ha := P.ap
  have hr := sub_pos.mpr P.ra
  change _ = P.ε*(P.c-P.a)*
    ((P.g-1)/(P.g-P.a)*((1-P.r)/(P.a-P.r)*(P.a/1)))/((1-P.c)*(1-P.a))
  rw [L, u, G, σ, o, q, show 1-P.r/P.a = (P.a-P.r)/P.a by field_simp]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_one]
  ring

theorem slope :
    P.L + P.ε*(P.κ/(1-P.κ)+P.N/(1-P.N)) < 1 := by
  have h := P.head.cost.trans P.head.slope
  rw [← P.toll_eq] at h
  have he (t : ℝ) (ht : 1 < t) : 1/t/(1-1/t) = 1/(t-1) := by
    have hp := zero_lt_one.trans ht
    rw [show 1-1/t = (t-1)/t by field_simp, div_div_div_cancel_right₀ hp.ne']
  rw [κ, N, he _ P.src.wk, he _ P.src.wn, ← lt_sub_iff_add_lt]
  exact h

theorem uσ : P.u*P.G < P.σ := by
  have he := div_pos P.κp (sub_pos.mpr P.κ1)
  have hh := div_pos P.Np (sub_pos.mpr P.N1)
  exact (div_lt_one P.σp).mp
    ((lt_add_of_pos_right _ (mul_pos P.εp (add_pos he hh))).trans P.slope)

theorem u1 : P.u < 1 :=
  (lt_mul_of_one_lt_right P.up P.G1).trans (P.uσ.trans P.σ1)

end Profile

end
end SPR.N8.Projection566
