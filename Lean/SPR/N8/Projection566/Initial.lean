import SPR.N8.Projection566.Positions

/-!
# First-root inequalities without a second derivative estimate
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem a_eq : P.a = P.p*P.e := (div_mul_cancel₀ _ P.ep.ne').symm
theorem r_eq : P.r = P.a*P.q := (mul_div_cancel₀ _ P.ap.ne').symm
theorem g_eq : P.g = 1+P.u*(1-P.a) := by
  rw [u, div_mul_cancel₀ _ (sub_pos.mpr P.a1).ne', o]
  ring

theorem c_eq :
    1-P.c = (1-P.a)*P.σ*P.ε/((1-P.a)*(1+P.u)+P.σ*P.ε) := by
  have ha := sub_pos.mpr P.a1
  have hc := sub_pos.mpr (P.ae.trans (P.eb.trans P.bc))
  have he := P.εp
  have hu := P.up
  have hs := P.σp
  rw [eq_div_iff (by positivity)]
  unfold σ u o
  field_simp
  ring

theorem μ_eq : P.μ = P.q*P.p*P.g/P.c := by
  have ha := P.ap
  change P.r*P.g/(P.c*P.e) = _
  unfold q p
  field_simp

theorem half : 2*P.q < 1 := by
  rw [q, ← mul_div_assoc, div_lt_one P.ap]
  exact P.head.half

theorem qcap : P.q < 1/(2+P.a/P.c) := by
  have h := P.head.ab
  change P.a*P.b < 2*((P.a-P.r)*(P.b-P.r)) at h
  have h₁ := P.ap
  have h₂ := P.bp
  have h₃ := P.cp
  have he : 2*P.q*P.b + 2*P.a*P.q*(1-P.q) < P.b := by
    rw [P.r_eq] at h
    apply lt_of_mul_lt_mul_left _ h₁.le
    linarith only [h]
  have ht := mul_pos (mul_pos P.ap P.qp) (sub_pos.mpr P.half)
  have hb : P.a*P.q < P.b*(1-2*P.q) := by linarith only [ht, he]
  have hc := hb.trans (mul_lt_mul_of_pos_right P.bc (sub_pos.mpr P.half))
  field_simp
  linarith only [hc]

theorem G_eq : P.G = 1+(1-P.a)*P.q/(1-P.q) := by
  have he := sub_pos.mpr P.q1
  rw [G, P.r_eq]
  field_simp
  ring

theorem G1 : 1 < P.G := by
  rw [G_eq]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr P.a1) P.qp) (sub_pos.mpr P.q1))

end Profile

end
end SPR.N8.Projection566
