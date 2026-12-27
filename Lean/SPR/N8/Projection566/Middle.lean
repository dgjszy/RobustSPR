import SPR.N8.Projection566.Initial
import SPR.N8.Corridor566.Joint
import SPR.N8.Corridor566.Window

/-!
# Two strict inequalities at the same physical fourth-cell contact
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem test {t : ℝ} (ht : P.g < t) :
    (1-P.μ*((t-P.c)*(t-1))/((t-P.r)*(t-P.g)))/t < P.I := by
  have hp := P.gp.trans ht
  have hr := sub_pos.mpr ((P.ra.trans (P.a1.trans P.g1)).trans ht)
  have hg := sub_pos.mpr ht
  have hi := P.src.ip
  have hh : (t-P.r)*(t-P.g)*((P.src.i-t)/P.src.i) < P.μ*((t-P.c)*(t-1)) :=
    P.valid.window ht
  rw [I, div_lt_div_iff₀ hp hi, sub_mul, div_mul_eq_mul_div, one_mul, one_mul,
    sub_lt_comm, lt_div_iff₀ (mul_pos hr hg)]
  rw [← mul_div_assoc, div_lt_iff₀ hi] at hh
  linarith only [hh]

theorem boost :
    P.M^2/P.c*((1-P.a*P.X)/(1-P.e*P.X))*((1-P.c*P.X)/(1-P.X))*
      ((P.I-P.X)/(P.D-P.X)) < P.p := by
  refine lt_of_eq_of_lt ?_ P.valid.price_b
  have hx := P.src.xp
  have hi := P.src.ip
  have hd := P.src.dp
  have hh (a : ℝ) : 1-a*P.X = (P.src.x-a)/P.src.x := by rw [X]; field_simp
  rw [hh, hh, hh, show 1-P.X = (P.src.x-1)/P.src.x by rw [X]; field_simp,
    div_div_div_cancel_right₀ hx.ne', div_div_div_cancel_right₀ hx.ne']
  have hc {t : ℝ} (ht : 0 < t) : 1/t-1/P.src.x = (P.src.x-t)/t/P.src.x := by field_simp
  rw [I, D, X, hc hi, hc hd, div_div_div_cancel_right₀ hx.ne']
  rfl

/-- Inverse gain at x. The last leg is the actual d, not an upper estimate. -/
theorem last_charge :
    P.H/P.M * P.Z * P.invf P.e P.X * ((P.I-P.X)/(P.D-P.X)) < P.μ := by
  have hx := P.src.xp
  have hi := P.src.ip
  have hd := P.src.dp
  have hc {t : ℝ} (ht : 0 < t) : 1/t-1/P.src.x = (P.src.x-t)/t/P.src.x := by field_simp
  have hh (a : ℝ) : 1-a*P.X = (P.src.x-a)/P.src.x := by rw [X]; field_simp
  rw [invf, hh, hh, hh, hh, I, D, X, hc hi, hc hd, div_div_div_cancel_right₀ hx.ne']
  have h₁ := P.Mp
  have h₂ := sub_pos.mpr (show P.c < P.src.x from P.c1.trans P.src.wx)
  have h₃ := sub_pos.mpr (show P.e < P.src.x from P.e1.trans P.src.wx)
  have h₄ := sub_pos.mpr P.src.dx
  have h : (P.src.x-P.r)*(P.src.x-P.g)*(P.H*P.Z)*((P.src.x-P.src.i)/P.src.i) <
      P.μ*((P.src.x-P.c)*(P.src.x-P.e)*((P.src.x-P.src.d)/P.src.d)*P.M) := P.valid.price_x
  field_simp at h ⊢
  exact h

end Profile

end
end SPR.N8.Projection566
