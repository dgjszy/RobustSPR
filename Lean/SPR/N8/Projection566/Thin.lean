import SPR.N8.Projection566.Limit

/-!
# Control through the upper odd amplitude even when the switch is close
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def loss := P.σ*(1+P.u)*(1-P.a)*(1+P.e*(P.κ+P.N))*(1-P.Λ) /
  (2*P.G*(1-P.κ)*(1-P.N))

theorem loss_eq : P.loss = P.o*(1-P.Λ)/(2*P.Λ) := by
  have hu := P.up
  have hg := P.Gp
  have hn := sub_pos.mpr P.N1
  have hk := sub_pos.mpr P.κ1
  have hs := P.σp
  have hp := P.εp
  have he := P.ep
  have hc := P.κp
  have hv := P.Np
  have ho : P.o = P.u*(1-P.a) := (div_mul_cancel₀ _ (sub_pos.mpr P.a1).ne').symm
  rw [loss, ho]
  conv_rhs => rhs; rw [P.Λ_eq]
  field_simp

theorem reserve : P.o*P.V/(1-P.V) < P.loss := by
  have h := P.T0
  have hp := P.Λp
  rw [lt_div_iff₀ (by positivity)] at h
  rw [P.loss_eq, div_lt_div_iff₀ (sub_pos.mpr P.V1) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h P.op]

theorem thin :
    (1-P.r*P.X)/(1-P.c*P.X)*(1-P.loss) < P.invf 1 P.V := by
  have hrc := P.ra.trans (P.ae.trans (P.eb.trans P.bc))
  have hxc := sub_pos.mpr ((mul_lt_of_lt_one_right P.cp P.X1).trans P.c1)
  have hvc := sub_pos.mpr ((mul_lt_of_lt_one_right P.cp P.V1).trans P.c1)
  have hxr := sub_pos.mpr ((mul_lt_of_lt_one_right P.rp P.X1).trans (P.ra.trans P.a1))
  have h₁ : (1-P.r*P.X)/(1-P.c*P.X) < (1-P.r*P.V)/(1-P.c*P.V) := by
    rw [div_lt_div_iff₀ hxc hvc]
    linarith only [mul_pos (sub_pos.mpr hrc) (sub_pos.mpr (P.XD.trans P.DV))]
  have h₂ : 1-P.loss < (1-P.g*P.V)/(1-P.V) := by
    have hv := sub_pos.mpr P.V1
    have hh := P.reserve
    rw [div_lt_iff₀ hv, o] at hh
    rw [lt_div_iff₀ hv]
    linarith only [hh]
  rw [invf, one_mul, ← div_mul_div_comm]
  exact (mul_lt_mul_of_pos_left h₂ (div_pos hxr hxc)).trans
    (mul_lt_mul_of_pos_right h₁ (div_pos (sub_pos.mpr P.gV) (sub_pos.mpr P.V1)))

end Profile

end
end SPR.N8.Projection566
