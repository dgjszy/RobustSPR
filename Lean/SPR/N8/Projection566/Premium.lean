import SPR.N8.Projection566.Thin
import SPR.N8.Corridor566.Upper

/-!
# Two payments from the same upper odd charge
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def fee := Scene.Valid.charge P.src
def vPrice := P.invf 1 P.V / P.fee

theorem fee_pos : 0 < P.fee :=
  mul_pos (mul_pos P.src.ip (P.src.xp.trans P.src.xB))
    (div_pos P.src.Gp (mul_pos (mul_pos P.src.gp P.src.kp) P.src.np))

theorem invp : 0 < P.invf 1 P.V := by
  rw [invf, one_mul]
  exact div_pos (mul_pos
    (sub_pos.mpr ((mul_lt_of_lt_one_right P.rp P.V1).trans (P.ra.trans P.a1)))
    (sub_pos.mpr P.gV)) (mul_pos
      (sub_pos.mpr ((mul_lt_of_lt_one_right P.cp P.V1).trans P.c1)) (sub_pos.mpr P.V1))

theorem vPrice_pos : 0 < P.vPrice := div_pos P.invp P.fee_pos

theorem linear_fee :
    P.invf 1 P.V * (1+P.I)/(1+P.e*(P.κ+P.N)) < P.vPrice := by
  have he := P.valid.linear_charge
  have h₁ := mul_pos P.ep (add_pos P.κp P.Np)
  have h₂ := P.src.ip
  have h₃ := P.fee_pos
  have h₄ := P.invp
  have hh : P.fee * (1+P.I) < (1+P.e*(P.κ+P.N)) := by
    change P.fee < P.src.i*(1+P.e*(P.κ+P.N))/(P.src.i+1) at he
    rw [I]
    field_simp at he ⊢
    linarith only [he]
  rw [vPrice, div_lt_div_iff₀ (add_pos zero_lt_one h₁) h₃, mul_assoc, mul_comm (1+P.I)]
  exact mul_lt_mul_of_pos_left hh h₄

theorem cubic_fee :
    P.invf 1 P.V * P.I * P.X / (P.κ * P.N) * (1-P.Z) < P.vPrice := by
  have h := P.valid.cubic_charge
  have ht := P.fee_pos
  have hf := P.invp
  have hi := P.src.ip
  have hk := P.src.kp
  have hn := P.src.np
  have hd := P.src.xp.trans P.src.xδ
  have hx := P.src.xp
  change P.fee < _ at h
  have hz : 1-P.Z = P.src.x/P.src.δ := by rw [Z, z]; field_simp; ring
  rw [vPrice, hz, I, κ, N, X]
  field_simp at h ⊢
  exact h

end Profile

end
end SPR.N8.Projection566
