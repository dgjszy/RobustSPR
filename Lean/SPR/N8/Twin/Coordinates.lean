import SPR.N8.Twin.Budget

/-!
# Dimensionless distances and the improved width bound
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Budget

variable (B : Budget)

def X := Real.sqrt ((B.U+B.T)*(B.K+B.T))/(B.K+B.T)
def scale := (B.K+B.T)/(B.A+B.T)
def raw := (B.U/B.T)*(B.V/(B.K+B.T))/(1+B.U/(B.K+B.T))

theorem xp : 0 < B.X := div_pos (Real.sqrt_pos.mpr (mul_pos B.ip B.dp)) B.dp

theorem sq : B.X ^ 2 = (B.U + B.T) / (B.K + B.T) := by
  rw [X,div_pow,Real.sq_sqrt (mul_pos B.ip B.dp).le]
  have := B.dp
  field_simp

theorem sp : 0 < B.scale := div_pos B.dp B.fp

theorem height_eq : B.scale * (1 + B.U / (B.K + B.T)) = (B.U + B.K + B.T) / (B.A + B.T) := by
  have := B.dp
  have := B.fp
  unfold scale
  field_simp
  ring

theorem room' :
    B.scale * (1 + B.U / (B.K + B.T) + 2 * B.X) < B.W / (B.A + B.T) := by
  rw [mul_add,B.height_eq]
  have hd := B.dp
  have hf := B.fp
  unfold scale X
  field_simp
  rw [mul_comm (B.K+B.T) (B.U+B.T)]
  exact B.room

theorem raw_eq : B.raw = B.U * B.V / (B.T * (B.U + B.K + B.T)) := by
  have ht := B.tp
  have hd := B.dp
  have hh := B.hp
  have hj := add_pos one_pos (div_pos B.up hd)
  unfold raw
  rw [show 1+B.U/(B.K+B.T) = (B.U+B.K+B.T)/(B.K+B.T) by field_simp; ring]
  field_simp

theorem bound : B.W / (B.A + B.T) ≤ B.raw := by
  rw [B.raw_eq,div_le_div_iff₀ B.fp (mul_pos B.tp B.hp)]
  linarith only [B.mass,mul_lt_mul_of_pos_left B.height (mul_pos B.wp B.tp)]

theorem raw_gap : B.scale * (1 + B.U / (B.K + B.T)) < B.W / (B.A + B.T) := by
  rw [B.height_eq]
  exact div_lt_div_of_pos_right B.base B.fp

/-- The third odd root leaves room beyond the lower odd endpoint. -/
theorem refined :
    B.W / (B.A + B.T) ≤ B.raw / (1 + B.scale * B.X ^ 2/
      ((1 + B.U / (B.K + B.T)) * (B.raw - B.scale * (1 + B.U / (B.K + B.T))))) := by
  let H := B.U+B.K+B.T
  let D := B.K+B.T
  let Z := B.W/(B.A+B.T)
  have hf := B.fp
  have hd : 0 < D := B.dp
  have hh : 0 < H := B.hp
  have hz : 0 < Z := div_pos B.wp hf
  have hp := add_pos one_pos (div_pos B.up hd)
  have hg := sub_pos.mpr (B.raw_gap.trans_le B.bound)
  have hb : (B.U+B.T)*D ≤ (B.h-H)*((B.A+B.T)*(B.raw-B.scale*(1+B.U/D))) := by
    refine B.boost.le.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr B.height.le))
    unfold D
    rw [B.height_eq,mul_sub,mul_div_cancel₀ _ hf.ne']
    linarith only [(div_le_iff₀ hf).mp B.bound]
  have hc : Z*B.h = B.raw*H := by
    rw [B.raw_eq]
    have ht := B.tp
    change _ = B.U*B.V/(B.T*H)*H
    unfold Z
    field_simp
    linarith only [B.mass]
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg B.sp.le (sq_nonneg _)) (mul_pos hp hg).le)),mul_add,mul_one,
    ← le_sub_iff_add_le',← mul_div_assoc,div_le_iff₀ (mul_pos hp hg)]
  rw [B.sq]
  apply le_of_mul_le_mul_left _ (mul_pos hd hf)
  change D*(B.A+B.T)*(Z*(D/(B.A+B.T)*((B.U+B.T)/D))) ≤
    D*(B.A+B.T)*((B.raw-Z)*((1+B.U/D)*(B.raw-B.scale*(1+B.U/D))))
  generalize he : B.raw-B.scale*(1+B.U/D) = g at hb ⊢
  have hh' : D+B.U = H := by unfold D H; ring
  have hk : (B.raw-Z)*(D+B.U) = Z*(B.h-H) := by rw [hh']; linarith only [hc]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb hz.le,
    congrArg (fun t => t*((B.A+B.T)*g)) hk]

end Budget

end
end SPR.N8.Twin
