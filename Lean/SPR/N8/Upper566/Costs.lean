import SPR.N8.Upper566.Chord

/-!
# Comparing the upper odd cost before and after normalization
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

theorem upperPrice :
    V.data.U = R.unit * (V.scene.H 1 / (V.scene.g*(V.scene.k-1)*(V.scene.n-1))) := by
  have he : V.data.H V.data.w + V.data.D V.data.w = R.G * R.upperOdd R.w := by
    have hh := V.odd R.w
    rw [show V.data.D V.data.w = R.gap R.w from rfl, ← hh]
    simp only [Bridge112.Positions.H, Bridge112.Positions.M, data, positions,
      Frame.lowerOdd, Lower44.cubic]
    ring
  have hh := V.high_odd 1
  rw [R.back_one] at hh
  rw [Bridge112.Data.U, he, hh]
  change _ / (R.g*(R.β-R.w)*(R.N-R.w)) = R.unit *
    (V.scene.H 1 / (R.g/R.unit*(R.at' R.β-1)*(R.at' R.N-1)))
  rw [R.sub_eq R.β, R.sub_eq R.N, R.w_eq]
  have hu := R.unit_pos
  field_simp

theorem cost_eq :
    V.data.U * (1/(V.data.f-V.data.w)+1/(V.data.w-V.data.a)) = V.scene.upperCost := by
  rw [V.upperPrice, Corridor566.Scene.upperCost, mul_comm R.unit, mul_assoc]
  congr 1
  change R.unit * (1/(R.f-R.w)+1/(R.w-R.a)) = 1/(R.at' R.f-1)+1/(1-R.at' R.a)
  rw [R.sub_eq R.f, R.sub_eq R.w, R.w_eq, mul_add, ← mul_div_assoc, ← mul_div_assoc,
    mul_div_mul_left _ _ R.unit_pos.ne', mul_div_mul_left _ _ R.unit_pos.ne']

theorem alpha_eq : V.data.alpha = V.scene.alpha := by
  change 1-(R.w-R.η)*(1/(R.β-R.w)+1/(R.N-R.w)) =
    1-(1-R.at' R.η)*(1/(R.at' R.β-1)+1/(R.at' R.N-1))
  rw [R.sub_eq R.w, R.sub_eq R.β, R.sub_eq R.N, R.w_eq]
  have hu := R.unit_pos
  field_simp

theorem pay : V.scene.toll < V.scene.upperCost := by
  have h := V.data.toll.trans_eq V.cost_eq
  have he := V.gain (show R.a < R.w from V.data.aw) le_rfl
  rw [R.w_eq] at he
  have ha := sub_pos.mpr (show R.a < R.w from V.data.aw)
  have hb := sub_pos.mpr (show R.η < R.w from V.data.ew)
  have hc := sub_pos.mpr R.cw
  have hd := sub_pos.mpr (R.ab.trans R.bc)
  change (R.w-R.η)*(R.c-R.a)*V.data.gain R.w / ((R.w-R.c)*(R.w-R.a)) < _ at h
  have hh := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (mul_pos hb hd).le) (mul_pos hc ha).le).trans_lt h
  apply lt_of_eq_of_lt _ hh
  change (1-R.at' R.η)*(R.at' R.c-R.at' R.a)*V.scene.gain 1 /
    ((1-R.at' R.c)*(1-R.at' R.a)) = _
  rw [R.sub_eq R.w R.η, R.sub_eq R.c R.a, R.sub_eq R.w R.c, R.sub_eq R.w R.a, R.w_eq]
  have hu := R.unit_pos
  field_simp

theorem head : V.scene.Head :=
  ⟨V.headPrices.1, V.headPrices.2.1, V.headPrices.2.2, V.chord, V.pay,
    V.cost_eq.symm.trans_lt (V.data.slope_cost.trans_eq V.alpha_eq)⟩

end Reading.Valid

end
end SPR.N8.Upper566
