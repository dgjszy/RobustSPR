import SPR.N9.RatioCost.Move

/-!
# Move the first interpolation node toward the common second one
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Chart
variable (C : Chart) {x y z k B H : ℝ}

theorem reciprocal (hx : 0 < x) (h : x < y) (g : y < z) (hz : z < 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1) :
    Rising (y - x) (z - y) (1 / line k x) (1 / line k y) (1 / line k z) := by
  have r : Rising (z - y) (y - x) (line k z) (line k y) (line k x) :=
    ⟨pos hk' (hx.trans (h.trans g)) hz,sub_le_sub_left (mul_le_mul_of_nonneg_left g.le hk) _,
      sub_le_sub_left (mul_le_mul_of_nonneg_left h.le hk) _,
      by unfold line; exact le_of_eq (by ring)⟩
  exact r.inv (sub_pos.mpr g) (sub_pos.mpr h) (by unfold line; ring)

theorem convex (hx : 0 < x) (h : x < y) (g : y < z) (hz : z < 1)
    (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) :
    Rising (y - x) (z - y) (C.model B H x) (C.model B H y) (C.model B H z) := by
  have h₁ := sub_pos.mpr h
  have h₂ := sub_pos.mpr g
  have hf : Rising (y - x) (z - y) (C.rise x) (C.rise y) (C.rise z) :=
    ⟨C.rpos hx,add_le_add_right (mul_le_mul_of_nonneg_left h.le C.dp.le) _,
      add_le_add_right (mul_le_mul_of_nonneg_left g.le C.dp.le) _,
      by unfold rise; exact le_of_eq (by ring)⟩
  have r := (((hf.pow h₁ h₂ 4).mul
    (reciprocal hx h g hz zero_le_one le_rfl) h₁ h₂).mul
    (reciprocal hx h g hz hb hb') h₁ h₂).mul (reciprocal hx h g hz hh hh') h₁ h₂
  simpa only [model,term,prod,line,mul_one,one_mul,one_div,div_eq_mul_inv,mul_inv_rev,
    mul_assoc,mul_left_comm,mul_comm] using r
end Chart

namespace Cap
variable (P : Cap)
def dist := (P.p - P.b) / (P.Y - P.X)

theorem intercept : P.b - P.e = P.p - P.Y * P.dist := by
  have h := P.inc
  unfold e dist
  field_simp
  ring

theorem value : P.m = P.p - (P.Y - 1) * P.dist := by
  have h := P.inc
  unfold m dist
  field_simp
  ring

end Cap

end
end SPR.N9.RatioCost
