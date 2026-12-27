import SPR.N9.Pivot.Wall

/-!
# The fourth weak odd root pays for the full zero-mass increase
-/

namespace SPR.N9.Pivot

noncomputable section


open SPR.N8.Central

variable (A : Layout) {z : ℝ}

theorem discounted (hz : A.d < z) :
    (z-A.d)*fee A < (z-A.u)^2*(1-discount A z) := by
  have hu := sub_pos.mpr (A.ud.trans hz)
  have hv := sub_pos.mpr (A.vd.trans hz)
  have hd := sub_pos.mpr hz
  have hvd := sub_pos.mpr A.vd
  have hm : 1 ≤ (z-A.u)*(z-A.i)/(z-A.v)^2 :=
    (one_le_div (sq_pos_of_pos hv)).mpr (by
      rw [sq]; exact mul_le_mul (sub_le_sub_left A.uv.le _) (sub_le_sub_left A.iv.le _)
        hv.le hu.le)
  have ht := mul_le_mul_of_nonneg_right hm
    (mul_pos hvd (show 0 < 2*z-A.d-A.v by linarith only [hd,hv])).le
  have he : (z-A.u)^2*(1-discount A z) = (z-A.u)*(A.i-A.u)+
      (z-A.u)*(z-A.i)/(z-A.v)^2*((A.d-A.v)*(2*z-A.d-A.v)) := by
    unfold discount
    field_simp
    ring
  rw [he]
  unfold fee
  linarith only [ht,mul_pos (sub_pos.mpr A.ud) (sub_pos.mpr A.ui),sq_pos_of_pos hvd]

theorem wall_lower (hz : A.d < z) : (z-A.u)^2 < wall A z := by
  have hu := sub_pos.mpr (A.ud.trans hz)
  rw [wall,lt_div_iff₀ hu,sq]
  have h₁ := sub_lt_sub_left (eu A) z
  have h₂ := sub_lt_sub_left (pu A) z
  have h₃ := sub_lt_sub_left A.su z
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h₁ h₂.le hu (hu.trans h₁).le)
    h₃.le hu (mul_pos (hu.trans h₁) (hu.trans h₂)).le

theorem wall_value : wall A A.d ≤ value A := by
  have h₁ := sub_pos.mpr A.ed
  have h₂ := sub_pos.mpr (A.pe.trans_lt A.ed)
  have h₃ := sub_pos.mpr A.sd
  have h₄ := sub_pos.mpr A.ud
  unfold wall value Layout.part
  rw [mul_div_assoc]
  exact le_mul_of_one_le_right (by positivity)
    ((one_le_div (sub_pos.mpr A.vd)).mpr (sub_le_sub_left A.iv.le _))

theorem wall_lt (hz : A.d < z) : wall A z / z < floor A z := by
  have hu := A.up
  have hd := A.dp
  have hp := hd.trans hz
  have h₁ := sub_pos.mpr A.ud
  have h₂ := sub_pos.mpr (A.ud.trans hz)
  have he : wall A z / z - floor A z =
      (A.u-A.s)*(A.u-A.e)*(A.u-A.p)/A.u*(1/(z-A.u)-1/(A.d-A.u)) := by
    unfold floor wall base
    field_simp
    ring
  rw [← sub_neg,he]
  exact mul_neg_of_pos_of_neg
    (div_pos (mul_pos (mul_pos (sub_pos.mpr A.su) (sub_pos.mpr (eu A)))
      (sub_pos.mpr (pu A))) hu)
    (sub_neg.mpr (one_div_lt_one_div_of_lt h₁ (sub_lt_sub_right hz A.u)))

theorem wall_discount (hz : A.d < z) :
    wall A z * discount A z < z * floor A z - (z-A.d)*((bill A - base A)/A.d) := by
  have h := discounted A hz
  have hp := pos_of_mul_pos_right (lt_trans
    (mul_pos (sub_pos.mpr hz) (show 0 < fee A by
      unfold fee; linarith only [A.ui,A.vd])) h) (sq_nonneg _)
  have hh := h.trans (mul_lt_mul_of_pos_right (wall_lower A hz) hp)
  have hc := (div_lt_iff₀ (A.dp.trans hz)).mp (wall_lt A hz)
  linarith only [hc,hh,mul_le_mul_of_nonneg_left (expense A) (sub_pos.mpr hz).le]

end
end SPR.N9.Pivot

