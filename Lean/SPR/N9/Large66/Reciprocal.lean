import SPR.N9.Large66.Table

/-!
# The whole reciprocal interval lies in the checked chart
-/
namespace SPR.N9.Large66
noncomputable section

open Short66

open Set

theorem tested {z l s x y : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (hl : l ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hx' : x ≤ 8)
    (hy : 0 < y) (hr : root z*y < 1) (hc : 5/(14-5*l) ≤ y) :
    estimate z l s x y ≤ price z l y := by
  have hd : 0 < 14-5*l := by linarith only [hl.2]
  let t := (1/y-root z)/((14-5*l)/5-root z)
  have h₁ : root z < 1/y := (lt_div_iff₀ hy).mpr hr
  have h₂ : 1/y ≤ (14-5*l)/5 := by
    rw [div_le_iff₀ hy,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<5)]
    linarith only [(div_le_iff₀ hd).mp hc]
  have ht₀ := sub_pos.mpr (h₁.trans_le h₂)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (sub_pos.mpr h₁) ht₀).le,(div_le_one ht₀).mpr (by linarith only [h₂])⟩
  have hu : x/8 ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one (by norm_num)).mpr hx'⟩
  have he := box ⟨hz.le,hz'⟩ hl hs hu ht
  let b := (1-t)*5*(1+z+z^2)+t*(1+z)*(14-5*l)
  have hh : b*y = 5*(1+z) := by
    have h : t*((14-5*l)/5-root z) = 1/y-root z := div_mul_cancel₀ _ ht₀.ne'
    rw [root] at h
    field_simp at h
    unfold b
    linarith only [h]
  have hb := pos_of_mul_pos_left (hh.symm ▸ (by positivity : (0:ℝ)<5*(1+z)) : 0 < b*y) hy.le
  simp only [tab,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat] at he
  change 0 ≤ table z l s (8*(x/8)) (5*(1+z)) b at he
  rw [show 8*(x/8) = x by ring,table_spec _ _ _ _ _ _ hz hx hb,
    show 5*(1+z)/b = y from (div_eq_iff hb.ne').mpr (by rw [mul_comm y,hh])] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he (by positivity))

end
end SPR.N9.Large66
