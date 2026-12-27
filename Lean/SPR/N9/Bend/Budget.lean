import SPR.N9.Bend.Cut

/-!
# A simultaneous inequality at the actual upper and lower locations
-/

namespace SPR.N9.Bend

noncomputable section


namespace Cut

variable (U : Cut)

theorem second (h : U.atRoot U.E + U.atRoot U.X - U.atRoot U.C < -U.atRoot U.Z) :
    (U.H - U.Z) * (1 / (U.E - U.B) + (U.C - U.X) / ((U.X - U.B) * (U.C - U.H))) < 1 := by
  have he := sub_pos.mpr U.FE
  have hx := sub_pos.mpr U.FX
  have hc := sub_pos.mpr (U.GF.trans U.FC)
  have hp := sub_pos.mpr U.XC
  have hz := sub_pos.mpr U.ZG
  have h' : 1 / (U.E - U.F) + (U.C - U.X) / ((U.X - U.F) * (U.C - U.G)) < 1 / (U.G - U.Z) := by
    field_simp
    linarith only [U.expand h]
  have h₁ := one_div_le_one_div_of_le he (sub_le_sub_left U.BF.le U.E)
  have h₂ := div_le_div_of_nonneg_left hp.le (mul_pos hx hc)
    (mul_le_mul (sub_le_sub_left U.BF.le U.X) (sub_le_sub_left U.HG.le U.C)
      hc.le (sub_pos.mpr (U.BF.trans U.FX)).le)
  have h₃ := one_div_le_one_div_of_le (sub_pos.mpr U.ZH) (sub_le_sub_right U.HG.le U.Z)
  rw [mul_comm,← lt_div_iff₀ (sub_pos.mpr U.ZH)]
  exact ((add_le_add h₁ h₂).trans_lt h').trans_le h₃

/-- Only a single inequality is needed. Its two positive terms yield both tests. -/
theorem both
    (h : U.atRoot U.D - U.atRoot 1 +
      (U.atRoot U.E + U.atRoot U.X - U.atRoot U.C) < -U.atRoot U.Z)
    (hp : 0 < U.atRoot U.D - U.atRoot 1)
    (hq : 0 < U.atRoot U.E + U.atRoot U.X - U.atRoot U.C) :
    (1 - U.D) * (1 - U.Z) < (1 - U.B) * (1 - U.H) ∧
    (U.H - U.Z) * (1 / (U.E - U.B) + (U.C - U.X) / ((U.X - U.B) * (U.C - U.H))) < 1 :=
  ⟨U.first (by linarith only [h,hq]),U.second (by linarith only [h,hp])⟩

end Cut

end
end SPR.N9.Bend

