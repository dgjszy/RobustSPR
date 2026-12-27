import SPR.N9.PeakJet.Left

/-!
# Recovering every monomial price without dividing by its coefficient
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

namespace Model
variable (M : Model)

theorem price (j : ℕ) :
    M.fee j M.l*q M.Z 1^j*q M.Z M.a^2 = q M.Z M.p*q M.Z (-M.l) := by
  have hz : M.Z*5 = den M.a M.e := div_mul_cancel₀ _ (by norm_num)
  have hh : M.Z-M.a = 8*M.e/5 := by
    norm_num [Z,den,Cross.Cone.N]; ring
  have hi : M.Z-M.p = 3*M.e/5 := by unfold p; linarith
  have hd : q M.Z 1 = (den M.a M.e-5)/den M.a M.e := by
    have := M.dz
    rw [q,Z]
    field_simp
  rw [hd,div_pow,Params.fee,q,q,q,hh,hi]
  simp only [probe,Cross.Cone.N,Nat.cast_ofNat]
  have := M.dz
  have := M.ep
  have := M.Zp
  have := sub_pos.mpr M.dp
  field_simp
  rw [← hz]
  ring

theorem at_left {r : Fin 5 → ℝ} (h : (∑ i, r i*q M.Z 1^i.val)*M.sheets M.Z ≤ M.cap M.Z) :
    ∑ i, r i*M.fee (m i) M.l ≤ 1 := by
  have hp := qp M.Zp (M.pA.trans M.pZ)
  apply le_of_mul_le_mul_right _
    (mul_pos (pow_pos M.Z1 4) (pow_pos hp 2))
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (M.left M.pZ h)
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : (4:ℕ) = i.val + m i := by unfold m; omega
  rw [he,pow_add,← M.price (m i)]
  ring

end Model
end
end SPR.N9.PeakJet
