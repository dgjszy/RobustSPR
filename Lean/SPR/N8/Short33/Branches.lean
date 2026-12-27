import SPR.N8.Short33.Margin

/-!
# Restoring the two rational price branches
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

theorem n_eq : 1 + R.z = R.n := by unfold Frame.z; ring
theorem δ_eq : 1 + R.C = R.δ := by unfold Frame.C; ring
theorem E_eq : R.z + R.m = R.E := by unfold Frame.z Frame.m Frame.E; ring

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem C_U : R.C * R.U₀ = R.z := mul_div_cancel₀ _ H.Cp.ne'
theorem choice : ∃ a : Bool, ∃ A B : ℝ, Small33.prices a R.n R.m = (A, B) ∧
    0 < A ∧ 0 < B ∧ R.floor = A / B := by
  have hn := H.np
  have hm := H.mp
  rcases min_choice R.n ((R.n + R.s) / (1 + R.m - R.s)) with h|h
  · exact ⟨true, R.n, 1, rfl, hn, one_pos, h.trans (div_one _).symm⟩
  refine ⟨false, R.n * (R.n + R.m) + R.m, R.n + R.n * R.m + R.m ^ 2,
    rfl, by positivity, by positivity,
    h.trans ?_⟩
  rw [div_eq_div_iff (by linarith only [H.sm] : 0 < 1 + R.m - R.s).ne'
    (by positivity : 0 < R.n + R.n * R.m + R.m ^ 2).ne']
  unfold Frame.s
  field_simp
  ring

theorem tA_eq {A B : ℝ} (hf : R.floor = A / B) :
    R.tA = A / (R.U₀ * R.δ * B) := by
  have hc := H.Cp
  have hz := H.zp
  rw [Frame.tA, hf, Frame.U₀]
  field_simp

theorem base_eq :
    1 / R.base = R.z * R.δ * ((R.n + R.m) ^ 2 - R.m) / (R.n * (R.n * (R.n + R.m) + R.m) * R.E) := by
  have hn := H.np
  have hm := H.mp
  have hz := H.zp
  have hd := H.δp
  have he := H.Ep
  have hs := H.sp
  have hu := H.nm
  rw [Frame.base, one_div, mul_inv_rev, mul_inv_rev, inv_div, inv_div, inv_div]
  rw [Frame.s]
  field_simp

end Valid

end
end SPR.N8.Tail33
