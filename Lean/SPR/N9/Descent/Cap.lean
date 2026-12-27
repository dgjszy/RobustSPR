import SPR.N9.Descent.Weight

/-!
# Both B and U keep a common bound in the original unit
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

open Weight

variable (F : Frame) {t : ℝ}

theorem eps_pos (ht : 0 < t) (hu : t < 1) : 0 < F.eps t :=
  div_pos (lower_pos F.S ht hu) (upper_pos F.S ht hu)

theorem eps_cap (ht : 0 < t) (hu : t < 1) (hp : F.S.p * t ≤ 1) :
    1 - t ≤ slack F.S.p t * F.eps t := by
  change 1 - t ≤ _ * (lower F.S t / upper F.S t)
  rw [← mul_div_assoc,le_div_iff₀ (upper_pos F.S ht hu)]
  unfold slack
  rcases min_choice (1 : ℝ) (1 - t + 2 * (F.S.p - 1) * t) with h|h
  · rw [h,one_mul]
    exact easy F.S ht hu
  rw [h]
  linarith only [small F.S F.good ht hu hp]

end
end SPR.N9.Descent

