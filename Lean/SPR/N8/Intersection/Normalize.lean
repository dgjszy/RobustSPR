import SPR.N8.Intersection.Root

/-!
# One normalization for all four readings
-/

namespace SPR.N8.Intersection

noncomputable section

namespace Model

variable (M : Model)

variable {d A B : ℝ}

/-- Evaluate the x-inequality after normalizing the value at v.
A and B are the residues, without a factor d or L removed. -/
theorem xBound (hd : 0 < d) (hz : d < M.Z)
    (hv : A / (M.E - d) + B / (M.E + M.L) = M.V)
    (hx : M.V + (M.E - M.Z) * M.X ≤ A / (M.Z - d) + B / (M.Z + M.L)) :
    M.rx d ≤ A / (M.E - d) := by
  have h₁ := sub_pos.mpr (hz.trans M.ze)
  have h₂ := sub_pos.mpr hz
  have h₃ := M.lp
  have h₄ := M.ep
  have h₅ := M.zp
  have he : M.X ≤ (A / (M.E - d)) / (M.Z - d) + (B / (M.E + M.L)) / (M.Z + M.L) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr M.ze)
    refine (le_sub_iff_add_le'.mpr hx).trans_eq ?_
    rw [← hv]
    field_simp
    ring
  rw [rx, gap, div_le_iff₀ (add_pos h₃ hd)]
  rw [← hv]
  have ht := mul_le_mul_of_nonneg_left he (mul_pos h₂ (add_pos h₅ h₃)).le
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) ht

/-- Use the normalized masses for both lower bounds. -/
theorem normalized (hd : 0 < d) (hz : d < M.Z) (ha : 0 < A) (hb : 0 < B)
    (hv : A / (M.E - d) + B / (M.E + M.L) = M.V)
    (hx : M.V + (M.E - M.Z) * M.X ≤ A / (M.Z - d) + B / (M.Z + M.L))
    (hi : M.W < B / M.L * (1 - M.b) - A / d * (1 - M.a d))
    (hc : M.C < A / d * M.a d - B / M.L * M.b) : M.Conclusion := by
  have ht := sub_pos.mpr (hz.trans M.ze)
  have hu := add_pos M.ep M.lp
  have hr := div_pos ha ht
  have hs := div_pos hb hu
  have hl : M.left d (A / (M.E - d)) = A / d := by
    rw [left, mul_div_cancel₀ _ ht.ne']
  have hR : M.right (A / (M.E - d)) = B / M.L := by
    rw [right, ← hv, add_sub_cancel_left, mul_div_cancel₀ _ hu.ne']
  apply M.root (d := d) (r := A / (M.E - d))
  refine ⟨hd, hz, hr, (lt_add_of_pos_right _ hs).trans_eq hv, M.xBound hd hz hv hx, ?_, ?_⟩
  · rwa [intercept, hl, hR]
  · rwa [cost, hl, hR]

/-- The simultaneous comparison also works when the first upper bound
has slack. The scaling used here keeps every strict lower bound. -/
theorem transfer (hd : 0 < d) (hz : d < M.Z) (ha : 0 < A) (hb : 0 < B)
    (hv : A / (M.E - d) + B / (M.E + M.L) ≤ M.V)
    (hx : M.V + (M.E - M.Z) * M.X ≤ A / (M.Z - d) + B / (M.Z + M.L))
    (hi : M.W < B / M.L * (1 - M.b) - A / d * (1 - M.a d))
    (hc : M.C < A / d * M.a d - B / M.L * M.b) : M.Conclusion := by
  let t := M.V / (A / (M.E - d) + B / (M.E + M.L))
  have h := add_pos (div_pos ha (sub_pos.mpr (hz.trans M.ze))) (div_pos hb (add_pos M.ep M.lp))
  have ht : 1 ≤ t := (one_le_div h).mpr hv
  have hp := zero_lt_one.trans_le ht
  apply M.normalized hd hz (mul_pos hp ha) (mul_pos hp hb)
  · rw [mul_div_assoc, mul_div_assoc, ← mul_add]
    exact div_mul_cancel₀ _ h.ne'
  · refine hx.trans ((le_mul_of_one_le_left
      (add_pos (div_pos ha (sub_pos.mpr hz)) (div_pos hb (add_pos M.zp M.lp))).le ht).trans_eq ?_)
    ring
  · refine hi.trans_le ((le_mul_of_one_le_left (M.wp.trans hi).le ht).trans_eq ?_)
    ring
  · refine hc.trans_le ((le_mul_of_one_le_left (M.cp.trans hc).le ht).trans_eq ?_)
    ring

end Model
end
end SPR.N8.Intersection
