import SPR.N9.Anchor.Read

/-!
# A degree-four derivative bound paid by the same increment
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

private theorem power_bound {E : ℝ[X]} (hd : E.natDegree ≤ 4) (hz : E.coeff 0 = 0)
    (hp : ∀ i, 0 ≤ E.coeff i) {t b : ℝ} (ht : 0 < t) (hb : t < b) :
    b * E.eval t ≤ t * E.eval b ∧
    t * (b - t) * E.derivative.eval b ≤ 4 * t * E.eval b - 3 * b * E.eval t := by
  obtain ⟨d,hd',rfl⟩ : ∃ d, 0 < d ∧ b = t + d :=
    ⟨b - t,sub_pos.mpr hb,by ring⟩
  have h₁ := hp 1
  have h₂ := hp 2
  have h₃ := hp 3
  have h₄ := hp 4
  have de := E.natDegree_derivative_le
  rw [eval_eq_sum_range' (p := E) (x := t) (show E.natDegree < 5 by omega),
    eval_eq_sum_range' (p := E) (x := t + d) (show E.natDegree < 5 by omega),
    eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative,hz]
  constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem width : L.α ≤ 1 ∧ L.y ≤ 4 - 3 * L.α := by
  have hd : L.E.natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (L.valid.edge _ _) (L.valid.edge _ _))
  obtain ⟨h,k⟩ := power_bound hd L.flat (L.valid.widths _) L.τp L.τb
  refine ⟨(div_le_one (mul_pos L.τp L.Eb)).mpr h,?_⟩
  have ht := L.τp
  have he := L.Eb
  unfold α y
  field_simp
  linarith only [k]

end Frame

end
end SPR.N9.Anchor

