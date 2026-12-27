import SPR.N9.Initial.Recover

/-!
# A strict comparison for every initial chord with the indicated spacings
-/

namespace SPR.N9.Initial

noncomputable section


namespace Cone

theorem bound {x c T A n s : ℝ} (hx : 8 ≤ 5 * x) (hc : 3 * x ≤ (2 * x - 1) * c)
    (ht : c < T) (hp : 0 < c) (ha : A * (c + 1) ≤ 2 * c)
    (hn : x ≤ n) (hs : s * (x + 1) ≤ 2 * x) : 0 < positive x c T A n s := by
  let f := 2 * (5 * x) - 5
  have hf : 0 < f := by unfold f; linarith
  have hk : 0 < c * f + f := by positivity
  have hg : 0 < 5 + 5 * x := by linarith
  have he : 0 ≤ c * f - 3 * (5 * x) := by unfold f; linarith only [hc]
  have hd : 0 ≤ 2 * (c * f) - A * (c * f + f) := by
    linarith only [mul_le_mul_of_nonneg_right ha hf.le]
  have hw : 0 ≤ 2 * (5 * x) - s * (5 + 5 * x) := by linarith only [hs]
  have h := certified (sub_nonneg.mpr hx) (div_nonneg he hf.le) (sub_pos.mpr ht).le
    (div_nonneg hd hk.le) (sub_nonneg.mpr hn) (div_nonneg hw hg.le)
  simp only [form,N,Nat.cast_ofNat,sub_add_cancel] at h
  rw [show 2 * (5 * x) - 5 = f from rfl,div_mul_cancel₀ _ hf.ne',add_sub_cancel,
    show c * f + (T - c) * f = T * f by ring,div_mul_cancel₀ _ hk.ne',sub_sub_cancel,
    show 5 * x + 5 * (n - x) = 5 * n by ring,div_mul_cancel₀ _ hg.ne',sub_sub_cancel,clear] at h
  have h₁ : 0 < 125 * f ^ 7 * (c * f + f) ^ 2 * (5 + 5 * x) * positive x c T A n s :=
    by linarith only [h]
  exact pos_of_mul_pos_right h₁ (by positivity)

end Cone

end
end SPR.N9.Initial

