import SPR.N9.FreeRate.Shift

/-!
# A two-term remainder for the translated charge

The mixed numerator splits into its value at zero and s(t+J+s).
After cross multiplication the two charges are both nonnegative.
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {k n K T t s : ℝ}

private theorem comparison {J M L B : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hJ : M ≤ L * J) (hB : 0 ≤ B) (ht : 0 < t) (hs : 0 ≤ s) :
    (t * J + B + s * (t + J + s)) * (t * M) ≤ (t * J + B) * ((t + s) * (M + s * L)) := by
  have h := sub_nonneg.mpr hJ
  rw [← sub_nonneg]
  have hh : 0 ≤ s * M * B + s * (t + s) * (t * (L * J - M) + B * L) := by positivity
  convert hh using 1
  ring

theorem debit_shift (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T)
    (ht : 0 < t) (hs : 0 ≤ s) :
    debit (k + s) (n + s) K (T - s) (t + s) ≤ debit k n K T t := by
  have h := hk.trans hn
  have hd := den_pos hk h hK hT
  have hJ : den k n K T ≤ (n + T + K) * (k + n + T) := by
    unfold den
    linarith only [mul_pos (show 0 < n + T by positivity) (show 0 < k + T by positivity)]
  have hh := comparison hd (by positivity) hJ
    (show 0 ≤ T * (k + n + T) + k * n by positivity) ht hs
  have ha := sub_pos.mpr hn
  have hv : (k + s + (n + s) + (T - s)) * (t + T) + (k + s) * (n + s) =
      t * (k + n + T) + (T * (k + n + T) + k * n) + s * (t + (k + n + T) + s) := by ring
  rw [debit,debit,translate,show t + s + (T - s) = t + T by ring,
    show n + s - (k + s) = n - k by ring,hv,
    show (k + n + T) * (t + T) + k * n = t * (k + n + T) + (T * (k + n + T) + k * n) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hh
    (show 0 ≤ K * (n - k + K) * (t + T) by positivity) using 1 <;> ring

theorem debit_form (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T)
    (ht : 0 < t) :
    debit k n K T t =
      (K - space k n K T + (K * k * n * (n - k + K) / den k n K T) / (t + T)) / t := by
  have hd := den_pos hk (hk.trans hn) hK hT
  have he : 0 < t + T := by positivity
  unfold debit space
  field_simp
  unfold den
  ring

end SPR.N9.FreeRate
end
