import SPR.N9.Initial.Rate
import SPR.N9.Initial.Quartic

/-!
# The value and derivative at the two central marks cannot coexist
-/

namespace SPR.N9.Initial

noncomputable section


theorem clash {x n s c A k K T y p w : ℝ} (hx : 8 ≤ 5 * x) (hn : x ≤ n)
    (hc : 3 * x ≤ (2 * x - 1) * c) (hp : 0 < c) (ha : A * (c + 1) ≤ 2 * c)
    (hs : s * (x + 1) ≤ 2 * x) (ht : c < T) (hk : 0 < k) (hk' : k < x)
    (hy : 1 ≤ 3 * y) (hy' : y < 1) (he : T * (1 - y) = 1)
    (hp' : 0 ≤ p) (hw : 4 * w ≤ 4 - p * (1 - y ^ 4))
    (hj : K + k = 2 * n + 2 * x + c - 2 * A - s + p)
    (hv : (T - A) ^ 2 * (T + n) ^ 2 * (T + x) ^ 2 * (T - 1) * (T + 1 - s) ≤
      (T - c) * (T + k) * (T + K) * w * T ^ 5) : False := by
  let D := 2 * n + x + c - 2 * A - s
  obtain ⟨h₁,h₂⟩ := slope_min hx hn hp ha hs
  have ht' := hp.trans ht
  have h₃ : (T + K) * w ≤ T + (D + (x - k)) := by
    have h₄ : 51 ≤ 20 * (D + (x - k)) := by unfold D; linarith only [h₁,hk']
    rw [show K = D + (x - k) + p by unfold D; linarith only [hj]]
    exact pay hy hy' he ht' h₄ hp' hw
  have h₅ : (T + k) * ((T + K) * w) ≤ (T + x) * (T + D) := by
    have hh : 0 < D - k := sub_pos.mpr (hk'.trans h₂)
    linarith only [mul_le_mul_of_nonneg_left h₃ (add_pos ht' hk).le,
      mul_pos (sub_pos.mpr hk') hh]
  have h := Cone.bound hx hc ht hp ha hn hs
  unfold Cone.positive at h
  have h₆ := mul_lt_mul_of_pos_right h (add_pos ht' (hk.trans hk'))
  have h₇ := mul_le_mul_of_nonneg_right h₅ (mul_pos (sub_pos.mpr ht) (pow_pos ht' 5)).le
  unfold D at h₇
  linarith only [hv,h₆,h₇]

end
end SPR.N9.Initial

