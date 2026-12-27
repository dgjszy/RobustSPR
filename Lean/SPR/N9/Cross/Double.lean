import SPR.N9.Cross.Eliminate

/-!
# The exact inequality for two contacts of a nonnegative quartic width
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Tangent

theorem double {P : ℝ[X]} {u v T a b r S t m p H l L₀ : ℝ}
    (hv : 0 < v) (ht : 0 < T) (he : v * (1 - T) = u)
    (hp₀ : P.natDegree ≤ 4) (hw : ∀ i, 0 ≤ P.coeff i)
    (hu : 0 < P.eval u) (hz : 0 < P.eval v)
    (hr : 1 < r) (ha : r < a) (hb : a < b)
    (hs : T * S < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : 0 < m) (hp : 0 < p) (hH : m < H) (hl : 0 < l) (hL : l < L₀)
    (atV : 2 * a + 2 * b + t - r - S + H + L₀ - 2 * m - 2 * p = Cone.rate P v v)
    (atU : 2 * (a / (1 - T * a)) + 2 * (b / (1 - T * b)) + t / (1 - T * t) -
      r / (1 - T * r) - S / (1 - T * S) + H / (1 + T * H) + L₀ / (1 + T * L₀) -
      2 * (m / (1 + T * m)) - 2 * (p / (1 + T * p)) = Cone.rate P v u) :
    1120 * b * (2 * a - r + t + H + l - 2 * m - 2 * p - 4) + 656 * b ^ 2 ≤
      400 * (2 * a ^ 2 - r ^ 2 + t ^ 2 + m ^ 2 + 2 * p ^ 2) := by
  have he₁ := hr.trans (ha.trans hb)
  have hv₁ := zero_lt_one.trans he₁
  have hk : 7 ≤ 5 * (7 * b / 5) := by linarith only [he₁]
  suffices key : 1120 * b * (2 * a - r + t + H + L₀ - 2 * m - 2 * p - 4) + 656 * b ^ 2 ≤
      400 * (2 * a ^ 2 - r ^ 2 + t ^ 2 + m ^ 2 + 2 * p ^ 2) by
    linarith only [key,mul_lt_mul_of_pos_left hL hv₁]
  rcases lt_or_ge (T * (7 * b / 5)) 1 with hh|hh
  · apply combined ht hr ha hb hs ht₀ ht₁ hm hp hH (hl.trans hL) hh
    intro k e
    subst k
    have h := Cone.weighted hp₀ hw hv hu hz ht he hk hh
    rw [← atV,← atU] at h
    unfold L U R
    linarith only [h]
  have bound := lt_of_mul_lt_mul_left (hs.trans_le hh) ht.le
  have h₀ := atV.le.trans (Cone.limit hp₀ hw hv hz)
  have h₁ : 0 ≤ 2 * a ^ 2 - r ^ 2 := by nlinarith only [ha,hr]
  linarith only [mul_le_mul_of_nonneg_left h₀ hv₁.le,mul_lt_mul_of_pos_left bound hv₁,
    h₁,sq_nonneg t,sq_nonneg m,sq_nonneg p,sq_nonneg b]
end
end SPR.N9.Cross

