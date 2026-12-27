import SPR.N9.Narrow.Bundle

/-!
# Composition and averaging hold for any number of pairs
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


theorem join {j : ℕ} {P : Triple} {y : ℝ} (hb : S.bundle j P) (hy : S.inRange y) :
    S.bundle (j + 1) (P * S.pairedAt y) := by
  obtain ⟨a,ha,ha',hc,hm,hr⟩ := hb
  obtain ⟨hn,hv⟩ := S.angle_range hy
  refine ⟨a + S.angle y,add_nonneg ha hn,?_,?_,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ha' hv
  · intro u
    rw [Triple.fee_prod,Nat.cast_add,Nat.cast_one]
    change _ ≤ P.fee + (S.cost S.f₀ S.V - S.cost S.f₀ y)
    linarith only [hc u,S.cost_lower S.price_gamma hy.2,
      mul_nonneg S.zp.le (sq_nonneg (u - S.angle y))]
  · have he := mul_nonneg S.Bp.le (sub_nonneg.mpr hv)
    have h₁ := mul_le_mul_of_nonneg_right hm (add_pos_of_pos_of_nonneg S.zp he).le
    have h₂ := mul_nonneg (pow_nonneg S.zp.le j)
      (mul_nonneg (mul_nonneg S.Bp.le (sub_nonneg.mpr ha')) he)
    rw [Triple.mul_prod,S.pair_mul hy,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [h₁,h₂]
  rw [Triple.rate_prod,S.pair_rate hy,hr,add_div]

def parabola (X : ℝ) := S.z * X ^ 2 + (1 - S.V - S.δ * S.q₀) * X
def slack (j : ℕ) (X : ℝ) := S.z + S.B * (j * (S.V - X))

theorem average {j : ℕ} {P : Triple} (hb : S.bundle j P) (hj : 0 < j) :
    ∃ X, S.inRange X ∧ j * S.parabola X ≤ P.fee ∧
      S.z ^ j * S.slack j X ≤ S.z * P.mul ∧ P.rate = j * X / S.z := by
  obtain ⟨a,ha,ha',hc,hm,hr⟩ := hb
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj
  let X := a / j
  have he : a = j * X := (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨X,⟨div_nonneg ha hp.le,(div_le_iff₀ hp).mpr (by rwa [mul_comm])⟩,?_,?_,?_⟩
  · have h := hc X
    rw [he] at h
    rw [parabola]
    linarith only [h]
  · rw [slack,mul_sub (j : ℝ),← he]
    exact hm
  rw [hr,← he]

end Site

end
end SPR.N9.Billing

