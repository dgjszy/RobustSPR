import SPR.N9.Quartet.Ceiling
import SPR.N9.Quartet.Proximity

/-!
# Sum the five corrected derivatives with the coefficients of the same even width
-/

namespace SPR.N9.Quartet

noncomputable section

open Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame) [L.Active]


open SPR.N8.Tail56.Price (coeff exponent values)
open SPR.N8.Tail56 (mean)

def rate (t : ℝ) := L.height t + (mean L.E t - 3) / t

def c₀ := 1 + L.K / L.m
def d₀ := L.degreeMean + L.K / L.m

theorem sum (t c d : ℝ) (hh : L.h < t) :
    (∑ i : Fin 5, coeff L.E i * entry (exponent i) t L.h c d) =
      L.f t * (c * L.rate t - d / t) := by
  have ht := L.ypos.trans (L.yh.trans hh)
  have hd := sub_pos.mpr hh
  have hp := L.even.pos _ ht
  obtain ⟨h₁,h₂⟩ := values L.even.degree t
  have he (i : Fin 5) :
      coeff L.E i * entry (exponent i) t L.h c d =
        coeff L.E i * t ^ exponent i * ((c * t - (3 * c + d) * (t - L.h)) / t ^ 4) +
        coeff L.E i * t ^ exponent i * (exponent i:ℝ) * (c * (t - L.h) / t ^ 4) := by
    unfold entry
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,h₁,h₂]
  unfold f rate height mean
  field_simp
  ring

theorem comparison (F : ∀ i : ℕ, i ≤ 4 → pays i L.m L.h L.K) :
    L.f L.p * (L.rate L.p - L.degreeMean / L.p) ≤
      L.f L.m * (L.c₀ * L.rate L.m - L.d₀ / L.m) := by
  conv => lhs; rw [← one_mul (L.rate L.p)]
  rw [←L.sum _ _ _ (L.hm.trans L.mp),←L.sum _ _ _ L.hm]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (L.even.coeff _)
  have h := F (exponent i) (Nat.sub_le _ _)
  unfold pays at h
  rw [←show L.p = L.m + 1 from L.step,show 2 - L.K = L.degreeMean by unfold K; ring] at h
  exact h

end Frame

end
end SPR.N9.Quartet

