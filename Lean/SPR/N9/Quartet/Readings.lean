import SPR.N9.Quartet.Value
import SPR.N9.Quartet.Sum

/-!
# Read the same nonnegative coefficients at both marked positions
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open SPR.N8.Tail56.Price (exponent values)
open SPR.N8.Tail56 (mean)

include F

theorem derivatives (ha : Allowed L.m L.p L.l L.K) :
    L.f L.p * (L.rate L.p - L.degreeMean / L.p) ≤
      L.f L.m * (L.c₀ * L.rate L.m - L.d₀ / L.m) :=
  L.comparison (ha.all L.mpos L.step L.pl L.balance.1 (hpos (L := L))
    L.hm F.short_root F.large_root)

theorem values_bound : L.m / L.p * L.f L.p ≤ L.f L.m * (1 + L.rate L.m - 1 / L.m) := by
  have he : 1 + L.rate L.m - 1 / L.m = 1 * L.rate L.m - (1 - L.m) / L.m := by
    have h := L.mpos
    field_simp
    ring
  have hr : L.f L.p = ∑ i : Fin 5, L.E.coeff (exponent i) * reading (exponent i) L.p L.h := by
    rw [Frame.f,← (values L.even.degree L.p).1,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold SPR.N8.Tail56.Price.coeff reading
    ring
  rw [he,←L.sum _ _ _ L.hm,hr,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,show L.p = L.m + 1 from L.step]
  exact mul_le_mul_of_nonneg_left (value_bound L.mpos F.large_root L.hm
    (exponent i) (Nat.sub_le _ _)) (L.even.coeff _)

end Shape

end
end SPR.N9.Quartet

