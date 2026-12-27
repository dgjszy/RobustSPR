import SPR.N9.Minor.Read

/-!
# The physical width contributes the same five coefficients to every column
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def part (k : ℝ) (s i : ℕ) (t : ℝ) := L.frac s (i + 1) t + k * L.frac s i t

def poly (a : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range 5, a i * t ^ i

def ratio (a : ℕ → ℝ) (k : ℝ) (w : ℕ → ℝ) (t : ℝ) :=
  ∑ s ∈ range 3, w s * (∑ i ∈ range 5, a i * L.part k s i t)

theorem actual (a : ℕ → ℝ) (k : ℝ) (w : ℕ → ℝ) :
    L.HasReadings (L.ratio a k w) (L.result a k w) := by
  apply hasBlend
  intro s hs
  apply hasBlend
  intro i _
  exact (L.column (show s ≤ 2 by omega) (i + 1)).merge (L.column (by omega) i) k

theorem poly_part (k : ℝ) (a : ℕ → ℝ) (s : ℕ) (t : ℝ) :
    (∑ i ∈ range 5, a i * L.part k s i t) = (t + k) * poly a t / L.pole s (L.F - t) := by
  rw [poly,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [part,frac,pow_succ]
  ring

def multiplier (w : ℕ → ℝ) (u : ℝ) :=
  w 0 * (1 + u * L.y) ^ 2 + w 1 * (1 + u * L.y) + w 2

theorem ratio_eq {t : ℝ} (hh : 0 < 1 + (L.F - t) * L.y) (k : ℝ) (a w : ℕ → ℝ) :
    L.ratio a k w t = (t + k) * poly a t * L.multiplier w (L.F - t) / L.pole 2 (L.F - t) := by
  have hx (s : ℕ) (hs : s ≤ 2) : (t + k) * poly a t / L.pole s (L.F - t) =
      (t + k) * poly a t * (1 + (L.F - t) * L.y) ^ (2 - s) / L.pole 2 (L.F - t) := by
    rw [L.cancel_dens hs]
    exact (mul_div_mul_right _ _ (pow_pos hh _).ne').symm
  norm_num [ratio,L.poly_part,sum_range_succ]
  rw [hx 0 (by decide),hx 1 (by decide)]
  norm_num [multiplier]
  ring

end Site

end
end SPR.N9.Minor

