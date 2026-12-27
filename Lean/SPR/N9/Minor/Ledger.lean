import SPR.N9.Minor.Input

/-!
# Reassembling the nine prices on a physical width
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

def quad (a : ℕ → ℝ) (P : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range 5, ∑ j ∈ range 5, a i * a j * P i j

namespace Site

variable (L : Site)

def K (a : ℕ → ℝ) := ∑ i ∈ range 5, a i * price i L.x L.y L.z L.e

def sum₅ (a : ℕ → ℝ) := ∑ i ∈ range 5, a i

def up (a : ℕ → ℝ) := L.x * L.y * L.K a - edge L.x L.y L.e * (a 3 + (3 + 2 * L.e) * a 4)
def lift (a : ℕ → ℝ) := L.y * L.up a - 2 * edge L.x L.y L.e * a 4

structure Allowed (a : ℕ → ℝ) : Prop where
  nn : ∀ i < 5, 0 ≤ a i
  A : 0 ≤ L.up a
  B : 0 ≤ L.lift a
  C : 0 ≤ 3 * a 3 * (L.K a - sum₅ a) + 2 * a 2 * L.K a
  D : 0 ≤ 4 * a 4 * (L.K a - sum₅ a) + a 3 * L.K a

theorem fees (a : ℕ → ℝ) :
    ∑ i ∈ range 5, a i * fee i L.x L.y L.z L.e = L.up a := by
  simp only [fee,mul_sub,sum_sub_distrib]
  unfold up K
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  · norm_num [sum_range_succ,N]
    ring

theorem extras (a : ℕ → ℝ) :
    ∑ i ∈ range 5, a i * extra i L.x L.y L.z L.e = L.lift a := by
  simp only [extra,mul_sub,sum_sub_distrib]
  rw [lift,← L.fees,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by ring
  · norm_num [sum_range_succ,N]
    ring

end Site
end
end SPR.N9.Minor

