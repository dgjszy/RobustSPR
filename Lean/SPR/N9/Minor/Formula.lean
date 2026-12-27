import SPR.N9.Minor.Basis

/-!
# Factoring the three common positive denominators
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

theorem cancel_dens {s : ℕ} (hs : s ≤ 2) (u : ℝ) :
    L.pole 2 u = L.pole s u * (1 + u * L.y) ^ (2 - s) := by
  simp only [pole,dens,N,Nat.cast_one]
  have hp : (1 + u * L.y) ^ s * (1 + u * L.y) ^ (2 - s) = (1 + u * L.y) ^ 2 := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  linear_combination - (1 + u * L.x) ^ 2 * (1 + u * L.z) ^ 2 * hp

theorem pole_zero (s : ℕ) : L.pole s 0 = 1 := by simp [pole,dens,N]

theorem peak_zero (s : ℕ) : L.rateAt s 0 = 2 * L.x + s * L.y + 2 * L.z := by
  simp [rateAt,grad,N]

theorem low (s i : ℕ) :
    L.frac s i 0 = (if i = 0 then 1 else 0) / L.pole s L.F ∧
    deriv (L.frac s i) 0 =
      ((if i = 1 then 1 else 0) * L.pole s L.F+
       (if i = 0 then 1 else 0) * L.rateAt s L.F) / L.pole s L.F ^ 2 := by
  rw [(L.fracD s i L.Fp.le).deriv]
  rcases i with _ | _ | i <;> simp [frac]

theorem high (s i : ℕ) :
    L.frac s i L.F = L.F ^ i ∧
    deriv (L.frac s i) L.F = i * L.F ^ (i - 1) + L.F ^ i * (2 * L.x + s * L.y + 2 * L.z) := by
  rw [(L.fracD s i le_rfl).deriv]
  simp only [frac,sub_self,L.peak_zero,L.pole_zero,div_one,mul_one,one_pow,and_self]

theorem center (s i : ℕ) :
    L.frac s i 1 = 1 / L.pole s L.e ∧
    deriv (L.frac s i) 1 = (i * L.pole s L.e + L.rateAt s L.e) / L.pole s L.e ^ 2 := by
  rw [(L.fracD s i L.F1.le).deriv]
  simp only [frac,show L.F - 1 = L.e by unfold F; ring,one_pow,mul_one,one_mul,and_self]

end Site

end
end SPR.N9.Minor

