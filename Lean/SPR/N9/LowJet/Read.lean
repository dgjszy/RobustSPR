import SPR.N9.LowJet.Three
import SPR.N9.LowJet.Difference

/-!
# The common wave is exactly the signed polynomial test
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

def mass := 6 * (1 - P.ρ ^ 2)

theorem fpos {x : ℝ} (hx : x < 1) : 0 < f₅ x := by
  simp only [f₅,Cross.Cone.N,Nat.cast_one]
  exact pow_pos (sub_pos.mpr hx) 5

theorem wave_eq (x : ℝ) : P.wave x = m₃ P.ρ x / f₅ x := by
  simp only [m₃,f₅,Cross.Cone.N,Nat.cast_one,wave]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem mass_pos : 0 < P.mass :=
  mul_pos (by norm_num) (sub_pos.mpr (g.rho_k.trans P.k1))

theorem cubic_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < m₃ P.ρ x := by
  simp only [m₃,Cross.Cone.N,Nat.cast_one]
  exact mul_pos (pow_pos (single hx hx' g.rho1.le) 2) (single hx hx' (g.rho_k.trans P.k1).le)

theorem delta_neg (j : P.Three) :
    delta P.h P.b P.t P.ρ (P.mass * P.Z₀) P.mass < 0 := by
  have hs := j.rise
  simp only [rising,wave_eq] at hs
  exact neg_delta (fpos P.t1) (fpos P.b1) g.mass_pos hs

theorem negative (j : P.Three) {n : ℕ} {e d : ℝ} (hn : 0 < n) (he : 0 ≤ e) (hd : 0 ≤ d) :
    combine n P.h P.b P.t P.ρ (P.mass * P.Z₀) P.mass
      (P.mass * P.E₀) (2 * P.mass * P.D₀) e d < 0 := by
  have hw : 0 < weight P.b P.t P.ρ := add_pos
    (mul_pos (fpos P.b1) (g.cubic_pos P.tp P.t1))
    (mul_pos (fpos P.t1) (g.cubic_pos P.bp P.b1))
  have hm := g.mass_pos
  norm_num only [combine,Cross.Cone.N,Nat.cast_ofNat]
  apply add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) (g.delta_neg j))
  apply mul_nonpos_of_nonneg_of_nonpos (mul_pos P.hp hw).le
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_neg_of_pos_of_neg hm j.e).le) (mul_nonpos_of_nonneg_of_nonpos hd
    (mul_neg_of_pos_of_neg (by positivity) j.d).le)
end Tests
end
end SPR.N9.Plane.Data
