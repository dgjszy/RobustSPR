import SPR.N9.Minor.JetData

/-!
# A rational monomial and its derivative at the three marks
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def pole (s : ℕ) (u : ℝ) := dens s L.x L.y L.z u
def rateAt (s : ℕ) (u : ℝ) := grad s L.x L.y L.z u
def frac (s i : ℕ) (t : ℝ) := t ^ i / L.pole s (L.F - t)

theorem pole_pos (s : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < L.pole s u := by
  have hx := L.xp
  have hy := L.yp
  have hz := L.zp
  simp only [pole,dens,N,Nat.cast_one]
  positivity

theorem poleD (s : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ L.pole s (L.F - u)) (-L.rateAt s (L.F - t)) t := by
  have help (x : ℝ) (i : ℕ) :
      HasDerivAt (fun u ↦ (1 + (L.F - u) * x) ^ i)
        (i * (1 + (L.F - t) * x) ^ (i - 1) * (-x)) t := by
    have h := ((((hasDerivAt_id' t).const_sub L.F).mul_const x).const_add 1).pow i
    simpa only [neg_mul,one_mul] using! h
  have h := ((help L.x 2).mul (help L.y s)).mul (help L.z 2)
  simp only [pole,dens,rateAt,grad,N,Nat.cast_one,Nat.cast_ofNat]
  convert h using 1
  norm_num
  ring

theorem fracD (s i : ℕ) {t : ℝ} (ht : t ≤ L.F) :
    HasDerivAt (L.frac s i)
      ((i * t ^ (i - 1) * L.pole s (L.F - t) + t ^ i * L.rateAt s (L.F - t))/
        L.pole s (L.F - t) ^ 2) t := by
  have hp := (L.pole_pos s (sub_nonneg.mpr ht)).ne'
  have hd := ((hasDerivAt_id' t).pow i).fun_div (L.poleD s t) hp
  simpa only [frac,mul_one,mul_neg,sub_neg_eq_add] using! hd

end Site

end
end SPR.N9.Minor

