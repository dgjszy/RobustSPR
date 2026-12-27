import SPR.N8.Orientation.Bands

/-!
# Absolute value ratios from the true band roots

Work with actual quartics and cubics in either reading. Each leading
coefficient cancels against itself, never against another leading
coefficient. The ratio identities are valid even at zeros.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

namespace Chord

/-- Ratio at the two endpoints of the chord. -/
def ratio (x y : ℝ) (P : ℝ[X]) := |P.eval y| / |P.eval x|

/-- Ratio contributed by one real root. -/
def dist (x y z : ℝ) := |y-z| / |x-z|

theorem ratio_mul (x y : ℝ) (P Q : ℝ[X]) :
    ratio x y (P * Q) = ratio x y P * ratio x y Q := by
  rw [ratio,ratio,ratio,eval_mul,eval_mul,abs_mul,abs_mul,mul_div_mul_comm]

theorem ratio_linear (x y z : ℝ) : ratio x y (X-C z) = dist x y z := by
  simp [ratio,dist]

theorem ratio_triple {P : ℝ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ 3)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hc : P.eval c = 0) (x y : ℝ) :
    ratio x y P = dist x y a * dist x y b * dist x y c := by
  let r : Fin 3 → ℝ := ![a,b,c]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
  have he : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h₀ : ratio x y (C P.leadingCoeff) = 1 := by
    simp [ratio,leadingCoeff_ne_zero.mpr hp]
  rw [factor_of_distinct_roots hp hd _ hm.injective he,ratio_mul,h₀,one_mul,Fin.prod_univ_three]
  simp only [ratio_mul,ratio_linear]
  rfl

theorem ratio_four {P : ℝ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ 4)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hc : P.eval c = 0) (hd' : P.eval d = 0)
    (x y : ℝ) : ratio x y P = dist x y a * dist x y b * dist x y c * dist x y d := by
  let r : Fin 4 → ℝ := ![a,b,c,d]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
  have he : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd'
  have h₀ : ratio x y (C P.leadingCoeff) = 1 := by
    simp [ratio,leadingCoeff_ne_zero.mpr hp]
  rw [factor_of_distinct_roots hp hd _ hm.injective he,ratio_mul,h₀,one_mul,Fin.prod_univ_four]
  simp only [ratio_mul,ratio_linear]
  rfl

end Chord

namespace Witness

open Chord

variable {K : Box 8} (W : Witness K) (d : Bool)

theorem ratio_even (e : Bool) (x y : ℝ) :
    ratio x y (E K d e) =
      Chord.dist x y (W.band d 0 e) * Chord.dist x y (W.band d 2 e) *
      Chord.dist x y (W.band d 4 e) * Chord.dist x y (W.band d 6 e) := by
  have hp : E K d e ≠ 0 := by
    intro hz
    have hh := E_zero W.stable d e
    simp [hz] at hh
  apply ratio_four hp (ev_degree _ (end_degree K e).1)
  · exact W.band_lt d (by cases e <;> decide)
  · exact W.band_lt d (by cases e <;> decide)
  · exact W.band_lt d (by cases e <;> decide)
  all_goals exact W.band_even_zero _ _ _ (by decide)

theorem ratio_odd (o : Bool) (x y : ℝ) :
    ratio x y (H K d o) =
      Chord.dist x y (W.band d 1 o) * Chord.dist x y (W.band d 3 o) *
      Chord.dist x y (W.band d 5 o) := by
  have hp : H K d o ≠ 0 := by
    intro hz
    have hh := H_top K d W.stable o
    simp [hz] at hh
  apply ratio_triple hp (H_degree _ _ _)
  · exact W.band_lt d (by cases o <;> decide)
  · exact W.band_lt d (by cases o <;> decide)
  all_goals exact W.band_odd_zero _ _ _ (by decide)

end Witness
end
end SPR.N8
