import SPR.N9.PeakJet.State

/-!
# The four terms of the odd width at the reflected point
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

def odd (g δ x : ℝ) (i : Fin 4) :=
  (1+g*x)*(1-δ*x)/(1+x)^(3-i.val)

theorem odd_initial {g x : ℝ} (hg : 2 < g) (hx : 0 < x) (i : Fin 4) :
    1+(g-n i)*x-n i*(g-(n i+1)/2)*x^2 ≤ (1+g*x)/(1+x)^(3-i.val) := by
  rw [le_div_iff₀ (by positivity),← sub_nonneg]
  let v := g-2
  have he : g-2 = v := rfl
  rw [show g = v+2 by linarith]
  have hv : 0 < v := by linarith
  fin_cases i
  · convert mul_nonneg (pow_pos hx 3).le
      (show 0 ≤ 3*v*x^2+(8*v+1)*x+6*v+2 by positivity) using 1
    norm_num [n]; ring
  · convert mul_nonneg (pow_pos hx 3).le
      (show 0 ≤ (2*v+1)*x+3*v+2 by positivity) using 1
    norm_num [n]; ring
  · convert mul_nonneg (pow_pos hx 3).le (show 0 ≤ v+1 by positivity) using 1
    norm_num [n]; ring
  · norm_num [n]

theorem odd_bound (P : Peak) (h : P.AtPeak) {x : ℝ} (hx : 0 < x) (hd : x*P.δ < 1)
    (i : Fin 4) : 1+(P.g-n i-P.δ)*x-P.debt i*x^2 ≤ odd P.g P.δ x i := by
  have h0 : 0 ≤ P.basic i := by
    have := P.g2 h
    fin_cases i <;> norm_num [Peak.basic,n] <;> linarith
  unfold odd
  rw [mul_comm _ (1-P.δ*x),mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (odd_initial (P.g2 h) hx i)
    (show 0 ≤ 1-P.δ*x by linarith))
  have ht := mul_nonneg (mul_nonneg P.δ0 h0) (pow_pos hx 3).le
  unfold Peak.debt Peak.basic at *
  linarith only [ht]

end
end SPR.N9.PeakJet
