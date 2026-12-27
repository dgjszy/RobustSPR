import SPR.N9.Opposed.Wide

/-!
# Small deficit closed by one scalar square
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Ends

variable {h : Window} (e : Ends h) {w : Weights}


private theorem constant_term {a p j : ℝ} (ha : 6 / 7 < a) (hu : a < 1)
    (hp : 6 / 7 < p) (hj : 0 ≤ j) :
    0 ≤ 3*p^2+(8*a-a^2-5)*p+9*a^2/4-2*a-2*a^3/5+
      (3*p^2-(4*a+4)*p+1+a-a^2)*j+(5*p-2)*j^2+j^3 := by
  have hh : 0 < a := by linarith only [ha]
  have ht : 0 < p := by linarith only [hp]
  have hk : 6/7 ≤ 8*a-a^2-5 := by linarith only [ha,pow_le_one₀ hh.le hu.le (n := 2)]
  have h₀ : 15/7 < 3*p^2+(8*a-a^2-5)*p+9*a^2/4-2*a-2*a^3/5 := by
    linarith only [mul_le_mul_of_nonneg_right hk ht.le,hu,ha,hp,
      sq_nonneg (p-6/7),sq_nonneg (a-6/7),pow_le_one₀ hh.le hu.le (n := 3)]
  have h₁ : -(13/3) ≤ 3*p^2-(4*a+4)*p+1+a-a^2 := by
    linarith only [sq_nonneg (3*p-4),mul_pos (sub_pos.mpr hu) ht,mul_pos (sub_pos.mpr hu) hh]
  have h₂ : 16/7 < 5*p-2 := by linarith only [hp]
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ hj,mul_le_mul_of_nonneg_right h₂.le
    (sq_nonneg j),sq_nonneg (96*j-91),pow_nonneg hj 3]

private theorem positive_sum {a p j x : ℝ} (ha : 6 / 7 < a) (hu : a < 1)
    (hp : 6 / 7 < p) (hj : 0 ≤ j) (hx : 0 < x) :
    0 ≤ 2*x^3+(6*p-2+4*j)*x^2+
      x*(4*p^2+4*a-a^2/2-2+(8*p-4-2*a)*j+4*j^2)+
      (3*p^2+(8*a-a^2-5)*p+9*a^2/4-2*a-2*a^3/5+
       (3*p^2-(4*a+4)*p+1+a-a^2)*j+(5*p-2)*j^2+j^3) := by
  have hh : 0 < a := by linarith only [ha]
  have h₀ : 0 < 6*p-2+4*j := by linarith only [hp,hj]
  have h₁ : 0 < 4*p^2+4*a-a^2/2-2 := by
    linarith only [sq_nonneg p,ha,pow_le_one₀ hh.le hu.le (n := 2)]
  have h₂ : 0 < 8*p-4-2*a := by linarith only [hp,hu]
  exact add_nonneg (by positivity) (constant_term ha hu hp hj)

theorem narrow (J : e.Data w) (hd : e.δ ≤ 1) :
    0 < (e.k₁ w-h.cut)*3*e.k₂ w+2*e.k₃ w := by
  have hm := e.gain J
  have hj : 1-e.δ ≤ 3/2*(w.first h.T-1/2) := by linarith only [hm,hd]
  have ht : h.T/2 ≤ e.Y-(1-e.δ) := by
    unfold δ M
    linarith only [h.TA,h.one,J.tail,e.pm]
  apply e.reserve J hj ht le_rfl hd
  have hp := e.reduce (j := 1-e.δ) (by linarith only [e.Yp,hd])
  have hw := positive_sum (J.head.trans (h.AC.trans e.Ca)) e.at' J.tail
    (sub_nonneg.mpr hd) (sub_pos.mpr e.pm)
  unfold term
  unfold reduced at hp
  unfold δ M at hw hp ⊢
  linarith only [hp,hw]

theorem Data.bound {e : Ends h} (J : e.Data w) :
    0 < (e.k₁ w-h.cut)*3*e.k₂ w+2*e.k₃ w :=
  (le_total 1 e.δ).elim (e.wide J) (e.narrow J)

end Ends

end
end SPR.N9.Opposed

