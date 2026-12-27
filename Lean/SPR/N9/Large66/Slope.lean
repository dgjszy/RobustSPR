import SPR.N9.Short66.Regions

/-!
# A single square absorbs the quartic fee on the large-v range
-/
namespace SPR.N9.Large66
noncomputable section

open Twin66 Twin66.Gaps Short66
variable {G : Gaps} (S : Source G)

def debit (G : Gaps) := G.X*G.Y*G.ℓ*(1+G.e*G.ℓ/2)

theorem shape : 2*G.Y^2 + G.X^2 ≤ 2*targetY G*G.Y := by
  have hz := Short66.zp (G := G)
  have hy := G.yp
  unfold targetY root
  rw [← zY (G := G)]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (z G))
    (sub_nonneg.mpr (zu (G := G)))]

include S

theorem debit_le : debit G ≤ 5/4*G.X*G.Y := by
  have h₁ : G.e*G.ℓ < 1/2 := by
    linarith only [mul_lt_of_lt_one_right G.ep G.l1,small S.toCoeffs,G.y1]
  have hx := mul_pos G.xp G.yp
  unfold debit
  linarith only [mul_le_mul_of_nonneg_left G.l1.le hx.le,
    mul_lt_mul_of_pos_left h₁ (mul_pos hx G.lp)]

theorem slope (ht : 5 ≤ 7*G.H) : 9/16 ≤ 2*targetY G-debit G := by
  have hy : 5 < 14*G.Y := by linarith only [ht,largeY S]
  have hm : G.Y^4 ≤ G.Y^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ G.yp.le G.y1.le (n := 2))
      (sq_nonneg G.Y)]
  apply le_of_mul_le_mul_right _ G.yp
  linarith only [mul_le_mul_of_nonneg_right (debit_le S) G.yp.le,
    shape (G := G), sq_nonneg (8*G.X-5*G.Y^2),hm,
    mul_lt_mul_of_pos_right hy G.yp,G.yp]

theorem room : 3*G.V^2*G.B < G.R-targetY G := by
  have h : targetY G = G.Y+G.X-z G*G.Y/(1+z G) := by
    unfold targetY root
    have hh := add_pos one_pos (Short66.zp (G := G))
    rw [← zY (G := G)]
    field_simp
    ring
  linarith only [h,third_paid S.toCoeffs,early_bound S.toCoeffs,
    mul_nonneg G.vp.le S.h₃]

theorem absorb (ht : 5 ≤ 7*G.H) (hv : 9 ≤ G.V*8) :
    (1+G.V)*G.B ≤ (G.R-targetY G)*(G.R+targetY G-debit G) := by
  have hh : 1+G.V ≤ 3*G.V^2*(9/16) := by
    linarith only [hv,sq_nonneg (8*G.V-9)]
  have h := below S.toCoeffs
  linarith only [mul_le_mul_of_nonneg_right hh G.Bp,room S,
    mul_le_mul_of_nonneg_left (slope S ht) (sub_nonneg.mpr h.le),
    sq_nonneg (G.R-targetY G)]

end
end SPR.N9.Large66
