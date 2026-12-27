import SPR.N9.Cap66.Restore

/-!
# Keep the physical constant and only charge the excess of the leading term
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

def n := G.ℓ-charge G-S.c
def pair (G : Gaps) := G.M^2*G.leading+G.constant
def amount (G : Gaps) := (G.ℓ-charge G)^2/4+G.B*(G.ℓ-charge G+G.a*G.ℓ)

theorem cpos : 0 < S.c := Short66.cp S.toSource

theorem free : Short66.free S.toSource < n S := by
  unfold n Short66.free Short66.budget
  linarith only [G.gp]

theorem np : 0 < n S := (Short66.free_pos S.toSource).trans (free S)
theorem spent : charge G+S.c+n S = G.ℓ := by unfold n;ring

theorem head : G.M^2*G.leading ≤
    (1-G.σ)*(n S^2/4+G.B*n S)+G.a*G.B*G.ℓ*(1+G.V*S.c) := by
  refine (Short66.head_upper S.toSource).trans ?_
  rw [Short66.front,show G.a^2*charge G=G.a*(G.a*charge G) by ring,scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Short66.free_pos S.toSource).le
      (free S).le 2) (by norm_num)) (mul_le_mul_of_nonneg_left (free S).le G.Bp))
    (sub_nonneg.mpr G.s1.le)) le_rfl

theorem difference {Z : ℝ} (hz : G.constant ≤ G.σ*Z) :
    pair G-amount G ≤ G.σ*(Z-n S^2/4)-S.c*(2*n S+S.c)/4+
      S.c*G.B*(G.a*G.ℓ*G.V-1) := by
  have hb := mul_nonneg (mul_pos G.sp (np S)).le G.Bp
  have hh := head S
  unfold pair amount
  unfold n at *
  linarith only [hh,hz,hb]

end
end SPR.N9.Cap66
