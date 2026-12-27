import SPR.N9.Neg66.Level

/-!
# Recover the price inequality with no division by the possible quartic
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

def loss (G : Gaps) := t G*(2/3+G.V)
def span (G : Gaps) := (1-G.q)*(1+G.q-z G*G.q)

theorem loss_pos (G : Gaps) : 0 < loss G :=
  mul_pos (tp G) (add_pos (by norm_num) G.vp)

theorem span_eq (G : Gaps) :
    1+G.q-z G*G.q = (1+G.q)*(1-G.q-t G)/(1-G.q) := by
  have hp := G.qp
  have hq := sub_pos.mpr G.q1
  unfold z budget
  field_simp

theorem loss_eq (G : Gaps) :
    z G*G.q*(1-G.q)*(2+3*G.V) = 3*(1+G.q)*loss G := by
  have hp := G.qp
  have hq := sub_pos.mpr G.q1
  unfold z budget loss
  field_simp

include S hn

omit hn in
theorem span_pos : 0 < span G := by
  rw [span,span_eq]
  have hq := sub_pos.mpr G.q1
  have he : 0 < 1-G.q-t G := by linarith only [t1 S]
  exact mul_pos hq (div_pos (mul_pos (add_pos one_pos G.qp) he) hq)

omit hn in
theorem product : span G*dt G = z G*G.q := by
  have hq := sub_pos.mpr G.q1
  have he : 0 < 1-G.q-t G := by linarith only [t1 S]
  have hp := G.qp
  rw [span,span_eq,dt_eq (t1 S)]
  unfold z budget
  field_simp

theorem line_bound :
    10*loss G*high G.q ≤
      (5*dt G+3*G.V)*(1-high G.q)*(1-high G.q-loss G) := by
  have h := (tested S hn).2
  norm_num [test,Cross.Cone.N] at h
  rw [loss_eq] at h
  have hh : 5*G.q*z G = 5*span G*dt G := by linarith only [product S]
  rw [hh] at h
  have hb := botp G.qp
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<3)
    (add_pos one_pos G.qp)) (span_pos S)) (pow_pos hb 2))
  rw [high]
  field_simp
  unfold span at *
  linarith only [h]

end
end SPR.N9.Neg66
