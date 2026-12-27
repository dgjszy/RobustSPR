import SPR.N9.Low66.Basics

/-!
# Move the height first while the relative loss is fixed
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

def edge (d : ℝ) := 5*(1-d)/(2+5*d)

theorem edge_mono {d e : ℝ} (hd : 0 < d) (he : d ≤ e) : edge e ≤ edge d := by
  have := hd.trans_le he
  rw [edge,edge,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

include S

theorem compare : C G * edge G.δ ≤ (5/2)*Z G := by
  have hh := sub_pos.mpr G.h1
  have hy := sub_pos.mpr G.y1
  have hd := dp G
  unfold C edge Z r
  field_simp
  have h := delta_Y G
  linarith only [h,mul_nonneg (mul_nonneg G.yp.le hd.le)
    (sub_nonneg.mpr S.height.le),congrArg (fun x => G.Y*x) h]

theorem peak {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (he : 5/2-k*edge G.δ ≤ a) :
    C G-k*Z G ≤ a := by
  have hh : 0 < C G := r_pos G.hp G.h1
  linarith only [mul_le_mul_of_nonneg_left he hh.le,
    mul_le_mul_of_nonneg_left (compare S) hk.le,
    mul_le_mul_of_nonneg_right (height S).le ha]

theorem coarse : C G-2*Z G ≤ 25/18 := by
  apply peak S (by norm_num) (by norm_num)
  have h := edge_mono (dp G) (half S).le
  norm_num [edge] at h
  unfold edge
  linarith only [h]

end
end SPR.N9.Low66
