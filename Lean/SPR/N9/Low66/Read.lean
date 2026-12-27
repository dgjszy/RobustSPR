import SPR.N9.Low66.Bound

/-!
# The signed branch controls the early gap before selecting an endpoint
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

def delta_i (G : Gaps) := 2*J G-r (G.q+G.i)
def ceiling (G : Gaps) := delta_i G/(1-3*G.i+delta_i G)

theorem it (G : Gaps) : G.i < t G := lt_add_of_pos_left _ G.gp

theorem dt_price (G : Gaps) : 3*J G*(1-G.q)^2 ≤ 1 := by
  have h := sub_pos.mpr G.q1
  rw [J,r]
  field_simp
  linarith only [sq_nonneg (2*G.q-1)]

include S

theorem dt_shift : 3*J G*(t G-G.i) ≤ r (G.q+t G)-r (G.q+G.i) := by
  have h₁ := sub_pos.mpr (t1 S)
  have ht := it G
  have h₂ := sub_pos.mpr ((add_lt_add_right ht G.q).trans (t1 S))
  have h : r (G.q+t G)-r (G.q+G.i) =
      (t G-G.i)/((1-(G.q+t G))*(1-(G.q+G.i))) := by
    rw [r,r]
    field_simp
    ring
  rw [h,le_div_iff₀ (by positivity)]
  have hu : (1-(G.q+t G))*(1-(G.q+G.i)) ≤ (1-G.q)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [ht,G.ip]) (by linarith only [G.ip]) h₂.le
      (sub_nonneg.mpr G.q1.le)
  have := jp G
  have := sub_pos.mpr ht
  have hh := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*J G*(t G-G.i))
  linarith only [hh,mul_le_mul_of_nonneg_right (dt_price G) (sub_nonneg.mpr ht.le)]

theorem read (h : testSign G) : (1-3*G.i)*Z G < delta_i G := by
  have he := compare_all S (left (tp G) (small S h))
  have hh := dt_shift S
  have hs := mul_lt_mul_of_pos_right (z_low S h) (sub_pos.mpr (it G))
  unfold testSign threshold dt at h
  unfold delta_i
  linarith only [he,h,hh,hs]

theorem low_root (h : testSign G) : G.Y < ceiling G := by
  have he := read S h
  have hp : 0 < 1-3*G.i := by linarith only [small S h,it G]
  have ha := (mul_pos hp (zp G)).trans he
  rw [ceiling,lt_div_iff₀ (add_pos hp ha)]
  rw [Z,r,←mul_div_assoc,div_lt_iff₀ (sub_pos.mpr G.y1)] at he
  linarith only [he]

end
end SPR.N9.Low66
