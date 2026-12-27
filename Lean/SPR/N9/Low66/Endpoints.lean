import SPR.N9.Low66.Secant

/-!
# One height estimate from two elementary rational comparisons
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

structure Test (s k b a : ℝ) : Prop where
  kp : 0 < k
  bp : 0 < b
  ap : 0 ≤ a
  short : 10*s < 7
  shape : 2*(a+b) ≤ 5+2*k
  low : 5/2-k*(5*(7-5*s)/(14+25*s)) ≤ a
  high : 5/2-k*(5/9) ≤ a+b*((7-10*s)/(7+4*s))

theorem at_cut {s k b a : ℝ} (ht : 0 < s) (h : Test s k b a) :
    5/2-k*edge (1/2) ≤ a+b*(cut s/(1+cut s)) := by
  have he : cut s/(1+cut s) = (7-10*s)/(7+4*s) := by
    have hx : 0 < cut s := div_pos (sub_pos.mpr h.short) (by positivity)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold cut
    field_simp
    ring
  rw [he,show edge (1/2)=5/9 by norm_num [edge]]
  exact h.high

theorem at_origin {s k b a : ℝ} (ht : 0 < s) (h : Test s k b a) :
    0 ≤ charge s k b a 0 := by
  rw [clear ht le_rfl,zero_div,mul_zero,add_zero,add_zero]
  have he : edge (s*(5/7)) = 5*(7-5*s)/(14+25*s) := by
    unfold edge
    field_simp
    ring
  rw [he]
  exact h.low

include S in
theorem compare_all {k b a : ℝ} (h : Test (t G) k b a) :
    C G-k*Z G ≤ a+b*time G := by
  have hp := tp G
  have hc := sub_pos.mpr h.short
  have hu : 0 < cut (t G) := div_pos hc (by positivity)
  apply peak S h.kp (add_nonneg h.ap (mul_pos h.bp (time_pos G)).le)
  rcases le_total G.V (cut (t G)) with hv|hv
  · have hh := at_cut hp h
    rw [← cutoff hp] at hh
    have he := concave hp G.vp hv h.shape (at_origin hp h) ((clear hp hu.le).mpr hh)
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (edge_mono (dp G) (dl S).le) h.kp.le) _) ((clear hp G.vp.le).mp he)
  · have hh : cut (t G)/(1+cut (t G)) ≤ time G := by
      rw [time,div_le_div_iff₀ (by positivity) (add_pos one_pos G.vp)]
      linarith only [hv]
    linarith only [at_cut hp h,mul_le_mul_of_nonneg_left hh h.bp.le,
      mul_le_mul_of_nonneg_left (edge_mono (dp G) (half S).le) h.kp.le]

end
end SPR.N9.Low66
