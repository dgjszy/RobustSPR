import Mathlib.Tactic

/-!
# The two outer factors of a quartic after cancelling two inner ones
-/
namespace SPR.N9.Residues
noncomputable section

def edge (a b t : ℝ) := (t - b) / (t - a)
variable {a b t u v z o q : ℝ}

theorem edge_pos (h : a < b) (ht : b < t) : 0 < edge a b t :=
  div_pos (sub_pos.mpr ht) (sub_pos.mpr (h.trans ht))

theorem edge_lt (h : a < b) (ht : b < t) : edge a b t < 1 :=
  (div_lt_one (sub_pos.mpr (h.trans ht))).mpr (sub_lt_sub_left h _)

theorem edge_mono (h : a < b) (ht : b < t) (hu : t < u) : edge a b t < edge a b u := by
  unfold edge
  rw [div_lt_div_iff₀ (sub_pos.mpr (h.trans ht)) (sub_pos.mpr ((h.trans ht).trans hu))]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hu)]

/-- For a true lower endpoint with roots u,v,z,o and an upper root t between z
and q, a reflected width comparison yields this reciprocal gap. -/
theorem outer_gap (hu : 0 < u) (hv : u < v) (hz : v < z) (ht : z < t) (hq : t < q)
    (h : edge 0 u q * edge 0 v q * (edge 0 z q * (-edge 0 o q)) ≤
      edge 0 u t * edge 0 v t * (edge 0 z t * (-edge 0 o t)))
    (ho : q < o) : 1 / q - 1 / o < 1 / z - 1 / t := by
  have hp := hu.trans hv
  have hzp := hp.trans hz
  have htp := hzp.trans ht
  have hqp := htp.trans hq
  have hop := hqp.trans ho
  have hq' := edge_pos hzp (ht.trans hq)
  have hn : 0 < -edge 0 o q := by
    unfold edge
    rw [sub_zero]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr ho) hqp)
  have hu' := hv.trans (hz.trans ht)
  have hv' := hz.trans ht
  have hi := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (edge_mono hp hv' hq)
    (edge_pos hu hu')) (mul_pos hq' hn)
  have hj := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (edge_mono hu hu' hq)
    (edge_pos hp (hv'.trans hq))) (mul_pos hq' hn)
  have hs := lt_of_mul_lt_mul_left ((hi.trans hj).trans_le h)
    (mul_pos (edge_pos hu hu') (edge_pos hp hv')).le
  unfold edge at hs
  simp only [sub_zero] at hs
  field_simp at hs ⊢
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hq).le
  linarith only [hs]

end
end SPR.N9.Residues
