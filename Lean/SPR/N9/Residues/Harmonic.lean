import Mathlib.Tactic

/-!
# Two shifted reciprocals control the sum of the two free roots
-/
namespace SPR.N9.Residues
noncomputable section

theorem reciprocal_sum {x y e : ℝ} (hp : 0 < e) (hx : e < x) (hy : e < y) :
    1 / x + 1 / y < 1 / e + 1 / (x + y - e) := by
  have := hp.trans hx
  have := hp.trans hy
  have hxy : 0 < x + y - e := by linarith
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
    (add_pos (hp.trans hx) (hp.trans hy))]

theorem pair_bound {x y e t a : ℝ} (ht : t < e) (hx : e < x) (hy : e < y)
    (ha : 0 < a) (h : 2 / (e - t) + a < 1 / (x - t) + 2 / (y - t)) :
    x + y < e + (t + 1 / a) := by
  have he := sub_pos.mpr ht
  have hx' := sub_lt_sub_right hx t
  have hy' := sub_lt_sub_right hy t
  have hd : a < 1 / (x - t + (y - t) - (e - t)) := by
    rw [show 2 / (e - t) = 1 / (e - t) + 1 / (e - t) by ring,
      show 2 / (y - t) = 1 / (y - t) + 1 / (y - t) by ring] at h
    linarith only [h,reciprocal_sum he hx' hy',one_div_lt_one_div_of_lt he hy']
  have hp : 0 < x - t + (y - t) - (e - t) := by linarith only [hx',hy',he]
  have hv := (lt_div_iff₀ hp).mp hd
  have hu := (lt_div_iff₀ ha).mpr (show (x - t + (y - t) - (e - t)) * a < 1 by rwa [mul_comm])
  linarith only [hu]

end
end SPR.N9.Residues
