import SPR.N9.Tail667.Even

/-!
# The normalized lower height with the last positive node removed
-/
namespace SPR.N9.LastSeven.Scalar
noncomputable section

open LastSeven.Face
variable {O A B U V S P X R T C J K D I : ℝ}

theorem simplify_height (ha : 0 < A) (ha' : A < 1) (hu : 0 < U)
    (hv : U < V) (hs : V < S) (ht : S < 1+U)
    (he : (3/7+3/4*S)*V*(1-A) < A*S*(1+V)) :
    (3/7+3/4*(1+U))*U*(1-A) < A*(1+U)^2 := by
  have hp := hu.trans hv
  have hq := hp.trans hs
  have hm : (3/7+3/4*S)*U*(1-A) < A*S*(1+U) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [mul_lt_mul_of_pos_right he hu,mul_pos (mul_pos ha hq) (sub_pos.mpr hv)]
  apply lt_of_mul_lt_mul_right _ hq.le
  linarith only [mul_lt_mul_of_pos_right hm (add_pos zero_lt_one hu),
    mul_pos (mul_pos hu (sub_pos.mpr ha')) (sub_pos.mpr ht)]

end
end SPR.N9.LastSeven.Scalar
