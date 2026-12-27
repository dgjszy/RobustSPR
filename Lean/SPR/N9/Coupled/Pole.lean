import SPR.N9.Coupled.Balance

/-!
# Move the last pole in exchange for the first, preserving two values
-/
namespace SPR.N9.Coupled
noncomputable section

open Polynomial Bands Ratio Shift

variable {r a u v p o : ℝ}

open Real Set

/-- The comparison is strict only at the third reading. -/
structure Move (r a u v p o : ℝ) where
  w : ℝ
  k : ℝ
  pw : p < w
  wo : w ≤ o
  gain : 1 ≤ k
  first : k*((u-a)*(u-w)) = (u-r)*(u-o)
  next : k*((v-a)*(v-w)) = (v-r)*(v-o)

theorem pole (ra : r < a) (au : a < u) (uv : u < v) (vp : v < p) (po : p < o)
    (h : step u v a - step u v r < step u v o - step u v p) :
    ∃ w ∈ Ioo p o, step u v a + step u v w = step u v r + step u v o := by
  have lt := step_left uv ra au
  have hc : ContinuousOn (step u v) (Icc p o) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.log
        (fun t ht => (sub_neg.mpr (vp.trans_le ht.1)).ne)
    · exact (continuous_const.sub continuous_id).continuousOn.log
        (fun t ht => (sub_neg.mpr ((uv.trans vp).trans_le ht.1)).ne)
  obtain ⟨w,hw,he⟩ := intermediate_value_Ioo po.le hc
    (show step u v r + step u v o - step u v a ∈ Ioo (step u v p) (step u v o) by
      constructor <;> linarith)
  exact ⟨w,hw,by linarith⟩

end
end SPR.N9.Coupled
