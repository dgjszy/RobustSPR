import SPR.N9.Coupled.Pair

/-!
# Recover two strict signs at an exact descending root
-/
namespace SPR.N9.Coupled
noncomputable section

open Polynomial Bands Ratio Shift

open Filter Set Topology
/-- Use the quotient at the zero. No choice of a uniform perturbation is needed. -/
theorem neighbors {P : ℝ[X]} {r a b : ℝ} (ra : r < a) (ab : a < b)
    (hz : P.eval a = 0) (hd : (derivative P).eval a < 0) :
    ∃ x ∈ Ioo r a, ∃ y ∈ Ioo a b, 0 < P.eval x ∧ P.eval y < 0 := by
  obtain ⟨Q,h⟩ := (dvd_iff_isRoot.mpr (show P.IsRoot a from hz))
  have hn : Q.eval a < 0 := by simpa [h,derivative_mul] using hd
  have he : ∀ᶠ t in 𝓝 a, Q.eval t < 0 :=
    Q.continuous.continuousAt.eventually (gt_mem_nhds hn)
  obtain ⟨x,hx,h₁,h₂⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Iio a))).and
    (((lt_mem_nhds ra).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio a)))).exists
  obtain ⟨y,hy,h₃,h₄⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi a))).and
    (((gt_mem_nhds ab).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi a)))).exists
  refine ⟨x,⟨h₁,h₂⟩,y,⟨h₄,h₃⟩,?_⟩
  rw [h,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C]
  exact ⟨mul_pos_of_neg_of_neg (sub_neg.mpr h₂) hx,mul_neg_of_pos_of_neg (sub_pos.mpr h₄) hy⟩

end
end SPR.N9.Coupled
