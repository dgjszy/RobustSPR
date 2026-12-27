import SPR.N9.Transport.Signs
import SPR.N9.Origin.Translate

/-!
# Read an original weak numerator on all shifted rows with the height from the new reference
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

variable {a f : ℝ[X]} {c : ℝ}

/-- At a translated node, independent ranges preserve the weak inequality
when the coefficient between the two products is kept at the old frequency. -/
theorem old_read (h : Reference K b) (hc : 0 ≤ c) (ha : trapped K c a)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (evenAxis b).eval (t+c) * (evenAxis a).eval t +
      (t+c)*(oddAxis b).eval (t+c) * (oddAxis a).eval t := by
  have low (e : Bool) (v : ℝ) : ∃ u : Bool,
      v * (edge K e u).eval (t+c) ≤ v * (axial e a).eval t := by
    rcases le_total 0 v with hv|hv
    · exact ⟨false,mul_le_mul_of_nonneg_left (ha e t ht).1 hv⟩
    exact ⟨true,mul_le_mul_of_nonpos_left (ha e t ht).2 hv⟩
  obtain ⟨u,hu⟩ := low false ((evenAxis b).eval (t+c))
  obtain ⟨v,hv⟩ := low true ((t+c)*(oddAxis b).eval (t+c))
  have hm := corner_mem K u v
  have he := pairing_nonneg (h.stable _ hm) (h.weak _ hm) (Real.sqrt (t+c))
  rw [pairing_axes,Real.sq_sqrt (add_nonneg ht hc),corner_even,corner_odd] at he
  exact he.trans (add_le_add hu hv)

theorem old_pos {J : Box 9} (h : Reference J f) (hb : 0 < b.coeff 0) (hc : 0 < c) :
    0 < (cross f b (-c)).eval (-c) := by
  have he : 0 < (evenAxis b).eval 0 := by
    simpa only [← coeff_zero_eq_eval_zero,coeff_evenAxis,pow_zero,one_mul] using hb
  rw [cross,eval_sub,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_sub,
    eval_mul,eval_X,eval_mul,taylor_eval,neg_neg,neg_add_cancel,neg_mul,neg_neg]
  exact mul_pos hc (mul_pos (odd_positive h hc.le) he)

theorem old_zero (b : ℝ[X]) (c : ℝ) (hf : f.coeff 0 = 0) :
    (cross f b (-c)).eval 0 = 0 := by
  have hh : (evenAxis f).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_evenAxis,hf,mul_zero]
  simp [cross,hh]

theorem cross_top (hf : f.natDegree ≤ 9) (hb : b.natDegree ≤ 9) (c : ℝ) :
    (cross f b c).coeff 9 = f.coeff 8 * b.coeff 9 - f.coeff 9 * b.coeff 8 := by
  have hv : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le hb
  have hu : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hb
  have h₁ : (evenAxis f).natDegree ≤ 4 := evenAxis_degree_le hf
  have h₂ : (oddAxis f).natDegree ≤ 4 := oddAxis_degree_le hf
  have h₃ := (natDegree_taylor _ (-c)).trans_le hv
  have h₄ := (natDegree_taylor _ (-c)).trans_le hu
  have hl : (C c * (evenAxis f * taylor (-c) (oddAxis b))).natDegree < 9 :=
    (natDegree_C_mul_le ..).trans_lt ((natDegree_mul_le ..).trans_lt
      ((Nat.add_le_add h₁ h₃).trans_lt (by decide)))
  rw [cross,sub_mul,coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt hl,sub_zero,
    show 9 = 4+4+1 by decide,coeff_X_mul,coeff_X_mul,
    coeff_mul_add_eq_of_natDegree_le h₁ h₃,coeff_mul_add_eq_of_natDegree_le h₂ h₄,
    Origin.moved_top hv,Origin.moved_top hu,coeff_evenAxis,coeff_oddAxis,coeff_evenAxis,
    coeff_oddAxis]
  norm_num

end
end SPR.N9.Transport

