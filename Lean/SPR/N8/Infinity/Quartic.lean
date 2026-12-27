import SPR.N8.Infinity.AxisSigns

/-!
# Root windows for a negative-leading quartic

The lower and upper true endpoints have the same signs at the two
ends of the ray. Four disjoint windows exhaust their degree. Factoring
also recovers strict signs throughout the two positive intervals.
-/

namespace SPR.N8.Infinity

open Polynomial Filter Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- Common endpoint conditions, allowing a true root at zero. -/
structure Ends (P : ℝ[X]) : Prop where
  degree : P.natDegree ≤ 4
  start : P.eval 0 ≤ 0
  top : P.coeff 4 < 0

variable {K : Box 8} {P : ℝ[X]} {a b c f s z : ℝ}

/-- The second endpoint retains its own scale, including after reversal. -/
theorem ends (hs : K.Stable) (d u : Bool) : Ends (T K d u) := by
  cases d
  · change Ends (X * oddEnd K u)
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le
      (end_degree K u).2), by simp, ?_⟩
    rw [show 4 = 3+1 by rfl, coeff_X_mul]
    exact oddEnd_top hs u
  · change Ends (-((evenEnd K (!u)).reflect 4))
    constructor
    · rw [natDegree_neg]
      exact natDegree_reflect_le.trans (max_le le_rfl (end_degree K _).1)
    · rw [← coeff_zero_eq_eval_zero,coeff_neg,coeff_reflect,revAt_le (Nat.zero_le _),
        Nat.sub_zero,evenEnd_top]
      norm_num
    · rw [coeff_neg,coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
      exact neg_neg_of_pos (evenEnd_at_zero_pos hs _)

namespace Ends

theorem leading (h : Ends P) : P.leadingCoeff < 0 := by
  rw [leadingCoeff,h.degree.antisymm (le_natDegree_of_ne_zero h.top.ne)]
  exact h.top

theorem tail (h : Ends P) (z : ℝ) : ∃ w, z < w ∧ P.eval w < 0 := by
  have hn : P ≠ 0 := by
    have hh := h.top
    intro he
    simp [he] at hh
  have hp : 0 < (-P).degree := by
    rw [degree_eq_natDegree (neg_ne_zero.mpr hn),natDegree_neg,
      h.degree.antisymm (le_natDegree_of_ne_zero h.top.ne)]
    norm_num
  have hl : 0 ≤ (-P).leadingCoeff := by
    rw [leadingCoeff_neg]
    exact neg_nonneg.mpr h.leading.le
  obtain ⟨w,hw,hv⟩ := ((eventually_gt_atTop z).and
    (((-P).tendsto_atTop_of_leadingCoeff_nonneg hp hl).eventually_gt_atTop 0)).exists
  rw [eval_neg,neg_pos] at hv
  exact ⟨w,hw,hv⟩

/-- The middle two windows may abut at the same negative reading. -/
theorem split (h : Ends P) (ha : 0 < a) (hab : a ≤ b) (hbc : b < c)
    (hcf : c ≤ f) (hfs : f < s) (hsz : s ≤ z)
    (pa : 0 < P.eval a) (pb : 0 < P.eval b) (nc : P.eval c < 0)
    (nf : P.eval f < 0) (ps : 0 < P.eval s) (pz : 0 < P.eval z) :
    ∃ l A R C : ℝ, l ∈ Ico 0 a ∧ A ∈ Ioo b c ∧ R ∈ Ioo f s ∧ z < C ∧
      Middle.Four P l A R C := by
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc ha.le P.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (P.eval 0) (P.eval a) from ⟨h.start,pa.le⟩)
  have hla := lt_of_le_of_ne hl.2 (by intro he; rw [he] at el; exact pa.ne' el)
  obtain ⟨A,hA,eA⟩ := exists_root_between hbc (mul_neg_of_pos_of_neg pb nc)
  obtain ⟨R,hR,eR⟩ := exists_root_between hfs (mul_neg_of_neg_of_pos nf ps)
  obtain ⟨w,hw,nw⟩ := h.tail z
  obtain ⟨C,hC,eC⟩ := exists_root_between hw (mul_neg_of_pos_of_neg pz nw)
  exact ⟨l,A,R,C,⟨hl.1,hla⟩,hA,hR,hC.1,h.degree,
    (hla.trans_le hab).trans hA.1,(hA.2.trans_le hcf).trans hR.1,
    (hR.2.trans_le hsz).trans hC.1,el,eA,eR,eC⟩

/-- Strict sign on the two positive components determined by the four roots. -/
theorem positive (h : Ends P) {l A R C x : ℝ} (hf : Middle.Four P l A R C)
    (hx : x ∈ Ioo l A ∨ x ∈ Ioo R C) : 0 < P.eval x := by
  have hn : P ≠ 0 := by
    have hh := h.top
    intro he
    simp [he] at hh
  rw [hf.factor hn]
  rcases hx with ⟨hl,ha⟩ | ⟨hr,hc⟩
  · exact mul_pos (mul_pos (mul_pos (mul_pos_of_neg_of_neg h.leading (sub_neg.mpr hl))
      (sub_pos.mpr ha)) (sub_pos.mpr (ha.trans hf.sh)))
      (sub_pos.mpr ((ha.trans hf.sh).trans hf.hk))
  · have ha := hf.sh.trans hr
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg h.leading (sub_neg.mpr (hf.rs.trans ha))) (sub_neg.mpr ha))
      (sub_neg.mpr hr)) (sub_pos.mpr hc)

end Ends

end
end SPR.N8.Infinity
