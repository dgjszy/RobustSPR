import SPR.N9.Delayed.Distance

/-!
# Pay one numerator factor with two earlier poles
-/
namespace SPR.N9.Delayed
noncomputable section

open SecPair Terminal

theorem two_poles (P : Span) {b w ξ : ℝ}
    (hb : b < w) (hw : w < ξ) (hp : ξ-b < P.p-ξ) :
    Paired (P.shift ξ) (P.shift b*P.shift w) := by
  have hξ : ξ < P.p := sub_pos.mp ((sub_pos.mpr (hb.trans hw)).trans hp)
  have h₁ := hw.trans hξ
  have h₂ := hb.trans h₁
  have bound (i j : Bool) : (ξ-b)*(ξ-w) ≤ (P.node i-ξ)*(P.node j-ξ) :=
    mul_le_mul (hp.le.trans (sub_le_sub_right (P.lower i) ξ))
      ((sub_le_sub_left hb.le ξ).trans (hp.le.trans (sub_le_sub_right (P.lower j) ξ)))
      (sub_nonneg.mpr hw.le) (sub_nonneg.mpr (hξ.le.trans (P.lower i)))
  have ht (i : Bool) := mul_pos (P.away h₂ i) (P.away h₁ i)
  refine ⟨fun i => (ht i).ne',P.shift ξ * (P.shift b*P.shift w)⁻¹,?_,?_⟩
  · constructor
    · exact fun i => mul_pos (P.away hξ i) (inv_pos.mpr (ht i))
    · simp only [val_mul,val_inv,← div_eq_mul_inv]
      rw [div_le_div_iff₀ (ht true) (ht false)]
      have hc := mul_le_mul_of_nonneg_left (bound false true) (sub_nonneg.mpr P.lt.le)
      simp only [Span.val_shift,Span.high,Span.low] at hc ⊢
      linarith only [hc]
    · intro i
      have ha := P.away h₁ i
      have hc := P.away h₂ i
      rw [dot_mul,dot_inv,dot_mul,Span.dot_shift,Span.dot_shift,Span.dot_shift,val_inv,val_mul]
      field_simp
      simp only [Span.val_shift]
      linarith only [bound i i]
  · rw [mul_right_comm,mul_assoc,SecPair.cancel (F := P.shift b * P.shift w)
      (fun i => (ht i).ne'),mul_one]

end
end SPR.N9.Delayed
