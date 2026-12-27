import SPR.N9.Terminal.Paired

/-!
# Two factors on the far side of a closed span
-/
namespace SPR.N9.LongPair
noncomputable section

namespace Chart

open SecPair PairWidth

open Terminal
theorem far_pair (P : Span) {a b : ℝ} (ha : P.q < a) (hab : a < b) :
    Paired (-P.shift a) (-P.shift b) := by
  have hb := ha.trans hab
  have hn := (P.finalFactor hb).pos
  refine ⟨fun i => (hn i).ne',(-P.shift a)*(-P.shift b)⁻¹,?_,?_⟩
  · constructor
    · intro i
      rw [val_mul,val_inv]
      exact mul_pos ((P.finalFactor ha).pos i) (inv_pos.mpr (hn i))
    · rw [val_mul,val_mul,val_inv,val_inv,← div_eq_mul_inv,← div_eq_mul_inv,
        div_le_div_iff₀ (hn _) (hn _)]
      simp only [val_neg,Span.val_shift,Span.high,Span.low]
      linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr P.lt)]
    · intro i
      have hp := hn i
      rw [dot_mul,dot_inv,dot_neg,dot_neg,Span.dot_shift,Span.dot_shift,val_inv]
      field_simp
      simp only [val_neg,Span.val_shift]
      linarith only [hab]
  · rw [mul_right_comm,mul_assoc,cancel (fun i => (hn i).ne'),mul_one]

end Chart

end
end SPR.N9.LongPair
