import SPR.N9.PairWidth.Determinant

/-!
# A common obstruction for a terminal double pair
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

namespace Package
variable (T : Package)

theorem signs : val T.det false < 0 ∧ 0 < val T.det true := by
  let R := T.P.shift T.ρ * T.P.shift T.π * T.P.shift T.P.γ * jet T.P.toSpan T.D
  let S := T.P.X^T.s * T.P.shift T.ξ * T.P.shift T.K * T.P.tilt T.A T.k *
    jet T.P.toSpan T.E
  have he : T.det = R*T.P.shift T.P.δ + S*T.P.shift T.P.N := by
    unfold det R S evenPart oddPart
    ring
  have hr (b : Bool) : 0 < val R b := by
    simp only [R,val_mul,(reads T.P.toSpan b T.D).1]
    exact mul_pos (mul_pos (mul_pos (T.P.away (T.ρK.trans T.Kp) b) (T.P.away T.πp b))
      (T.P.away T.P.γp b)) (T.oddPos _ (T.hp.trans_le (T.P.lower b)))
  have hs (b : Bool) : 0 ≤ val S b := by
    have hp := T.hp.trans_le (T.P.lower b)
    simp only [S,val_mul,SecPair.val_pow,(reads T.P.toSpan b T.E).1]
    exact mul_nonneg (mul_pos (mul_pos (mul_pos (pow_pos hp _)
      (T.P.away (T.ξπ.trans T.πp) b)) (T.P.away T.Kp b))
      (T.remote.down.pos b)).le (T.even.eval hp.le)
  rw [he]
  simp only [val_add,val_mul,Span.val_shift,Span.low,Span.high]
  exact ⟨add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (hr _) (sub_neg.mpr T.P.pδ))
    (mul_nonpos_of_nonneg_of_nonpos (hs _) (sub_neg.mpr T.P.pN).le),
    add_pos_of_pos_of_nonneg (mul_pos (hr _) (sub_pos.mpr T.P.δq))
      (mul_nonneg (hs _) (sub_pos.mpr T.P.Nq).le)⟩

/-- The input polynomial equality retains both original derivatives. -/
theorem impossible {R Z C : Jet} {a r s : ℝ}
    (hr : ∀ b, val R b ≠ 0)
    (hc : Down C) (hs : val C true < val C false) (cancel : C*R = Z*T.Q)
    (eq : T.P.shift T.P.δ * Z * T.det = const a*(T.P.shift r*T.P.shift s)*R) :
    False := by
  obtain ⟨U,hu,ht⟩ := T.obtain_test
  obtain ⟨hl,hq⟩ := T.signs
  rw [← hu,val_mul] at hl hq
  have hl' := neg_of_mul_neg_right hl (T.Qpos _).le
  have hq' := pos_of_mul_pos_right hq (T.Qpos _).le
  apply T.P.obstruct hc hs hl' hq' ht T.P.pδ T.P.δq (a := a) (r := r) (s := s)
  apply SecPair.remove hr
  calc
    _ = T.P.shift T.P.δ*(C*R)*U := by ring
    _ = _ := by rw [cancel,← mul_assoc,mul_assoc,hu,eq]

end Package

end
end SPR.N9.PairWidth
