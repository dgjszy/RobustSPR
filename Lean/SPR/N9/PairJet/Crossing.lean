import SPR.N9.PairJet.Weighting

/-!
# Signs and concavity before any width coefficient is used
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

theorem f_sign : Crosses P.fcn := by
  have h (b : Bool) : val P.fcn b = (P.node b-P.δ)*(P.node b-P.γ)*
      (P.node b-P.Y)⁻¹*(P.node b-P.i)⁻¹ := rfl
  constructor
  · rw [h,Span.low]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr P.pδ) (sub_pos.mpr P.γp)) (inv_pos.mpr (sub_pos.mpr P.Yp)))
      (inv_pos.mpr (sub_pos.mpr P.ip))).le
  · rw [h,Span.high]
    exact (mul_pos (mul_pos (mul_pos (sub_pos.mpr P.δq)
      (sub_pos.mpr (P.γp.trans P.lt))) (inv_pos.mpr (sub_pos.mpr (P.Yp.trans P.lt))))
      (inv_pos.mpr (sub_pos.mpr (P.ip.trans P.lt)))).le

theorem N_sign : Crosses (P.shift P.N) :=
  ⟨(sub_neg.mpr P.pN).le,(sub_pos.mpr P.Nq).le⟩

theorem down_main {A k : ℝ} (h : P.Remote A k) :
    ∃ B, Down B ∧ P.tilt A k * P.main = B * P.shift P.N :=
  ⟨_,(h.down.mul (P.pole P.Yp)).mul (P.pole P.ip),by unfold main; ring⟩

theorem down_extra {A k : ℝ} (h : P.Remote A k) :
    ∃ B, Down B ∧ P.tilt A k * P.extra = B * P.shift P.N := by
  obtain ⟨B,hb,he⟩ := P.down_main h
  exact ⟨_,hb.mul (P.pole P.ip),by rw [extra,← mul_assoc,he]; ring⟩

theorem down_last {A k : ℝ} (h : P.Remote A k) :
    ∃ B, Down B ∧ P.tilt A k * P.last = B * P.shift P.N := by
  obtain ⟨B,hb,he⟩ := P.down_extra h
  exact ⟨_,hb.mul (P.pole P.αp),by rw [last,← mul_assoc,he]; ring⟩

theorem weighted {B G : Jet} (b : Bool) (h : Down B)
    (g : ∃ J, Down J ∧ G = J * P.shift P.N) :
    P.dd b (B*G) ≤ val B b * P.dd b G ∧ P.dd b G ≤ 0 := by
  obtain ⟨J,hj,rfl⟩ := g
  refine ⟨h.bound _ _ (hj.scaled P.N_sign),?_⟩
  simpa using hj.bound P.toSpan b P.N_sign

end Stage

end
end SPR.N9.PairJet
