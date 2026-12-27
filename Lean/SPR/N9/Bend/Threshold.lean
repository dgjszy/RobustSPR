import SPR.N9.Bend.Product

/-!
# The two-thirds bound with the second contact still in region one
-/

namespace SPR.N9.Bend

noncomputable section


open SplitGain Normal

namespace Pair

variable (P : Pair)


theorem small :
    P.A P.L.s * P.A P.L.π < P.A P.L.c := by
  have hm {x y u v : ℝ} (h : 0 < x ∧ x < y) (k : 0 < u ∧ u < v) :
      0 < x * u ∧ x * u < y * v :=
    ⟨mul_pos h.1 k.1,mul_lt_mul h.2 k.2.le k.1 (h.1.trans h.2).le⟩
  have hn : 0 < -P.A P.L.η := neg_pos.mpr
    (div_neg_of_neg_of_pos (sub_neg.mpr P.ηb) (sub_pos.mpr P.L.aη))
  have h := hm (hm (hm (hm (hm ⟨P.zero_pos,P.zero_lt⟩
      ⟨P.pos P.bd,P.inc P.L.ad P.L.dh⟩)
      ⟨P.pos P.bj,P.inc P.L.aj P.L.jl⟩)
      ⟨P.pos P.bB,P.inc (P.ab.trans P.bB) P.Bγ⟩)
      ⟨P.pos P.bL₃,P.inc (P.ab.trans P.bL₃) P.L₃δ⟩)
      ⟨hn,neg_lt_neg (P.inc P.L.aρ P.L.ρη)⟩
  have hz : P.A P.L.z * P.A P.L.o < 1 :=
    (mul_lt_mul (P.cap P.bz) (P.cap P.bo).le (P.pos P.bo) zero_le_one).trans_eq (one_mul _)
  apply lt_of_mul_lt_mul_right _ (h.1.trans h.2).le
  rw [P.product]
  exact (mul_lt_of_lt_one_right (mul_pos (P.pos P.bc) h.1) hz).trans
    (mul_lt_mul_of_pos_left h.2 (P.pos P.bc))

theorem gap :
    (P.L.s - P.L.c) * (P.L.π - P.L.c) < (P.L.c - P.L.a) ^ 2 := by
  have ht := P.small
  rw [A,A,A,div_mul_div_comm,div_lt_div_iff₀
    (mul_pos (sub_pos.mpr P.L.as) (sub_pos.mpr P.L.aπ)) (sub_pos.mpr P.L.ac)] at ht
  have hp := sub_pos.mpr P.ab
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [ht,mul_pos (sq_pos_of_pos hp) (sub_pos.mpr P.L.ac)]

theorem threshold : 2 < P.L.a := by
  by_contra! ha
  have hd := P.L.D₀p ha
  have hb := P.L.βp
  have hx := mul_pos (sub_pos.mpr P.L.cs) hb
  have he := mul_lt_mul P.L.short (P.L.lower ha).le (P.L.J₀p ha) hx.le
  have hf := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_right P.L.ξπ P.L.c) hb) hd
  have hg := mul_lt_mul P.L.width P.L.width.le
    (mul_pos (sub_pos.mpr P.L.ac) hb) P.L.Υp.le
  linarith only [(P.L.static ha).1,he,mul_lt_mul_of_pos_left hf hx,
    mul_lt_mul_of_pos_right hg hd,mul_lt_mul_of_pos_right P.gap (mul_pos (pow_pos hb 2) hd)]

theorem two_thirds : 2 * P.L.u < 3 * P.L.a := by
  linarith only [P.threshold,show P.L.u = P.L.a + 1 from P.L.stepEq]

end Pair

end
end SPR.N9.Bend

