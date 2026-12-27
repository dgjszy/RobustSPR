import SPR.N9.FourthPair.Slope

/-!
# Two of the last factors pay for transporting the upper even reading
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

/-- Only the slope of the comparison quadratic enters this identity. -/
theorem debit :
    W G * Q.slope ≤ Q.weight * (G.δ + G.m * G.F * G.ψ ((1 + G.J) / 2)) := by
  let B : Shape G := ⟨G.j / 2,1,zero_lt_one⟩
  have hh : Q.slope < B.slope := by
    dsimp only [B,slope,Shape.slope]
    linarith only [Q.wj,Q.wz,Q.mp,Q.op]
  have he : B.σ = (1 + G.J) / 2 := by
    have hy := G.yp
    dsimp only [B,Shape.σ,Geometry.J]
    field_simp
    ring
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hh.le (Wp G).le).trans (B.charge.trans
    (le_mul_of_one_le_left
      (add_nonneg G.δp.le (mul_nonneg (mul_pos G.mp G.Fp).le (le_max_left _ _)))
      Q.phi1'.le))

variable (A : Q.Readings)

theorem touch_eq :
    (-A.F (-G.b)) * block G =
    -(od G (-G.b) * low G (-G.b)) * ((1 + G.b * Q.ζ) * (1 + G.b * Q.o)) := by
  have hh := A.touch
  rw [ev_node,tail] at hh
  linarith only [hh]

theorem upper_fee : W G * A.F 0 < Q.weight * G.V := by
  apply lt_of_mul_lt_mul_right _ (block_pos G).le
  have hs := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left A.node (Wp G)) (block_pos G)
  refine hs.trans_le ?_
  calc
    _ = W G * ((-A.F (-G.b)) * block G) * fee G / (1 + G.b * Q.ζ) := by ring
    _ = φ G * block G * rem G * (1 + G.b * Q.o) := by
      rw [Q.touch_eq A,← node_eq]
      have hb := G.bp
      have hz := Q.zp
      field_simp
    _ = Q.weight * rem G * block G := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rem_le G) (zero_lt_one.trans Q.phi1').le) (block_pos G).le

theorem upper_E :
    W G * A.E (-G.b) < Q.weight * (G.δ + G.V + G.m * G.F * G.ψ ((1 + G.J) / 2)) := by
  have h := mul_le_mul_of_nonneg_left A.rise (Wp G).le
  rw [Q.slope_identity A] at h
  linarith only [h,Q.upper_fee A,Q.debit]

end Tail

end
end SPR.N9.FourthPair

