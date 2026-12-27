import SPR.N8.Estimate12.Extend

/-!
# The scalar price conditions follow from the same two contacts
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem amount :
    R.τ * (R.h - R.v) + R.base.U * R.n / (R.n - 1) * (1 - R.base.s) * (R.h - 1) <
      R.price * R.h * R.cover := by
  rw [show R.base.U * R.n / (R.n - 1) * (1 - R.base.s) * (R.h - 1) = R.base.U * R.segment 1 by
    rw [Frame.segment, one_mul];ring]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.vx).le
  exact lt_trans (by linarith only [H.balance, mul_lt_mul_of_pos_left H.decrease H.weight_pos])
    H.combined

/-- The lower price comparison uses the two exact readings and the two
slope restrictions at the same points. -/
theorem return_valid : Return12.Valid R.base :=
  ⟨H.ξp, H.ξi, H.iv, H.v1, H.h1, H.hn, H.nδ, H.δq, H.first, H.second, H.broad,
    H.basic, H.position, H.amount⟩

end Valid

end
end SPR.N8.Estimate12
