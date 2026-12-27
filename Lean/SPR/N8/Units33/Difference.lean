import SPR.N8.Units33.Read

/-!
# A divided difference of the early factor in physical coordinates
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

variable {u : ℝ} (p : Pivot B u)

include p


theorem back_pos {t : ℝ} (ht : 0 < t) : u < B.back u t :=
  lt_add_of_pos_right _ (mul_pos (H.scale_pos p) ht)

theorem back_mono : StrictMono (B.back u) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (H.scale_pos p)) _

theorem U_difference (hu : B.s < u) {t : ℝ} (ht : 0 < t) :
    B.U (B.back u t) - B.U u =
    B.scale u * t / (B.back u t - B.c) *
      (1 - B.U u + (B.ξ - B.r) * (B.s - B.ξ) / ((u - B.ξ) * (B.back u t - B.ξ))) := by
  have hc := sub_pos.mpr (H.cs.trans hu)
  have hx := sub_pos.mpr (H.xs.trans hu)
  have hv := sub_pos.mpr ((H.cs.trans hu).trans (H.back_pos p ht))
  have hy := sub_pos.mpr ((H.xs.trans hu).trans (H.back_pos p ht))
  unfold Frame.U
  field_simp
  rw [show B.scale u * t = B.back u t - u by rw [Frame.back, add_sub_cancel_left]]
  ring

theorem rate_eq (hu : B.s < u) {t : ℝ} (ht : 0 < t) :
    (t + (B.tail u).τ) * (B.tail u).rate t =
      (1 + (B.tail u).τ / t) * (B.U u / (B.tail u).β - 1) +
      (1 + B.c / (B.back u t - B.c)) *
        (1 - B.U u + (B.ξ - B.r) * (B.s - B.ξ) / ((u - B.ξ) * (B.back u t - B.ξ))) /
          (B.tail u).β := by
  have hs := H.scale_pos p
  have hb := (H.tail_bounds p).βp
  have hc := sub_pos.mpr ((H.cs.trans hu).trans (H.back_pos p ht))
  rw [Tail33.Frame.rate, Tail33.Frame.χ,
    show (B.tail u).U t = B.U (B.back u t) from rfl,
    sub_eq_iff_eq_add.mp (H.U_difference p hu ht)]
  have he : (t + (B.tail u).τ) * B.scale u = B.back u t := by
    change (t + u / B.scale u) * B.scale u = u + B.scale u * t
    field_simp
    ring
  generalize 1 - B.U u + (B.ξ - B.r) * (B.s - B.ξ) / ((u - B.ξ) * (B.back u t - B.ξ)) = a
  field_simp
  linarith only [congrArg (fun x => a * t * x) he]

end Valid

end
end SPR.N8.Data33
