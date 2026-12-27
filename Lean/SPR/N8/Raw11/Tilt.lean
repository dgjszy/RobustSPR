import SPR.N8.Raw11.Pivot

/-!
# All the tilted - line assumptions follow on the physical branch
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

/-- The pivot is fixed at ξ. The comparison uses the original U on every
late point, including both possible choices of the inverted pair. -/
theorem tilt_data (h : First B) : Nonempty (Tail33.Tilt (B.tail B.ξ)) := by
  have p := H.pivot_ξ
  have hs := H.scale_pos p
  refine ⟨⟨H.tail_valid p, B.atCoord B.ξ B.c, B.atCoord B.ξ B.cross, B.M / B.scale B.ξ,
    div_pos (sub_pos.mpr (H.ξc h)) hs, H.coord_mono p (H.cs.trans H.cross_gt),
    H.coord_mono p H.cross_i, div_pos H.Mpos hs, fun _ ht => H.U_norm ht, H.beta_seven h,
    H.beta_gap, H.paid_half h, H.f_last, ?_⟩⟩
  have hp := H.pN.trans (H.Nd.trans H.dq)
  rcases H.unordered h with he|he
  · refine ⟨B.atCoord B.ξ B.p, (H.coord_mono p (H.ny.trans (H.yj.trans H.jp))).le,
      H.coord_mono p hp, ?_⟩
    rw [← H.tail_angle (H.Ax.trans H.xp'), ← H.tail_angle (H.Ax.trans H.xq)] at he
    exact he
  · refine ⟨B.atCoord B.ξ B.y, (H.coord_mono p H.ny).le,
      H.coord_mono p (H.yj.trans (H.jp.trans hp)), ?_⟩
    rw [← H.tail_angle (H.Ax.trans H.xy), ← H.tail_angle (H.Ax.trans H.xq)] at he
    exact he

end Valid

end
end SPR.N8.Data33
