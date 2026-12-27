import SPR.N8.Units33.Frame

/-!
# All strict order constraints in the new frame
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem id' : B.i < B.d := H.iv.trans H.vd
theorem ij : B.i < B.j := H.ix.trans H.xj
theorem iN : B.i < B.N := H.ij.trans H.jN
theorem ih : B.i < B.h := H.ix.trans H.xh
theorem il : B.i < B.l := H.ih.trans (H.hn.trans H.nl)
theorem in' : B.i < B.n := H.ix.trans H.xn

theorem W_pos {t : ℝ} (hi : t ≤ B.i) : 0 < B.W t :=
  div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (hi.trans_lt H.ih))
    (sub_pos.mpr (hi.trans_lt H.iY))) (sub_pos.mpr (hi.trans_lt H.il)))
    (sub_pos.mpr (hi.trans_lt H.iO)))
    (mul_pos (mul_pos (sub_pos.mpr (hi.trans_lt H.id')) (sub_pos.mpr (hi.trans_lt H.ij)))
      (sub_pos.mpr (hi.trans_lt H.iN)))

variable {u : ℝ} (p : Pivot B u)

include p

theorem pivot_pos : 0 < u := H.ξp.trans_le p.lower
theorem scale_pos : 0 < B.scale u := sub_pos.mpr (p.upper.trans H.ix)

theorem coord_mono : StrictMono (B.atCoord u) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _) (H.scale_pos p)

theorem coord_one : B.atCoord u B.x = 1 := div_self (H.scale_pos p).ne'

theorem coord_back (t : ℝ) : B.back u (B.atCoord u t) = t := by
  rw [Frame.back, Frame.atCoord, mul_div_cancel₀ _ (H.scale_pos p).ne', add_sub_cancel]

theorem back_one : B.back u 1 = B.x := by
  rw [← H.coord_one p, H.coord_back p]

theorem tail_order : Tail33.Order (B.tail u) := by
  have hx := H.scale_pos p
  have hm := H.coord_mono p
  exact ⟨(div_pos (H.pivot_pos p) hx).le, div_nonneg (sub_nonneg.mpr p.lower) hx.le,
    div_pos H.shift_pos hx, div_pos (sub_pos.mpr p.upper) hx, hm H.iA, hm H.Av, hm H.vd,
    (hm H.dx).trans_eq (H.coord_one p), (H.coord_one p).symm.trans_lt (hm H.xk),
    hm H.kh, hm H.hn, hm H.kY, hm H.Yg, hm H.gn, hm H.ny, hm H.yj, hm H.jp, hm H.pN,
    hm H.Nd, hm H.dq, hm H.ql, hm H.dO⟩

end Valid

end
end SPR.N8.Data33
