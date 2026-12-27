import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Coordinates

/-!
# Early reductions by the root ratio and the chord
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem byPair (h : Fits A b) : Hi b.byPair A.q := by
  have hl : Lo (2 * (unit - b.Q)) (2 * (1 - A.q)) := by
    simpa using (Lo.compl h.Q A.q1.le).times 2
  have ht : Lo (2 * unit) 2 := by simpa using Lo.one.times 2
  exact Hi.one.ratio (ht.add ((hl.mul h.lowA).div h.C A.cp)) A.qp.le A.q1.le A.qsharp.le

theorem byArc (h : Fits A b) : Hi b.byArc A.q := by
  have hl : Lo (b.g - unit) A.o := h.g.sub Hi.one A.g1.le
  have hd := h.g.sqrt.add (h.arc.mul (hl.add h.arc)).sqrt
  have hu := Hi.compl h.arc A.arc_one.le
  have hp := A.gp
  have he := A.op
  have ha := A.arc_pos
  have ht : 0 < (1 - A.arc) / (√A.g + √(A.arc * (A.o + A.arc))) :=
    div_pos (sub_pos.mpr A.arc_one) (by positivity)
  have hx := (Real.sqrt_lt_sqrt A.qp.le A.arc_cap).trans_eq (Real.sqrt_sq ht.le)
  have hh := hu.ratio hd (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt A.q1.le).trans_eq Real.sqrt_one) hx.le
  exact hh.square.to A.qp.le (Real.sq_sqrt A.qp.le).ge

theorem gone (b : Cell) : 1 ≤ val b.g :=
  vone.ge.trans (vle.mpr (Nat.le_add_right _ _))

theorem far (h : Fits A b) : Hi b.far A.arc := by
  have he := A.far (gone b) h.g.le (nn b.q) h.q.le
  have hu := (mul_le_mul h.g.le h.q.le (nn b.q) A.gp.le).trans
    (A.gqb.trans (A.bc.trans A.c1)).le
  have hh := (Real.sqrt_le_sqrt hu).trans_eq Real.sqrt_one
  have hv := Hi.compl ((Lo.self b.g).mul (Lo.self b.q)).sqrt hh
  have hd := Lo.compl (Hi.self b.q) (h.q.le.trans A.q1.le)
  exact (hv.square.div hd (Nat.sub_pos_of_lt (h.q.lt_one A.q1))).to A.arc_pos.le he.le

theorem early (h : Fits A b) : Fits A b.early := by
  have hu : A.σ ≤ A.arc / A.ε :=
    (mul_div_cancel_right₀ A.σ A.εp.ne').ge
  have hl : 1 - A.arc / A.σ ≤ A.e := by
    rw [Profile.arc, mul_div_cancel_left₀ _ A.σp.ne', Profile.ε, sub_sub_cancel]
  exact { h with
    Q := (h.Q.best h.byPair).best h.byArc
    S := h.S.best (h.far.ratio h.gap A.σp.le A.σ1.le hu)
    e := h.e.best (h.far.discount h.s A.ep.le hl) }

end Fits

end
end SPR.N8.Bounds566
