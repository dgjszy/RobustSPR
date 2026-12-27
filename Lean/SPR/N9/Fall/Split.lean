import SPR.N9.Fall.Dual
import SPR.N9.Normal.Products

/-!
# At least one direction must supply a decrease at the middle pair
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def evenScale := (F.D.P false).coeff 4 * (F.D.A false false).coeff 4
def oddScale := (F.D.P true).coeff 4 * (F.D.A true false).coeff 4
def weight := F.evenScale / (F.oddScale * F.rate)

theorem even_pos : 0 < F.evenScale := mul_pos (F.valid.lead _) (F.valid.top _ _)
theorem odd_pos : 0 < F.oddScale := mul_pos (F.valid.lead _) (F.valid.top _ _)
theorem weight_pos : 0 < F.weight := div_pos F.even_pos (mul_pos F.odd_pos F.rate_pos)

private theorem contact {t : ℝ} (hz : (F.D.Q false false).eval t = 0) :
    F.oddScale * F.num t * F.falling t * (t-F.B) =
    F.evenScale * F.den t * F.rising t * (t-F.k) := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,F.valid.weak_eval,
    F.valid.weak_eval,F.valid.edge_eval,F.valid.edge_eval] at hz
  change ((F.D.P false).coeff 4*((t-F.r)*(t-F.s)*(t-F.h)*(t-F.l)))*
    ((F.D.A false false).coeff 4*((t-F.α)*(t-F.i)*(t-F.k)*(t-F.n)))+
    t*((F.D.P true).coeff 4*((t-F.c)*(t-F.d)*(t-F.j)*(t-F.z)))*
    ((F.D.A true false).coeff 4*((t-F.η)*(t-F.B)*(t-F.L)*(t-F.o))) = 0 at hz
  rw [← neg_sub F.h,← neg_sub F.l,← neg_sub F.n,← neg_sub F.j,← neg_sub F.z,
    ← neg_sub F.L,← neg_sub F.o] at hz
  unfold evenScale oddScale num den rising falling
  simp only [neg_mul,mul_neg,neg_neg,neg_add_eq_zero] at hz
  convert hz.symm using 1 <;> ac_rfl

private theorem read_middle {t : ℝ} (hl : F.f ≤ t) (hr : t ≤ F.g)
    (hz : (F.D.Q false false).eval t = 0) :
    F.ratio t * (t-F.B) = F.weight * F.rev.ratio t⁻¹ * (t-F.k) := by
  rw [F.reflect (F.lo.pos.trans_le hl) hr]
  change F.num t / F.den t * _ = _
  have hd := F.den_pos hl
  have hp := F.rate_pos
  have hf := F.falling_pos hr
  have ho := F.odd_pos
  unfold weight
  field_simp
  convert F.contact hz using 1 <;> ac_rfl

/-- Both readings use the same positive constant even when both widths have degree four. -/
theorem split : F.Falls ∨ F.rev.Falls := by
  have hf := F.read_middle le_rfl F.fg.le (F.lo.zero false false (by decide) (by decide))
  have hg := F.read_middle F.fg.le le_rfl (F.hi.zero false false (by decide) (by decide))
  have h₁ : F.weight * F.rev.ratio F.f⁻¹ < F.ratio F.f := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr F.fk).le
    have he := mul_lt_mul_of_pos_left (sub_lt_sub_right F.Bk F.f) (F.ratio_pos le_rfl)
    linarith only [hf,he]
  have h₂ : F.ratio F.g < F.weight * F.rev.ratio F.g⁻¹ := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr F.kg).le
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_left F.Bk F.g) (F.ratio_pos F.fg.le)).trans_eq hg
  by_cases h : F.Falls
  · exact Or.inl h
  right
  have hn : F.ratio F.f < F.ratio F.g := lt_of_not_ge h
  exact (lt_of_mul_lt_mul_left (h₁.trans (hn.trans h₂)) F.weight_pos.le).le

end Frame

end
end SPR.N9.Fall

