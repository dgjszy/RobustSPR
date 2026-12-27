import SPR.N9.RightPair.Read

/-!
# The pole at i pays an additional nonnegative debit
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Odd
variable (P : Span) (g Y i δ : ℝ)

theorem second {C : Jet} {σ : ℝ} (h : Price C (1+P.gap*σ) σ)
    (hs : 0 ≤ σ) (hg : g < P.p) (hy : Y < P.p) (hi : i < P.p)
    (hp : P.p ≤ δ) (hq : δ ≤ P.q) :
    P.gap * P.dd true (cross P g Y δ C * (P.shift i)⁻¹) * (P.q-i) ≤
    (base P g Y δ - σ*linear P g Y δ - debit P g Y i δ)*val C true/(P.q-Y) := by
  have a := sub_pos.mpr hg
  have b := sub_pos.mpr (hg.trans P.lt)
  have c := sub_pos.mpr hy
  have d := sub_pos.mpr (hy.trans P.lt)
  have e := sub_pos.mpr hi
  have f := sub_pos.mpr (hi.trans P.lt)
  have hd := P.pos
  have z := read P g Y h hs hg hy
  have hr : 0 ≤ ratio P g Y := by unfold ratio; positivity
  refine (add_pole P i δ z (by positivity) hi hp hq).trans ?_
  rw [val_mul,val_mul,val_inv,Span.val_shift,Span.val_shift,Span.high,
    ← charge P g Y δ σ hg hy]
  have hδ : 0 ≤ δ-P.p := sub_nonneg.mpr hp
  have pay : debit P g Y i δ ≤
      ((P.q-δ)/(P.q-i)+(δ-P.p)*((1+P.gap*σ)*ratio P g Y)/(P.p-i))*(P.q-g) := by
    rw [add_mul]
    unfold debit
    rw [div_mul_eq_mul_div]
    refine add_le_add le_rfl ?_
    have hk : ratio P g Y ≤ (1+P.gap*σ)*ratio P g Y := by
      nlinarith only [mul_nonneg (mul_nonneg hd.le hs) hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hδ) e.le) b.le)
    unfold ratio
    field_simp
    exact le_rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left pay _) h.pos.le) d.le)
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

end Odd

end
end SPR.N9.RightPair
