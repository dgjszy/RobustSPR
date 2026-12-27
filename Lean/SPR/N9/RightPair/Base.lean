import SPR.N9.RightPair.Product

/-!
# Base charge without the extra pole
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Odd

variable (P : Span) (g Y δ : ℝ)

def base := (g-Y)*((P.q-δ)/(P.q-Y)+(δ-P.p)/(P.p-Y))
def linear := (P.q-δ)*(P.q-g)+(δ-P.p)*(P.p-g)*(P.q-Y)/(P.p-Y)
def cross (C : Jet) := P.shift δ * (C*(P.shift g*(P.shift Y)⁻¹))

theorem base_bound {C : Jet} {σ : ℝ} (h : Price C (1+P.gap*σ) σ)
    (hs : 0 ≤ σ) (hg : g < P.p) (hy : Y < P.p)
    (hp : P.p ≤ δ) (hq : δ ≤ P.q) :
    P.gap * P.dd true (cross P g Y δ C) ≤
    (base P g Y δ - σ*linear P g Y δ)*val C true / (P.q-Y) := by
  have a := sub_pos.mpr hg
  have b := sub_pos.mpr (hg.trans P.lt)
  have c := sub_pos.mpr hy
  have d := sub_pos.mpr (hy.trans P.lt)
  have hgap := P.pos
  have ha : 0 ≤ 1+P.gap*((Y-g)/((P.q-g)*(P.p-Y))) := by
    rw [show 1+P.gap*((Y-g)/((P.q-g)*(P.p-Y))) =
      (P.p-g)*(P.q-Y)/((P.q-g)*(P.p-Y)) by unfold Span.gap; field_simp; ring]
    positivity
  refine (Price.product P h (Price.ratio P hg hy) hs ha hp hq).trans_eq ?_
  rw [val_mul,val_inv,Span.val_shift,Span.val_shift,Span.high,
    show (1-(1+P.gap*((Y-g)/((P.q-g)*(P.p-Y)))))/P.gap =
      (g-Y)/((P.q-g)*(P.p-Y)) by field_simp; ring]
  unfold base linear Span.gap
  field_simp
  ring

end Odd

end
end SPR.N9.RightPair
