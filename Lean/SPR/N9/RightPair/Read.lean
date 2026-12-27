import SPR.N9.RightPair.Adjust

/-!
# Unscaled odd price with its two readings separated
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair
namespace Odd
variable (P : Span) (g Y δ : ℝ)

def ratio := (P.p-g)*(P.q-Y)/((P.q-g)*(P.p-Y))

theorem read {C : Jet} {σ : ℝ} (h : Price C (1+P.gap*σ) σ)
    (hs : 0 ≤ σ) (hg : g < P.p) (hy : Y < P.p) :
    Price (C*(P.shift g*(P.shift Y)⁻¹))
      ((1+P.gap*σ)*ratio P g Y) (σ+(Y-g)/((P.q-g)*(P.q-Y))) := by
  have a := sub_pos.mpr hg
  have b := sub_pos.mpr (hg.trans P.lt)
  have c := sub_pos.mpr hy
  have d := sub_pos.mpr (hy.trans P.lt)
  have hgap := P.pos
  have hr := Price.ratio P hg hy
  rw [show 1+P.gap*((Y-g)/((P.q-g)*(P.p-Y))) = ratio P g Y by
    unfold ratio Span.gap; field_simp; ring] at hr
  exact h.mul hr (by positivity) (by unfold ratio; positivity)

theorem charge (σ : ℝ) (hg : g < P.p) (hy : Y < P.p) :
    ((δ-P.p)*((1-(1+P.gap*σ)*ratio P g Y)/P.gap) -
      (P.q-δ)*(σ+(Y-g)/((P.q-g)*(P.q-Y))))*(P.q-g) =
    base P g Y δ - σ*linear P g Y δ := by
  have b := sub_pos.mpr (hg.trans P.lt)
  have c := sub_pos.mpr hy
  have d := sub_pos.mpr (hy.trans P.lt)
  have hgap := P.pos
  rw [show (1-(1+P.gap*σ)*ratio P g Y)/P.gap =
    (g-Y)/((P.q-g)*(P.p-Y))-σ*ratio P g Y by
      field_simp
      unfold ratio Span.gap
      field_simp
      ring]
  unfold ratio base linear
  field_simp
  ring

end Odd

end
end SPR.N9.RightPair
