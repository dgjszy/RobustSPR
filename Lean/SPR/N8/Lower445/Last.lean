import SPR.N8.Lower445.Shift
import SPR.N8.Terminal445.Slope

/-!
# Recover the last derivative bound and the upper odd signs on one physical witness
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound

open Polynomial View Terminal445

variable {K : Box 8} {W : Witness K}
  {t a b w v x y m p : Fin W.chart.rows}
  (R : W.Regular) (H : Bridge112.Pattern W.chart W.left W.right false t a b w v x y m p)
  (N : Lower44.Normal W false (Lower44.place R H.2))


/-- Both widths have degree at most three because the reading is direct. -/
def contact : Contact := by
  have h₀ := (Lower44.last_contacts R H.2).2
  rw [N.right] at h₀
  exact ⟨Lower44.place R H.2, N.L, D K false, ev false (evenWidth K), N.γ, N.δ,
    N.gp, N.dp, D_degree _ _, evenWidth_degree _, W.odd_width false, W.even_width false,
    Shared44.small R H N, fun z hz => nonneg_of_mul_nonneg_right
      ((N.right z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) N.sp,
    (mul_eq_zero.mp h₀).resolve_left N.sp.ne'⟩

theorem before_last :
    (read R H N).P.δ < (contact R H N).p := by
  have h := W.band_cmp false p 6
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cp, _, _, _, _, _, _, _, sp⟩ := H.2
  rw [cp, sp] at h
  exact h.1.mpr (by decide)

theorem interval (u : ℝ) (hd : (read R H N).P.d ≤ u) (hx : u ≤ (read R H N).P.β) :
    0 < (View.H K false true).eval u := by
  let B := read R H N
  have hv := W.band_cmp false v 3
  obtain ⟨_, _, _, _, _, _, _, _, cv, _, _, _, _, _, _, _, sv, _⟩ := H.2
  rw [cv, sv] at hv
  have hu : W.band false 3 true < (contact R H N).v := hv.1.mpr (by decide)
  have h₃ := hu.trans_le ((contact R H N).vd.le.trans hd)
  have h₁ := (W.band_lt false (show rootIndex 1 true < rootIndex 3 true by decide)).trans h₃
  have h₅ : u < W.band false 5 true :=
    hx.trans_lt (W.band_lt false (show rootIndex 3 false < rootIndex 5 true by decide))
  rw [W.odd_factor]
  exact mul_pos (neg_pos.mpr (H_top _ _ W.stable true)) (mul_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₃)) (sub_pos.mpr h₅))

theorem negative : (View.H K false true).eval (contact R H N).p < 0 := by
  have h := W.actual_odd false p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cp, _, _, _, _, _, _, _, sp⟩ := H.2
  rw [cp, sp] at h
  exact h

end
end SPR.N8.Lower445
