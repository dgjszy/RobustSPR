import SPR.N9.ArcPair.Both
import SPR.N9.ArcPair.Factor
import SPR.N9.FreePin.Layout

/-!
# The last two contacts force a lower bound involving two actual late roots

Only the last two contacts and the physical root order are needed.
-/
namespace SPR.N9.Terminal.Frame
noncomputable section
open Polynomial Shift ArcPair Set Filter Topology
variable (C : Frame)

/-- Difference of the two normalized terms in the terminal spectrum. -/
def arcDifference :=
  gap (C.lo * C.lead false false / (C.hi * C.lead true true))
    (ArcPair.weak C.c C.d C.r C.s) (lower C.ξ C.K C.ρ C.π)
    (ArcPair.late C.h C.γ C.j C.l) C.N C.δ

private theorem cs₀ : C.c < C.s :=
  sub_lt_sub_right (C.ok.mono 3 4 (by decide) (by decide) (by decide)) _

private theorem rc₀ : C.r < C.c :=
  sub_lt_sub_right (C.ok.mono 2 3 (by decide) (by decide) (by decide)) _

private theorem sd₀ : C.s < C.d :=
  sub_lt_sub_right (C.ok.mono 4 5 (by decide) (by decide) (by decide)) _

private theorem πK₀ : C.π < C.K :=
  sub_lt_sub_right (C.ok.bands true true false false 1 2 (by decide)) _

private theorem arc_factor {t : ℝ} (ht : C.j < t) :
    ∃ k : ℝ, 0 < k ∧ k * C.arcDifference t = (C.sheet false true).eval t := by
  have hs := C.sd₀.trans (C.dj.trans ht)
  have hc := C.cs₀.trans hs
  have hr := C.rc₀.trans hc
  have hρ := C.ρc.trans hc
  have hπ := C.πK₀.trans (C.Kv.trans (C.vd.trans (C.dj.trans ht)))
  refine ⟨_, mul_pos (mul_pos (mul_pos (mul_pos C.hp (C.lead_pos true true))
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)))
    (mul_pos (sub_pos.mpr hρ) (sub_pos.mpr hπ))) (sub_pos.mpr ht),?_⟩
  have e : (C.sheet false true).eval t =
      C.Vw.eval t * (C.H false).eval t + C.Xw.eval t * (C.F true).eval t := by
    simp only [sheet, Vw, H, Xw, F, taylor_eval, Data.Q, eval_add, eval_mul]
  rw [e, C.high, C.low, C.Hplus, C.Fplus]
  exact ArcPair.factor C.hp (C.lead_pos true true) hr hs hρ hπ ht

private theorem arc_zero {t : ℝ} (ht : C.j < t) (he : (C.sheet false true).eval t = 0) :
    C.arcDifference t = 0 := by
  obtain ⟨k, hk, eq⟩ := C.arc_factor ht
  exact (mul_eq_zero.mp (eq.trans he)).resolve_left hk.ne'

/-- The two equalities use exactly the same gain and the same two poles. -/
theorem arc_contacts : C.arcDifference C.p = 0 ∧ C.arcDifference C.q = 0 := by
  have hj := C.jp.trans (C.pN.trans (C.Nδ.trans C.δq))
  have he₁ : C.arcDifference C.p = 0 := by
    apply C.arc_zero C.jp
    rw [sheet, taylor_eval, p, sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  have he₂ : C.arcDifference C.q = 0 := by
    apply C.arc_zero hj
    rw [sheet, taylor_eval, q, sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)
  exact ⟨he₁, he₂⟩

theorem late_readings :
    Readings (C.l - C.j) (C.j - C.h) (C.j - C.γ) (C.p - C.j) (C.q - C.j) := by
  have hpq := C.pN.trans (C.Nδ.trans C.δq)
  have hj := C.jp.trans hpq
  have hp := C.dj.trans C.jp
  obtain ⟨he₁, he₂⟩ := C.arc_contacts
  have hmin : IsLocalMin C.arcDifference C.q := by
    filter_upwards [Ioi_mem_nhds hj] with t ht
    rw [he₂]
    obtain ⟨k, hk, eq⟩ := C.arc_factor ht
    apply nonneg_of_mul_nonneg_right _ hk
    rw [eq, sheet, taylor_eval]
    have h₀ := C.origin.trans (C.ωr.trans (C.rc₀.trans (C.cd.trans C.dj)))
    exact (C.ok.sheet false true).nonneg _ (add_pos (h₀.trans ht) C.pos).le
  exact ArcPair.readings
    (div_pos (mul_pos C.lop (C.lead_pos false false)) (mul_pos C.hp (C.lead_pos true true)))
    C.pN C.Nδ C.δq C.jp C.ql (C.hn.trans (C.ny.trans C.yj))
    (C.γn.trans (C.ny.trans C.yj))
    (weak_support (C.origin.trans C.ωr) C.rc₀ C.cs₀ C.sd₀ hp hpq)
    (lower_support (C.ρη.trans C.ηξ) C.ξπ C.πK₀ (C.Kv.trans (C.vd.trans hp)) hpq)
    he₁ he₂ hmin

/-- The second price retains the actual distance to the fourth weak quartic root. -/
theorem late_products :
    2 * (C.j - C.h) * (C.j - C.γ) < (C.p - C.j) * (C.q - C.j) ∧
    4 * (C.l - C.q) * ((C.j - C.h) * (C.j - C.γ)) ≤ (C.p - C.j) * (C.q - C.j) * (C.l - C.j) := by
  simpa only [sub_sub_sub_cancel_right] using C.late_readings.products

end
end SPR.N9.Terminal.Frame
