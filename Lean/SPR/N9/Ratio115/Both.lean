import SPR.N9.Ratio115.Head

/-!
# An absolute early window for both charges on the free pair
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

theorem ratio_full {p q : ℝ} (h : D.Live) (b : F.Budget) (hn : D.ν < D.m)
    (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    F.clip/D.mass + D.window*D.latePenalty*F.carry q < 1 := by
  have ht : F.secondDebit p q < 1-F.firstDebit := F.portion h hn hj hq hs
  exact (add_lt_add (F.clip_first b) (F.clip_last hn hj hq)).trans
    (lt_sub_iff_add_lt'.mp ht)

theorem mass_window (h : D.Live) : D.mass*D.window < 1 := by
  rw [D.share_window]
  have ht := h.polar_cap (D.αp.trans D.ατ).le D.τr
  linarith only [ht,(D.polar_positive D.τr).1]

theorem free_window {p q : ℝ} (h : D.Live) (b : F.Budget) (hn : D.ν < D.m)
    (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    D.window*(F.clip + D.latePenalty*F.carry q) < 1 := by
  have ht := F.ratio_full h b hn hj hq hs
  have he : D.window*F.clip < F.clip/D.mass := by
    rw [lt_div_iff₀ D.mass_pos]
    linarith only [mul_lt_mul_of_pos_right (mass_window h) F.clip_pos]
  rw [mul_add,← mul_assoc D.window D.latePenalty]
  exact (add_lt_add_left he _).trans ht

theorem universal_window (h : D.Live) (b : F.Budget) :
    D.window*(F.clip + F.reduced/unit (D := D)) < 1 := by
  have hm : F.clip + F.reduced/unit (D := D) < D.mass := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ unit_pos]
    have he := F.main h b
    rw [show D.initial*(D.h-D.τ) = D.mass*unit (D := D) by unfold unit initial; ring] at he
    have hh : F.clip * unit (D := D) < F.plain := F.plain_low b
    linarith only [he,hh]
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_right hm D.window_pos).trans (mass_window h)

end
end SPR.N9.Twelve.Frame.Fifth
