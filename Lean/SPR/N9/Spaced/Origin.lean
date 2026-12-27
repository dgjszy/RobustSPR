import SPR.N9.Spaced.Chord

/-!
# Choosing an earlier origin that avoids every zero of the residual
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


/-- At this origin both terminal positions use the upper spectrum. -/
structure Late (F : Data) : Prop where
  recenter : Recenter F
  jm : F.j < F.m
  hit : F.q F.m + F.δ * F.X F.m * F.E.eval F.m = 0
  one : ∀ t, -F.ε ≤ t → 0 ≤ F.S F.L t + F.δ * F.X t * F.E.eval t
  two : ∀ t, -F.ε ≤ t → 0 ≤ F.q t + F.δ * F.X t * F.E.eval t
  choice : ∃ a, 0 < a ∧ a < F.ε ∧ ∀ ρ, a < ρ → ρ < F.ε →
    (F.m + ρ) * (F.p + ρ) < (F.h + ρ) * (F.l + ρ)

theorem extended {F : Data} {t : ℝ} (ht : -F.ε ≤ t) : 0 ≤ F.L.val t := by
  rcases le_or_gt 0 t with h|h
  · exact F.L.nn h
  have hv : 0 < F.V t := mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans F.xpos))
    (sub_neg.mpr (h.trans F.ypos))
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    (F.extended t ht) (sq_pos_of_pos hv)) (sq_pos_of_ne_zero (sub_neg.mpr (h.trans F.τp)).ne)

variable {F : Data}

theorem earlier (h : Late F) :
    ∃ ρ, 0 < ρ ∧ ρ < F.ε ∧ 0 < F.L.val (-ρ) ∧ (F.m + ρ) * (F.p + ρ) < (F.h + ρ) * (F.l + ρ) := by
  obtain ⟨a,ha,he,hc⟩ := h.choice
  obtain ⟨r,hr,hr'⟩ := exists_between he
  obtain ⟨s,hs,hs'⟩ := exists_between hr'
  rcases (extended (F := F) (neg_le_neg hr'.le)).eq_or_lt with hh|hh
  · refine ⟨s,ha.trans (hr.trans hs),hs',?_,hc s (hr.trans hs) hs'⟩
    have hm := extended (F := F) (t := -(r + s) / 2) (by linarith)
    unfold Pair.val quad at hh hm ⊢
    linarith only [hh,hm,sq_pos_of_ne_zero (sub_pos.mpr hs).ne']
  exact ⟨r,ha.trans hr,hr',hh,hc r hr hr'⟩

end
end SPR.N9.Spaced

