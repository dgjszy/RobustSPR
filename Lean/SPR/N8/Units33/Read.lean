import SPR.N8.Units33.Late
import SPR.N8.Units33.Map
import SPR.N8.Constant33.Ends

/-!
# The physical equations imply all readings in one and the same frame
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

variable {u : ℝ} (p : Pivot B u)

include p


theorem tail_readings : Tail33.Readings (B.tail u) := by
  have hs := H.scale_pos p
  have h₁ : (B.tail u).H = (B.x - B.i) / B.scale u := by
    change 1 - (B.i - u) / B.scale u = _
    rw [← div_self hs.ne', ← sub_div]
    unfold Frame.scale
    ring
  have h₂ : (B.tail u).z = (B.n - B.x) / B.scale u := by
    change (B.n - u) / B.scale u - 1 = _
    rw [← div_self hs.ne', ← sub_div]
    unfold Frame.scale
    ring
  have Hd (r t : ℝ) : B.atCoord u r - B.atCoord u t = (r - t) / B.scale u := by
    rw [Frame.atCoord, Frame.atCoord, ← sub_div, sub_sub_sub_cancel_right]
  constructor
  · change (B.tail u).line (B.atCoord u B.v) =
      (B.tail u).χ (B.atCoord u B.v) * ((B.atCoord u B.v - B.atCoord u B.i) /
        (B.atCoord u B.v - B.atCoord u B.A)) * (B.atCoord u B.Y - B.atCoord u B.v) *
        ((B.atCoord u B.O - B.atCoord u B.v) / (B.atCoord u B.N - B.atCoord u B.v))
    rw [H.tail_line p, H.tail_χ p, H.read_v]
    simp only [Hd, div_div_div_cancel_right₀ hs.ne']
    ring
  · rw [h₁, h₂, ← H.coord_one p]
    change -(B.tail u).line (B.atCoord u B.x) =
      (B.tail u).χ (B.atCoord u B.x) * (B.tail u).b (B.atCoord u B.x) *
        ((B.x - B.i) / B.scale u) * ((B.atCoord u B.Y - B.atCoord u B.x) /
        (B.atCoord u B.k - B.atCoord u B.x)) * ((B.atCoord u B.O - B.atCoord u B.x) /
        ((B.n - B.x) / B.scale u))
    rw [H.tail_line p, H.tail_χ p, H.tail_b p, ← neg_div, ← neg_mul, H.read_x]
    simp only [Hd, div_div_div_cancel_right₀ hs.ne']
    ring
  · change (B.tail u).line (B.atCoord u B.y) =
      (B.tail u).χ (B.atCoord u B.y) * (B.tail u).f (B.atCoord u B.y) *
        (B.tail u).b (B.atCoord u B.y) * ((B.atCoord u B.y - B.atCoord u B.A) /
        (B.atCoord u B.y - B.atCoord u B.k)) * ((B.atCoord u B.y - B.atCoord u B.γ) /
        (B.atCoord u B.y - B.atCoord u B.n)) * (B.atCoord u B.δ - B.atCoord u B.y)
    rw [H.tail_line p, H.tail_χ p, H.tail_f p H.Ay, H.tail_b p, H.read_y]
    simp only [Hd, div_div_div_cancel_right₀ hs.ne']
    ring
  · have he {t : ℝ} (ht : t = B.p ∨ t = B.q) :
        (B.tail u).line (B.atCoord u t) =
        (B.tail u).χ (B.atCoord u t) * (B.tail u).f (B.atCoord u t) *
          (B.atCoord u B.γ - B.atCoord u t) * ((B.atCoord u B.δ - B.atCoord u t) /
          (B.atCoord u B.N - B.atCoord u t)) := by
      have ha : B.A < t :=
        H.Ax.trans (ht.elim (fun h => h.symm ▸ H.xp') (fun h => h.symm ▸ H.xq))
      rw [H.tail_line p, H.tail_χ p, H.tail_f p ha, H.read_end ht]
      simp only [Hd, div_div_div_cancel_right₀ hs.ne']
      ring
    rintro t (rfl | rfl)
    · exact he (.inl rfl)
    · exact he (.inr rfl)

/-- Transfer to the common five-observation geometry without changing
amplitudes or the selected roots. -/
theorem tail_valid : Tail33.Valid (B.tail u) :=
  ⟨H.tail_order p, H.tail_bounds p, H.tail_readings p⟩

end Valid

end
end SPR.N8.Data33
