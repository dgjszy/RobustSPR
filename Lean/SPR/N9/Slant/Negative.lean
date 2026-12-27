import SPR.N9.Slant.Short
import SPR.N9.Spaced.Estimates
import SPR.N9.Spaced.Large

/-!
# The two genuine upper terminal contacts force two simple negative roots
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)



open Spaced

/-- The large intercept and the small intercept are both covered. -/
theorem negative {B : Data} (h : Late B) : B.L.p < B.L.m ^ 2 ∧ B.L.m < 0 := by
  obtain ⟨I⟩ := B.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  have hd : B.L.p < B.L.m ^ 2 := by
    rcases le_total (B.y ^ 2) B.L.p with hq|hq
    · exact (largeCase R hq).2.2.2
    by_contra! he
    have hm : -B.y ≤ B.L.m := by
      by_contra! hn
      linarith only [he,hq,mul_pos (sub_pos.mpr hn)
        (show 0 < B.y - B.L.m by linarith only [hn,B.ypos])]
    exact (Axis.short (B := B) ⟨I,P,R⟩ he).asymm ((estimates h hq).2 hm).1
  exact ⟨hd,lt_of_not_ge (fun hm ↦ hd.not_ge (B.L.bound hm))⟩

end
end SPR.N9.Slant

