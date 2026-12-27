import SPR.N9.Chord9.Transfer

/-!
# A sharper transport from the common corner to the third contact

The edge inequality is equivalent to a bound with the missing factor
(s-e)/(z-e) at the limiting left argument c. It becomes strict at u.
-/

noncomputable section
namespace SPR.N9.Chord9
open Pencil Pencil.Middle Split

theorem Window.retained {c e u s z l h : ℝ} (hcu : c < u) (heu : e < u)
    (hus : u < s) (hsz : s < z) (hzl : z < l) (hlh : l < h)
    (hd : (s - c) * (z - e) * (h - l) < (z - s) * (l - c) * (h - e)) :
    (s - u) * (h - u) * (z - e) * (l - e) <
      (z - u) * (l - u) * (h - e) * (s - e) := by
  have hu := sub_pos.mpr (hus.trans (hsz.trans hzl))
  have hm := mul_pos (sub_pos.mpr hcu) (sub_pos.mpr (hsz.trans hzl))
  have h₁ : (s - u) * (z - e) * (h - l) < (z - s) * (l - u) * (h - e) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (hcu.trans (hus.trans (hsz.trans hzl)))).le
    linarith only [mul_lt_mul_of_pos_left hd hu,
      mul_pos hm (mul_pos (sub_pos.mpr (heu.trans (hus.trans hsz))) (sub_pos.mpr hlh))]
  linarith only [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr heu)]

namespace Free

variable (M : Face)

/-- Both choices retain the strict factor, without a comparison of the roots. -/
def strong (e : ℝ) :=
  (s M - u M) * (h M - u M) * (z M - e) * (l M - e) <
    (z M - u M) * (l M - u M) * (h M - e) * (s M - e)

theorem strengthen : strong M (H M).ρ ∧ strong M (w M 2) := by
  have hc : w M 2 < u M := M.left 2 2 (by decide) (by decide)
  have he : (H M).ρ < u M := (tracks M).low.trans (middle M).1
  exact ⟨Window.retained hc he (us M) (sz M) (zl M) (lh M) (both M).1.edge,
    Window.retained he hc (us M) (sz M) (zl M) (lh M) (both M).2.edge⟩

end Free
end SPR.N9.Chord9
end
