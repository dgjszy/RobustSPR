import SPR.N9.Chord9.Drop
import SPR.N9.Chord9.Gap

/-!
# The unnormalized free secant at both choices of the denominator root

No ordering is required between the second weak root and the first root
of the upper odd block. The third row is the same row in both estimates.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face)

abbrev u := M.t 2
abbrev z := (E M).i
abbrev l := w M 4
abbrev h := w M 5
abbrev s := w M 3
abbrev r := w M 1

/-- Three nested bounds. The first one keeps the positive residual. -/
structure Bounds (c e : ℝ) : Prop where
  residual :
    (f M - s M) * (h M - f M) * (v M - e) * (v M - c) <
    (v M - r M) * ((v M - s M) * (f M - c) * (h M - e) - (s M - c) * (v M - e) * (h M - f M))
  edge :
    (s M - c) * (z M - e) * (h M - l M) < (z M - s M) * (l M - c) * (h M - e)
  early :
    (s M - u M) * (h M - u M) * (z M - e) < (z M - u M) * (l M - u M) * (h M - e)

theorem us : u M < s M := M.right 2 3 (by decide) (by decide)
theorem sz : s M < z M := (sv M).trans (vi M)
theorem zl : z M < l M := (ig M).trans ((gf M).trans (fl M))
theorem lh : l M < h M := M.wm 4 5 (by decide) (by decide) (by decide)

theorem at_pair {c e : ℝ} (hc : c < u M) (he : e < u M)
    (hd : (f M - r M) * (f M - s M) * (h M - f M) / ((f M - c) * (f M - e)) <
      (v M - r M) * (v M - s M) * (h M - v M) / ((v M - c) * (v M - e))) : Bounds M c e := by
  have hr : r M < v M := M.left 3 1 (by decide) (by decide)
  have hcs := hc.trans (us M)
  have hes := he.trans (us M)
  have hcv := hcs.trans (sv M)
  have hev := hes.trans (sv M)
  have hfh := (fl M).trans (lh M)
  have heh := hev.trans ((vf M).trans hfh)
  have hs := Window.strip hr hcv hev (sv M) (vf M) hfh hd
  have ht := Window.move_left hes (sv M) (vi M) (hcv.trans (vf M)) heh hs
  have hb := Window.move_right hcs hes (sz M) (fl M) heh ht
  exact ⟨Window.exact_gap hcv hev (vf M) hd,hb,
    Window.earlier hc (us M) hes (sz M) (zl M) (lh M) hb⟩

/-- The free edge and third-row inequalities of (1920), in both orders. -/
theorem both :
    Bounds M (w M 2) (H M).ρ ∧ Bounds M (H M).ρ (w M 2) := by
  have hc : w M 2 < u M := M.left 2 2 (by decide) (by decide)
  have he : (H M).ρ < u M := (tracks M).low.trans (middle M).1
  refine ⟨at_pair M hc he (drop M),at_pair M he hc ?_⟩
  rw [mul_comm (f M - (H M).ρ),mul_comm (v M - (H M).ρ)]
  exact drop M

end SPR.N9.Chord9.Free
end
