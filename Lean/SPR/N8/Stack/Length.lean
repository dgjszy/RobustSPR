import SPR.N8.Stack.Split

/-!
# Converting both early logarithmic losses to a length bound
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

def tail (A : Central.Layout) (t : ℝ) :=
  gap A.v t - gap A.h t + (gap A.v t - gap A.l t)

theorem tangent {t : ℝ} (ht : 0 < t) (hr : A.r < t) (hs : t < A.s)
    (hp : A.P.eval t < 0) (hz : A.S.eval t + A.P.eval t * A.width.eval t = 0)
    (h : 0 < A.S.eval t) :
    gap A.s t = 2 * gap A.u t + tail A.toLayout t + lose P.L P.R
      A.r t + Middle.slope A.width t := by
  have hu := hs.trans A.su
  have hv := hu.trans A.uv
  have hn := hv.trans (A.vd.trans (A.dN.trans A.Nn))
  have hx := Central.tangent A.four A.good A.fact A.pos ht hr hs hu hv hn hp hz A.weak
  rw [negSlope_eq A.fact.degree A.pos hr hn (A.res_pos h),P.slope ht h] at hx
  unfold Central.outer at hx
  unfold tail lose
  linarith only [hx]

theorem length (ha : 0 < lose P.L P.R A.r A.a) (hb : 0 < lose P.L P.R A.r A.b)
    (h : lose P.L P.R A.r A.b - lose P.L P.R A.r A.a ≤
      (A.b - A.a) * (lose P.L P.R A.r A.a * lose P.L P.R A.r A.b)) :
    A.r < (A.u - A.s) + (A.u - A.ξ) := by
  have hh := A.vd.trans A.dh
  have hl := hh.trans A.hl
  have hp (t : ℝ) (hv : t < A.v) : 0 < tail A.toLayout t :=
    add_pos (sub_pos.mpr (gap_lt hv hh)) (sub_pos.mpr (gap_lt hv hl))
  have hc : tail A.toLayout A.b-tail A.toLayout A.a ≤
      (A.b-A.a)*(gap A.u A.a*tail A.toLayout A.b+gap A.u A.b*tail A.toLayout A.a) := by
    unfold tail
    linarith only [Middle.difference A.ab A.bu A.uv hh,Middle.difference A.ab A.bu A.uv hl]
  obtain ⟨hu,hv⟩ := spacing_of_change A.good A.ap A.ab A.bs A.su
    (hp _ (A.au.trans A.uv)) (hp _ (A.bu.trans A.uv)) hc ha hb h
    (P.tangent A.ap A.ra (A.ab.trans A.bs) A.pa A.za A.sa)
    (P.tangent A.bp (A.ra.trans A.ab) A.bs A.pb A.zb A.sb)
  linarith only [hu,hv,A.ξb,A.ra]

end Slice

end
end SPR.N8.Stack
