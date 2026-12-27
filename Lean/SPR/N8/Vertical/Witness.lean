import SPR.N8.Vertical.Close
import SPR.N8.Vertical.Gap
import SPR.N8.Vertical.DerivativeBound
import SPR.N8.Vertical.CircleReading
import SPR.N8.Vertical.Signs

/-!
# Excluding 22334566 in the true reversed orientation
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y)

variable {x z : Fin W.chart.rows}
  (cx : cell W.chart W.left W.right true x = 4)
  (cz : cell W.chart W.left W.right true z = 5)
  (sx : source W.chart W.left W.right true x = 3)
  (sz : source W.chart W.left W.right true z = 6)

include R h cx cz sx sz

/-- All four measurements come from the same two physical spectra. -/
theorem impossible : False := by
  obtain ⟨P,he,hs,hh⟩ := readings R h cx cz sx sz
  obtain ⟨F,hF⟩ := project P.toLayout
  obtain ⟨C,p⟩ := mapped (P := P) hF
  have hm := p.below he hs hh
  let T := (p.data he hs hh).scale
  exact Test.close ⟨T,p.hard he hm,p.far hm,p.angle he hm,
    p.early he hm hs hh,p.circle he hm hs hh (div_pos T.wp (by norm_num))⟩

end
end SPR.N8.Vertical
