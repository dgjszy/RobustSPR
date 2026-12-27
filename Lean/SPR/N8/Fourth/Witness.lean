import SPR.N8.Fourth.Close
import SPR.N8.Fourth.Physical
import SPR.N8.Fourth.Chord

/-!
# The simultaneous contacts 11224455 are impossible
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open General General.RadiusBound View Middle Chord Horizontal

variable {K : Box 8} {W : Witness K} {o : Bool}
  {a b u v w y x z : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)
  (cx : cell W.chart W.left W.right o x = 4)
  (cz : cell W.chart W.left W.right o z = 4)
  (sx : source W.chart W.left W.right o x = 3)
  (sz : source W.chart W.left W.right o z = 5)

include R h cx cz sx sz

/-- Fourth-cell chord and two exact derivative readings in one orientation. -/
theorem impossible : False := by
  obtain ⟨hu,hp,hq,hr⟩ := chord R h cx cz sx sz
  have he := endpoint (place R h) hu hp hq hr
  obtain ⟨P,hP,_⟩ := Horizontal.physical R h
  rw [← hP] at he
  obtain ⟨F⟩ := physical P he
  exact Test.close F

end
end SPR.N8.Fourth
