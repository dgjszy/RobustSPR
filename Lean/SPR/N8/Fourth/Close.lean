import SPR.N8.Fourth.Reject
import SPR.N8.Fourth.Table
import SPR.N8.Fourth.Triangle
import SPR.N8.Fourth.Round

/-!
# Closing the compact domain including all subdivision faces
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem start (F : Window) : In (coordinates F) initial := by
  have unit {x : ℝ} (hx : 0 < x) (ht : x < 1) : Span.Has ⟨0,1,1⟩ x :=
    ⟨⟨hx.le,by simp [Span.lo,hx.le]⟩,⟨hx.le,by simp [Span.hi,ht.le]⟩⟩
  intro i
  match i with
  | 0 =>
    refine ⟨⟨F.tp.le,?_⟩,⟨F.tp.le,?_⟩⟩
    · simp [coordinates,initial,Span.lo,F.tp.le]
    · simpa [coordinates,initial,Span.hi] using F.t_bound.le
  | 1 =>
    refine ⟨⟨F.rp.le,?_⟩,⟨F.rp.le,?_⟩⟩
    · simp [coordinates,initial,Span.lo,F.rp.le]
    · simpa [coordinates,initial,Span.hi] using F.r_bound.le
  | 2 => exact unit F.yp F.yt
  | _+3 => exact unit F.sp F.st

/-- The interval tests exclude every normalized fourth-cell window. -/
theorem close (F : Window) : False := by
  refine tree _ ?_ (start F)
  intro i b h
  have he : Inside F b :=
    ⟨(h 0).1,(h 0).2,(h 1).1,(h 1).2,(h 2).1,(h 2).2,(h 3).1,(h 3).2⟩
  exact he.rejected i

end Test

end
end SPR.N8.Fourth
