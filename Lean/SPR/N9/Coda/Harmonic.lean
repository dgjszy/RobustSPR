import SPR.N9.Coda.Edges

/-!
# The last three pins force the strict harmonic radius in the initial chart
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame
variable (L : Frame)

theorem radius (A : L.Form) :
    2*A.J.m*L.h*L.j < A.J.p*(L.h+L.j) :=
  PeakPlace.harmonic (L.box A) (L.properties A) (L.roots A)

theorem lo : L.l < L.o := L.lp.trans L.po
theorem ln : L.l < L.n := L.lp.trans L.pn
theorem dz : L.δ < L.z := L.layout.dn.trans L.nz

end Frame
end
end SPR.N9.Coda
