import SPR.N8.Bounds445.Coverage

/-!
# Exclusion of the 4456 ending from the two closed subdivisions
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


open Bounds445

/-- The physical reduction into a single profile includes the window,
terminal comparisons and degree - twelve comparison at the origin. -/
theorem impossible_of_checked (hp : Checked (initial true)) (hn : Checked (initial false))
    {K : Box 8} (u : Shift.Run K) (hc : u.cuts = (4, 8)) : False := by
  obtain ⟨B, H, A, ⟨L⟩⟩ := Hermite445.Physical.obtain_all u hc
  exact Bounds445.impossible_of_checked hp hn (from_origin H A L)

end
end SPR.N8.Lower445
