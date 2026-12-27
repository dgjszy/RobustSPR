import SPR.N8.Atlas445.Pos184

/-!
# Kernel checks of 801 closed cells

The reverse path locates each subtree. Each byte gives a pass count
and a split along i, b, δ, J, H, X or z. The low bits 111 request the
empty-box comparison. The rules and their coverage are in Bounds445.
-/

namespace SPR.N8.Atlas445

open Bounds445

set_option Elab.async false
set_option maxRecDepth 5000

-- The kernel executes at most 170 passes below each indicated path.
set_option maxHeartbeats 100000000

/-- 1 leaves below the indicated path. -/
theorem tilePos0108 : Checked
    (route true [8, 0, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0243 : Checked
    (route true [9, 4, 5, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0283 : Checked
    (route true [10, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08270e0f0f080a1f1f08271708080f0f080a0b0f0937082f1f081709271708080d0c170f082f090a,
    0x011f1708171708080f0f080a0f091f082737081f1f08080d1f2f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0812 : Checked
    (route true [10, 7, 1, 9, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01270f092f171f0f2f3f270c0b0f080d090d091f0f270d092f0c0c0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0925 : Checked
    (route true [2, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f1f0f0f0f2f0f080d0b0f0a2f0c090b0d0927170d0c0f080f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0987 : Checked
    (route true [11, 5, 3, 0, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f17080b1f0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1043 : Checked
    (route true [8, 9, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f0f09090b0a171f091f2f090f3f0a090b0f0f0f09092f171f092f171f090a090b0a0d0c0b2f08,
    0x01171f090f0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1483 : Checked
    (route true [11, 12, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1717081f0e0e08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1543 : Checked
    (route true [9, 1, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b2727080e1f2717080837091f2f080b2727081f091f17080b0e0c0d1f0f090f0e1f17091f0e0d08,
    0x0117170f0e082f0927270f0e080f0f08092f0f0f080817090e0c0f2f081f]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos1717 : Checked
    (route true [3, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f09270f090f0f081f0e08270f090f0f08270e080d0f0f0f08080b17090a1f1f0a0f0b0f09080c0d,
    0x0f0f0e080a0f0f080b27090f0f0e0f0b0f09080c170f1708080f090f0f08080f0b3f0f0f08270e08,
    0x010f0f0f08080f0917080f0b2727170e08172f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1748 : Checked
    (route true [8, 4, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a27171f08090d1f0c0e081f17092f1f09270b370c0f1f08171f090927172f08090d270c0e080b,
    0x013f27092f1f1f1f09080e2f2f1727080a0e0d2f0c171f092f27]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1764 : Checked
    (route true [3, 1, 11, 12, 6, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1778 : Checked
    (route true [6, 12, 0, 10, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01273f2727082f0e0a2f0c093f272f092f0e2f2f0a370e0809271f080c0a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2138 : Checked
    (route true [11, 12, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08170917081f0f080b170f081f0b0f080e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2437 : Checked
    (route true [10, 1, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f37092f270809271f081f090a271f092f0a082f1f0a0d3f0c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2466 : Checked
    (route true [11, 9, 7, 13, 5, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b3f0e09272f082f3709272f080a0b3f2f0a0d370e2727092f2f092f093f270a0d1f1f080e0b0908,
    0x011f1f08272f083f0a0b2f0e272f082f1f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2838 : Checked
    (route true [9, 0, 5, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272708092f0d2f0e170c2f1f2f090a2f1727081f091f1709080a270d0b270c09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2845 : Checked
    (route true [10, 1, 11, 2, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f0f09270a170f09081727081f0a2709270f09170a080d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3040 : Checked
    (route true [1, 2, 4, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f091f0f090f27080a08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3377 : Checked
    (route true [0, 1, 4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f3f0b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3469 : Checked
    (route true [0, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f2f08090f2f2f08090c2f0a2f2f082f0a372f082f0a0c0b091f27090a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3523 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4510 : Checked
    (route true [12, 8, 3, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f091f170a09080a0c1f1f0f08091f1f0a1f1f0a090a171f0f08093f171709090f1709080a0c0e,
    0x0117271f090a17170a0f0f0a0927370a0f0f0a09080a1f172f0a090f17091f1f0909]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4518 : Checked
    (route true [9, 0, 12, 3, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a371f09370a08271f081f0a371f0a080d0b1f17081f0a1f1f08170a0b091f1f09271708092f0c0c,
    0x012f27081f0a271f08270a0e2f1f082f0a081f1708270a271f09080d2f1f093f]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos4878 : Checked
    (route true [2, 11, 0, 5, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a271f0a0e1f0f0f080a0d0f0f0a17170a08170f0a1f170a080e170f0f080a1f170f080a0e0d0b09,
    0x2f1f17080a0d1f0f17080a1f1717080a081f1f0a1f1f0a080e1f1f17080a1f1f17080a0e0d0b1f2f,
    0x0117170a17170a08271f0a0e]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos4952 : Checked
    (route true [8, 13, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f090a170f0a080a0e171f171f0a37080e0a2f170817170a271f0f080a0b171f0a080a0e0d0c0b,
    0x0e0f0f090f0f090a170f0a080e0d0c0a1f1f2f090a170f080f0f080f0f08090a2f1708270b1f1709,
    0x010f0f1f090a0f170a1f0f0a171f091f0a0e0f0f091f0f0f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4958 : Checked
    (route true [12, 7, 2, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5415 : Checked
    (route true [3, 0, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2717092f271f08372f090e0a2f0b0d0c27271f1f0827090a0c09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5418 : Checked
    (route true [12, 4, 8, 10, 0, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f081f27092f091f2f080b271f270b0a1f2f0a09080a171f091f27092f0b2708171f0a3f0b090a0e,
    0x0127]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5429 : Checked
    (route true [9, 11, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172717081f170817080917170f08091f080b0d]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos5739 : Checked
    (route true [10, 8, 0, 2, 11, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090f0f09091f0f0a1f17090908271f090f0f09090a27170a170f0a091f0f080f0f08090a0e0c0d,
    0x0f0f08091717090a0e0c0f0f080f0a0f0f08090f0f0917090a170f0a170f08090f0f0817090a0e0f,
    0x010f0f080f0a0f0f090a0f0f0817090f0f090a0e0f0f090f1708091f17090a1f0f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5880 : Checked
    (route true [8, 9, 11, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f1f083f0b2717080a2f1f17081f0a090e0c271f0b270e2f270b1f0a1f0e0c0d2f2f1f0a082f0b0b,
    0x01271708370b2717080a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6140 : Checked
    (route true [5, 6, 4, 9, 0, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f0a170f0a270b0f0f0b1f0f080a0e170f08170b172f090a1f170b171f0b0a0e0d0c080a172f080b,
    0x0117272737080809272727170a090c270b1f2f1709270a0c270b090f0f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6175 : Checked
    (route true [4, 9, 7, 12, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17080b17170b0a091f170a271f08370a0b1f1f27080b17270b0a0908371717090b172f0908270e0e,
    0x01271f1f080b1f370b0a1f17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6282 : Checked
    (route true [4, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f1708271f272f0a2708091f0d0b0a2f081f0e270c09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6796 : Checked
    (route true [2, 3, 1, 0, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x081f27090c0e1717091f1f090a0f27081727080a0c1f17082f1f080a271f0a081f270937080c0e0d,
    0x010f170a0f170a091f270a171709]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
