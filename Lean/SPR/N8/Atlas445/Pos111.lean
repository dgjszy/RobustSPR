import SPR.N8.Atlas445.Pos105

/-!
# Kernel checks of 782 closed cells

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0063 : Checked
    (route true [9, 11, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0189 : Checked
    (route true [7, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1011 : Checked
    (route true [11, 13, 5, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f0a0d271f0b1f1f0b1708170f080a171f0b1f0a371f0b090d0c0b17170b170f080b0917170b0a0e,
    0x012f0f0b0f17091f0a2f1727090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1231 : Checked
    (route true [7, 1, 0, 4, 5, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1489 : Checked
    (route true [0, 10, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271709]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1506 : Checked
    (route true [4, 12, 0, 8, 3, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x171f27270a0c1709080b2f171709082f0e1f1f1f081f09080b2f3f081f0e3f1f17081709080b0a0e,
    0x0137172708171708170e0c372f0e0d270908272f1f27080c081f090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2368 : Checked
    (route true [8, 0, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0a370b270d]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos2413 : Checked
    (route true [0, 5, 3, 8, 11, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a091f1f081f1708090e270f09171f08170a083f170f080827092f2f0a0d0b170f080e1f090a0c,
    0x080917170f080a170f08090e17170a0f0f081f0d2f0a08170f080e17090a1f2f2f1709081f0d0a17,
    0x011f171f2708081f0d0a1717]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2422 : Checked
    (route true [4, 7, 12, 3, 1, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d271f0a092f27270a0b271f080e270d3f0908271f27080b1f093f270a2709080a1727092f0a0e,
    0x012f2f082f270a271f080e0b2f27]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2527 : Checked
    (route true [10, 8, 7, 9, 13, 4, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0917081f0f080a1f0f080e271f17081f0a091f0e0c2f270927081f0e0d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2546 : Checked
    (route true [2, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0e0f0a0f0f080f0e170a170f090f0a170e0d0b2f1708090f082f0e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2571 : Checked
    (route true [10, 1, 7, 9, 13, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27091f27080a1f2f090c3f2f0a0d370e]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2957 : Checked
    (route true [8, 5, 3, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08271f0927270e0b0d091f170a171708171f080b090a1f271f08270e09272f1f27080b090a0c0e,
    0x1708270b170f08170b0a271f08171f08271f091f3f0e0b0d0917170a0f17082f0b090a0c271f0817,
    0x012f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3061 : Checked
    (route true [7, 5, 10, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c0f1f081f0b0f27082f370a081f170a090a2717270809370f170809171f08172708090b0a0c0e,
    0x010f170827270a27090a172f08270b1f1709172f082f0e082f270a09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3125 : Checked
    (route true [7, 5, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0a09080a272f1f1709090a1f1f0a1f1f0a091f1f0a1f27082f0a09080a0c2727080f1f090a0e,
    0x011f170f09271709081f27080d0a2f2f0a1f1709092727093f2f0a0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3784 : Checked
    (route true [8, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4105 : Checked
    (route true [12, 0, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170e2f090a1727091f17083f0a0b2f0e2f1708271f0a0b09271708270a271708090a1727090e0c,
    0x011f170a27092f270a37090b172f090e1f0f0a2f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4226 : Checked
    (route true [2, 4, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0b1727092f1f0a0b09172f09272f080b271f2f092f0a0d271f081f0b0b0908]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4363 : Checked
    (route true [12, 0, 1, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f08370e17092f170f1f08080a270b171f0809171f082f090e0c]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4713 : Checked
    (route true [7, 12, 3, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f1f090c371f17090a2f0b0e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4750 : Checked
    (route true [2, 4, 7, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170927170a0b1717091f170a0b09371f0a2727091717090a0b27170a170f091f0a0b0908]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5044 : Checked
    (route true [0, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5141 : Checked
    (route true [2, 1, 7, 11, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5257 : Checked
    (route true [8, 7, 10, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5289 : Checked
    (route true [0, 10, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d080f0a090f270f370d080f0a090c0f2f0f270d0f0a08090f2f0f270d0f0a08090c0b1f0a09270a,
    0x010f0f270f2f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5479 : Checked
    (route true [13, 9, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f171f08271717080a17090a0c2f0b]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos5560 : Checked
    (route true [9, 13, 4, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f0f0b0f2708170e0c081f09170f080f0e0f08080f0f080f170f0e080c0f090f0f080f0e080b09,
    0x0f0f080f0f08080f0f0f080f0f080b090e1f1f1f0f0e080f170f08080b09170f1f082f08090e0c0d,
    0x010f0f080f0f080b170f17080f17080b090c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5587 : Checked
    (route true [2, 11, 7, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f092f0f091f0a080f1708170a0f17080f0a170f091f0a0f1f08170a0c0e080b0d1f0f1f0b0809,
    0x010f1f080f1708170a08270f090f0f0a170f09270a0e080b]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos5599 : Checked
    (route true [13, 5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b091f2f171708370f1f08090b090e0c171f0b1f0f080a3f1f0b2f0a091f2f0f17081f0a090e0c0a,
    0x170a170f08370a080d0f0f0a0f0f080f0f080a080f0f080f0f080a0f1709170f080f0f080a0e080d,
    0x011f0f080f0f080a17170f0f080a0e0b0f0f080f0f080a0f0f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5772 : Checked
    (route true [4, 9, 12, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f080f0f090a090b171708270a271f08171f080a091717080f0f090a1717080f0f090a090b08,
    0x01271f0a0f0f092f0a09170f0f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5878 : Checked
    (route true [0, 10, 1, 9, 11, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f0b090e270a1f1f0b272f0b0927171f0f080b090e2f17080a0c2f370b1f0a2f2f0b370e2f0a0c0d,
    0x01271f0b2717]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5925 : Checked
    (route true [9, 13, 11, 0, 12, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01373f2f0a270c2f270a08091f1f0b272f09270b092727082f0e2f1f080c2f2f370b090d080b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6170 : Checked
    (route true [4, 9, 7, 5, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f1f080b0a2717082f2f090b272f0b0a092f271f0a0b270e2f2727090b1f370b0a09081f37090e,
    0x012f272f090b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6298 : Checked
    (route true [6, 5, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270d272f091f1f092f0a0b3f0d27080a17272f1f08170e0b270d092f081f271f17080b1f0e090a0c,
    0x01271f1f090a2f081f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6599 : Checked
    (route true [2, 1, 0, 11, 2, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f27081717092f0a1f0f08270a0e0f1709270a3f1f0a0c270f08270a0e0d0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6956 : Checked
    (route true [6, 4, 9, 5, 10, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080a0f17082727090a170f0f08091f1708271f08090a0d2f17080e0c2f171f1f0a0c0a080b09,
    0x0127271f270a0b0a2f17370a0c170f0a371f0a1f080c270e0a17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
