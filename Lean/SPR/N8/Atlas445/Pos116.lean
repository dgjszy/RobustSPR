import SPR.N8.Atlas445.Pos110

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
theorem tilePos0079 : Checked
    (route true [2, 4, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos0227 : Checked
    (route true [2, 11, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f17090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0253 : Checked
    (route true [7, 1, 9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1295 : Checked
    (route true [3, 8, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f172f272f0c080e091f0b171f17082f0b090c2737082f0c0d0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1793 : Checked
    (route true [1, 5, 7, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0809082727090c172f082f172f080b081f2f083f2709080c0b1f270837093f170b37370b0c0b0a0e,
    0x01172f082f0c2f091727080b1f170b0a1f170b2f2f09171f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2105 : Checked
    (route true [8, 13, 11, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f27080f17080b092f1717081f0e17170c0b090d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2170 : Checked
    (route true [13, 3, 9, 8, 11, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f0f080f090c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2227 : Checked
    (route true [7, 1, 11, 9, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f1f080c170f17082709080f0f081f090f0f082f090c0d0e270b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2646 : Checked
    (route true [6, 4, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2673 : Checked
    (route true [6, 2, 11, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170a0f0f0809170e0f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2945 : Checked
    (route true [10, 8, 9, 4, 13, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717081f1f080b092f2f1f0a090a0c0e270f081f0a1f27091f27090a17271708092f3f0b0a0c0e0d,
    0x011f2f093f0a2f1f0927082f2f0b0a271708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2949 : Checked
    (route true [10, 7, 2, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0927170f080b170f080a1f0f081f0c1f0f080a0e17170b0f0a0f1708170a170f091f0a0c0e090d,
    0x01170f08170a1f0f08270a0e270f0a0f2f081f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2975 : Checked
    (route true [10, 7, 9, 11, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f0a271f0a0e2f1f0a0f17080a091f1f0a1f170a0e1f170a1f1f0a0e090d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2977 : Checked
    (route true [1, 9, 4, 13, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f27081f09271f0a0a0c3f1f0a1f2709270f080a0c08372f0a272708271f080a0c2f1f0a080d0b,
    0x012f17091717080a270f08270a08271f0a171708370a0c272709080d1727082f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3033 : Checked
    (route true [10, 8, 2, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727090f0f080a1f171f2709090e171f090a0c2f27170a09270f080a173f270a092f17080a0c0e0d,
    0x011727092f0a2717081f0a17171f0809370a0c0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3718 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos3844 : Checked
    (route true [4, 7, 10, 5, 9, 1, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2727080f0a0d090f0f2727080f0a0d2f0c090c0f0f1f0f0a0d090f0f2f09090c080b0f0a09091f0a,
    0x010f0f0f0f170f0a0f0a0d090f0f3f092f0c090c0f0f0f0f0a0f0a0d090f0f1f09090c080f0f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos3946 : Checked
    (route true [10, 7, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x3f0d27080f17270d090c0b27080d170a170a1f0d0f2f090f37090f3f090c0b0f0a1f0d0f0a08090c,
    0x173f0d0c0d170a2708170a1f0d0f2f090f0f2709080f37090c0b0f0a1f0d0f0a08090f1717270d17,
    0x010f1717370d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4134 : Checked
    (route true [5, 2, 13, 11, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08370a170e082f272f080c2f0a2f2708270a370e080b271f08370a37170a081f170a271f08080b09,
    0x012f2f082f0b1f27091f17080a1f0e0c271f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4203 : Checked
    (route true [9, 4, 13, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f0b270d1f0c2f1f2f080a2f1f08270b0e271f0a0c2f27270809270c0d271f0a272f080d0b0908,
    0x013f27271f0a09270c3f2f0a0b091727]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4292 : Checked
    (route true [6, 12, 0, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f092f27080a2f0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4474 : Checked
    (route true [1, 4, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17091f170809271f0a1f170a090d0b271708271f080908271708270f081f1708090b1f1f09080a,
    0x011f2709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4989 : Checked
    (route true [0, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f37082f0a272f2f08090c1f1f080b091f27090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5030 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0d2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5140 : Checked
    (route true [0, 11, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5296 : Checked
    (route true [12, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5693 : Checked
    (route true [2, 0, 1, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0827080a0b1f0f08090f0f081709171f0817090b170f092f0817170817090b0a170f0a090c0d,
    0x0a17170a080f0f08170f080a0f0f08270a080b1f0f08090c0f0f08170f080a0f1f081f0a08170f09,
    0x010f0f080f0f080a0f0f080f0f080a0b1f091f37]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5957 : Checked
    (route true [11, 12, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01171f270e082f270e1f0b3f270e270b080a1f2f271f080a170e090e370b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6278 : Checked
    (route true [7, 4, 12, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f091717091727082f0b0c0b1f27170a0b0a0f2f0f0a0c270f1f081f0b0c0b0f1f08371f0a0b0a09,
    0x0117]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6359 : Checked
    (route true [4, 5, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127372f3f0a0b270e2f1f081f0c08092f1f08271f0a3f2f0a27170808370e0b090a270e]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6450 : Checked
    (route true [12, 7, 9, 11, 6, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a2f1f080e092f1708370a17170a0e170f0a2f17090f17080a0c0f0f08170a170f081f0a0c0e090b,
    0x011f1f0a170f081f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6505 : Checked
    (route true [9, 4, 6, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f2f1f080a2f17082f0e0b09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6514 : Checked
    (route true [4, 5, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f2f0f1f090a2f0c091f2f080f1f092f370a0b171f092f1f17080a0b0e2f1727090a270c0d09080a,
    0x01172f27270b0809]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6540 : Checked
    (route true [2, 7, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a081f2f090f17091f27080a080c0f17092f0a1f171f09091727090a08171f082f1f0a090c0d090b,
    0x0117172f09091f170a0f2708170a171f090f0f09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6588 : Checked
    (route true [3, 1, 0, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0e0c170b371f2f08370908170f081f1708090e1f0b2f2717370908170b0927270f08170b090e0c0d,
    0x01171f082f091f3709273f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6608 : Checked
    (route true [12, 0, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f370d1f0e0b2f1f17080b1f0e08091f1f1f0a0b271f0a371f0a270e0b0927272f090b080a1f0e0c,
    0x01271708270b27082f2f1f080b37080a270e1f2f0a2f270a170e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
