import SPR.N8.Atlas445.Pos088

/-!
# Kernel checks of 765 closed cells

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
theorem tilePos0014 : Checked
    (route true [2, 5, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0019 : Checked
    (route true [8, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0672 : Checked
    (route true [7, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0697 : Checked
    (route true [2, 7, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09171f0827090b0c2f1f0b2f09271f081f1708090e2f270a2f090b1f1f082f091f2f0827090b0c0d,
    0x012727081f09171708170f08090e271f0a27090b3727]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0713 : Checked
    (route true [9, 8, 0, 3, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272709372f090e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0853 : Checked
    (route true [0, 8, 10, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f09370a172f090c2f17080d2f0a270e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1218 : Checked
    (route true [7, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1241 : Checked
    (route true [4, 13, 12, 7, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717081f2f08092f1f170808171f08091717080c171f09172708090b0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1244 : Checked
    (route true [9, 11, 13, 12, 7, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f1f270908172709170c0e1f1f082f0e0d081f3727090809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1272 : Checked
    (route true [13, 4, 12, 7, 9, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27082f081f1f08271f080a270e0c270d3f09080a371f1f082727082727080e0c1f0d08173708090b,
    0x01272708171f08091f2f08171f081f0b270e0c1f1f080d270927]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1368 : Checked
    (route true [7, 3, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f092f0b2f27090e2f371f09082727090e0d2f170909]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1532 : Checked
    (route true [6, 4, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717082717091708271f090a092f17081f1f080917080b270e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1810 : Checked
    (route true [13, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x273f272708080e1f0c171f080b090c0e1f1f1f08170b2f27170808092f1f0a2f27092f0b090c0e0a,
    0x01272f3f0c17171708082f0f1f080a1f1717081f0a170b0e080d091f0b27]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1906 : Checked
    (route true [5, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1727080b2f37080e2f17082f271f080809271f2709080b2f1f081f2708092f2f2709080b0a3f0e0c,
    0x01272708171f0809272f082f090a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2072 : Checked
    (route true [12, 8, 10, 13, 11, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e090c270f080f0e0f08170f09170e170f09270e0d0f080b170f090e170f09170e0f08170e0c0a,
    0x010f0f08170f081f0e0f0f080f080b09271f0b0f080e170f0f08170b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2088 : Checked
    (route true [13, 4, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f27270908370c3727090f0f080e270c0a0d1f271708170a09172709170a0f08270e1f0c0d080b09,
    0x012f17081f37370b090b2f2f08171f082f0a0d171f0908271f1f09081717080f1708090a]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos2197 : Checked
    (route true [11, 2, 6, 5, 10, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09170f0f08081f2f170c090e170f0a0f0f081f0a0e090d0b0f0f080f0e170f0e0f0f08170e0d0b08,
    0x0f0f080f0f080a0f17090f0a0e170f0f080e0f0f080a090d0f1708170f080f080e0f0f080f17080e,
    0x010f0f080f17090e0f0f080f0a09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2245 : Checked
    (route true [11, 8, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f081717080f0f080f0a090a170b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2439 : Checked
    (route true [6, 12, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27270a1f2f092727080a2f270a0827270a0d0b27270a0e093727272f090b2f17080e090a2f17080c,
    0x0137]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2748 : Checked
    (route true [9, 7, 12, 10, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09171f081709171f08170a171f0809081717091f091f1f08270a1f0f0909080d0b0e272f082f090c,
    0x01171f08370a0f1708170a2717091727080a080b1f2f08171f08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3021 : Checked
    (route true [1, 2, 4, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717092f1f0a082f17093f2f0a080b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3199 : Checked
    (route true [11, 5, 5, 10, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0927081f08172f172f0d172f0d172f0d0c0b172f0d172f0d0b0a090d2f08170809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3443 : Checked
    (route true [13, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3564 : Checked
    (route true [10, 4, 9, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3700 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3801 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4011 : Checked
    (route true [10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a093f080d170a3f1f0d27080d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4153 : Checked
    (route true [5, 7, 8, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272717081f1708091f17080d0a2f17080e371f27091f08092f1f1f08090b1f0e0c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4615 : Checked
    (route true [13, 9, 4, 12, 10, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f091f1f0a0b370d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4640 : Checked
    (route true [12, 0, 3, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08370a093f170a3f170a0b0f1708090a1717080f1708270a0b17170809270f17080b27090a0c,
    0x0117170a171f082f0a08171f081727081727080a080b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4948 : Checked
    (route true [10, 1, 6, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0f0e0c080a170f0a1f2709081f0f09171f080a1f1f080e1717091f0a2f081f0f080e080c0a0d,
    0x010f1708171f0f090a0c1f171708170a0c0a1f2f0f080a1f1f090a080f1f0f091f27170f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5124 : Checked
    (route true [13, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f090a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5232 : Checked
    (route true [3, 9, 1, 9, 1, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f0f0a083f083f0b0f0a090f270f2f0d080f2f09080f2f090b0f0a090c0f1f091f0b08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5344 : Checked
    (route true [4, 9, 1, 7, 10, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x1f08170a170d2f370b0f0a080f17172f0d17370d0c0d170a092f08170a270d0f172f0809170a080b,
    0x0117171f0d0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6339 : Checked
    (route true [0, 9, 11, 12, 1, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f080a172709171f090a0c171f09171f090a271f170a090c0e0917270927370a373f0a0e090d0b,
    0x012f372f0a27270a0e1f1f0a0d0927270a2f0c1f1f08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6559 : Checked
    (route true [10, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f0a0b091f2f270a090a0e27172708370a09171f1f0a090e0c172727270a0b0f27090e09270c0d,
    0x011f1f1727090b091f2f081f2f082f1f1f0a090b0908172f082f172708270a0b090a1f1f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6930 : Checked
    (route true [7, 2, 11, 12, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080f0a0f0f08170a0c170f17080a170b0b0f1f080f0a0f0f092f0a0c0f17090f0f0a0c2f0b0b090d,
    0x010f0f090f0f080a170f0f090a0b0f0f0a0f0f0a0c17170a170b0b090f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
