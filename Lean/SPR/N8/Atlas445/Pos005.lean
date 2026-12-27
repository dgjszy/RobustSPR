import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 788 closed cells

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
theorem tilePos0164 : Checked
    (route true [8, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0400 : Checked
    (route true [11, 12, 8, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x3f093f0a2f2f09082f27082f2f270808090b1f172f1f170808170e090b0e2717082f1f2708090b0a,
    0x011f270b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0448 : Checked
    (route true [11, 9, 10, 1, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f1f0f0f080a1f0d083708170b0f1f0817080f08090d0f0b1f0f08270b0f170b0a1717080d170908,
    0x011f0f08171f080f1f1709080c17080a1f0b0f1f090f2f080f080a0f0b0f0809]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0463 : Checked
    (route true [12, 0, 8, 10, 4, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f3f1f0e081f3f08090b1727271f08080b0c172f27080b0e1f27082f370b0b2727080c271f080e0a,
    0x013727081f27082f0a09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1331 : Checked
    (route true [3, 2, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f2f080d2709270f1f080d0f0f0817091f1f090d0e0c081f09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1474 : Checked
    (route true [5, 13, 7, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09081f09272f370b080a0e1727081f171708082709271f1f08080a0e0d0c0837090a0f270817090b,
    0x0117172708170f0f080e1f091f1f0e27090d0c082f092f272f1717080d0e270b171f081f0a171f17]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1569 : Checked
    (route true [12, 8, 0, 2, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c0a3709080f1f0f17080e0817090b0f2f08270e3f090f171708082f0927272f0c1709080b0a0e0c,
    0x010f27080f09170b0f17081f0e2f0b3f090e0f1f083f3f0e1f1f0b2f170e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1592 : Checked
    (route true [11, 12, 0, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08171f080b09271f08271f0a091f2708272f1f09090c0b2f1f0a37370a0b080a1f2f1f1f080a090e,
    0x012f2f37]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1760 : Checked
    (route true [7, 12, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f17090a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1942 : Checked
    (route true [8, 10, 2, 13, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x092f1f090b1f1f080e171f082727090b270e0c081f27081f0b2f0e1f1f08370b272f090c370e080d,
    0x0127270a2f0e272f091f0e0c2727]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1994 : Checked
    (route true [2, 10, 0, 12, 4, 8, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f2f080837272f08080c2f1f2708080d0e2f09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2175 : Checked
    (route true [2, 8, 11, 12, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17270e0e2f2f0f082f091f0a0c0b]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2190 : Checked
    (route true [8, 4, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a0d0e1f1f0f0f080f0b2f0f080f0b0d090e170f0f0b0f0e09170f08170f0e0f0f0e0b090d0e0b,
    0x090e27170f091f08092f170f0f08090e0f080a0d17170f08170a0917170f0f080b1708091f170f0e,
    0x011f17171f081708]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2337 : Checked
    (route true [8, 10, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717081708]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2385 : Checked
    (route true [11, 10, 0, 9, 1, 11, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f1f0f08090d0f0f0f0f09090d0c0f0f0f0f08090d0f0f1f0f08090d0c0b170a0d0809270a090d,
    0x0f0f08080f0f0f080f090d0f0a170f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b170a0f,
    0x010f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2522 : Checked
    (route true [6, 4, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0f0809270a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2925 : Checked
    (route true [13, 1, 5, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2708082f1f0b0a1f1f082f091f270837090b1f1f08270a37090a0c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3308 : Checked
    (route true [4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a3708090c0f173f3f0c0d170a090f3709080f173f2f080d170a3708090c0b0d170a3f370b0809,
    0x010f170f173f2f083f2f080c0d170a090f3709080f173f3f0c2f080d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3336 : Checked
    (route true [0, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f372f08270a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3474 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3617 : Checked
    (route true [2, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x092f0b2708092f2f08080b272717370d092f08091f270908271f37092f0b2708092f2f08080b0c0d,
    0x0117272717370d092f08091f270908271f37]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3764 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4352 : Checked
    (route true [11, 12, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a09171f080b0f0f081f0a0f0f081f0a0b0f0f082f0b090a2f17092f0b171f0b171708090a0e,
    0x010f0f0a27270a08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4443 : Checked
    (route true [2, 7, 3, 8, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f08270a2727091f0f080a091f0f08371f0a090c271f1f0a092f0c0d270e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4620 : Checked
    (route true [4, 0, 12, 8, 3, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d1f1f1f082f090a1f3727090a08271f0827080d09272708271f08081f1f2f08081f1f080d090b,
    0x011f2727080a2f2f0b0e2f27082f0e08271f081f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4623 : Checked
    (route true [5, 1, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f1f17082f09171f17080a172f0a091f1f090d0c0e2f1f08080a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5165 : Checked
    (route true [2, 1, 7, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos5438 : Checked
    (route true [8, 4, 2, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f1708270a0f1708170a090d370e0c080b170f091f080f1708170f08170a171708170a080c0b0a,
    0x0f08170a170f090e170f0f080b0f0f0809170f0f080b0a2f170a0e0d0c0f1708170a2f0f090f0f08,
    0x011717081f1708170a171f09080c2f0e0f0f080f0a0f]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5451 : Checked
    (route true [12, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080b170f090a0e0d0c0b170f090f0f1708170a0c0b0a170f090f0f080f0a0b0f0f0f090b0a0908,
    0x0f0a0b0a17170f090b0f0f0a0a0917170f09170a0c170f0a171f081f0a0f1f0b17090f170b0a1f17,
    0x011717090f0f080f0f080f0a0f0f090f0a170f09270a080d0c0b1717]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5635 : Checked
    (route true [12, 3, 1, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0f0809270a0f0f0a0f0f08170a0f0f080f0a0f1708090b0e1f081f170f080b1f090a0c08,
    0x010f0f080f090f1f080a0f0f090f0f080f0f080a080f0f08090f0f08170f0a0b17090a0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6185 : Checked
    (route true [2, 3, 7, 4, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f1f0a09270c2f0d1f1f08370b2f0a09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6263 : Checked
    (route true [13, 4, 13, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f090f0a0f0b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6281 : Checked
    (route true [8, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090b1f37270a0b0a08090c0f171f08170e172f08170e0c090d0b171f171f27082f0e090c2f0d0b0a,
    0x010f27170a0c170f2f0b1f0a09271f271f0a0b17370b0a371f3f2f1f0a0c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6440 : Checked
    (route true [12, 7, 9, 4, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f170a17170a0e0f0f08170a2f0f0a0c2f0f0a1f0f0a0c0e091f170827171f081f1f090e0a090b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6791 : Checked
    (route true [5, 9, 10, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x270a0b1f0a082f271f0a1f0a090c1f2f3f1f0a091727090a1f2709080b1f2f1f0809270a1f080c0e,
    0x01171f27170a092f1f080a0b17271708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6803 : Checked
    (route true [2, 3, 1, 0, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f09170f080a170f08170f080a0e1f270b271f090a0f0f090f17090a170f08170f080a080e0c0d,
    0x010f17081f0a0f0f08270a0e0f0f090f17090a170f081f17080a171f0a080e0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
