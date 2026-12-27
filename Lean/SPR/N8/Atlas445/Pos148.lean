import SPR.N8.Atlas445.Pos142

/-!
# Kernel checks of 713 closed cells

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
theorem tilePos0125 : Checked
    (route true [12, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0137 : Checked
    (route true [12, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0475 : Checked
    (route true [9, 3, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b082f273709080e0c2f3727091f27082f090e081f3f2f09081737090e0c0d080f371f09170b0809,
    0x011f27171f09271f092f091f0b0e081f3f270917]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0867 : Checked
    (route true [12, 9, 1, 10, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117170b170f090a0f170b170f090a0e2f1f0927170809273f0b0a371f0a1f08170f09370a090e0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0968 : Checked
    (route true [0, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0999 : Checked
    (route true [11, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f0f08091f081f171708271708090c27082f080b2f171f09090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1562 : Checked
    (route true [13, 11, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b272f1717080a080e0c1727081717081f0b1717082f0b0e0c0d080f2708090a0f172708081f090b,
    0x01173f082f0927370a172f08272f0a1f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1564 : Checked
    (route true [3, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727170917091f0f27080e1f091f1727082709270908171f1f09082f1f09090e0c0d081f170909]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1594 : Checked
    (route true [12, 7, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27082f0908172f081f090b0a371f27090a0e271727080937171f08092f272f09080b0a1f2f090e0c,
    0x01371f091f2f081f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1646 : Checked
    (route true [2, 8, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f17081f09171f090c2f17082f0c0d0e1f1f171709170a0c1f081f1f0b1f080d0e0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1678 : Checked
    (route true [5, 6, 0, 8, 3, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3709081f0f09171f081f0e3709080d1f2f3f0c2709080b1f1f270e082f09272f3f0c1709080b0a0c,
    0x011f17272f0f1f080c0d0e0837170b0a2f09171f080b1f2f2f0e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1912 : Checked
    (route true [2, 13, 11, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f081f0b37270b27270b270e0c08272f08272708270e080d273f08092f272f0d1f09080b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2154 : Checked
    (route true [7, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171709170f0b172f270e080c1f0f0f080e0f0f0817090f0f0817090e0c0d0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2201 : Checked
    (route true [13, 12, 10, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0b0f0f0f08080f27080b0c09170f0f08171f09090e0f0f091f17080f1f0b170f0908090e0c0a,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2208 : Checked
    (route true [1, 10, 11, 5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17081709]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2981 : Checked
    (route true [0, 9, 4, 6, 12, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0809170f080a0e0f17091f0a171f1f08090f17090a0c170f170809170f080a1f1708270a0c0e0d0b,
    0x01170f081f0a1f170a0e170f08370a0f0f0f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3220 : Checked
    (route true [1, 5, 7, 4, 5, 5, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f092f2f0937090c2f083727080b372f093737092f080c2f082f1f0827080b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3485 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3570 : Checked
    (route true [8, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f092f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3737 : Checked
    (route true [11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f0d370b2f080c0d170a0937080d170a3f2f080d170f17370d170a2f08092f080d170a370d0b,
    0x01170f17172f0d370b2f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3790 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f08092f080f17370d170a2f080937080b0c0d170a09370f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d170a2f08092f080f17370d170a2f080937080b0f172f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3923 : Checked
    (route true [3, 4, 9, 7, 1, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f082f080f172f0d170a2f08092f080b0c0d170a09370f0a080d170a0f3709270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f080b0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4022 : Checked
    (route true [0, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08270a092f0a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4612 : Checked
    (route true [5, 10, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f370a372727092f1f090a0e0c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5101 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17370d170a2f080937080f173f0d2f08170a0937080b0c0d170a093f080d170a173f270d2f08090d,
    0x01170f170f17370d170a2f08092f080f173f0d2f08170a0937080b0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5121 : Checked
    (route true [8, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5122 : Checked
    (route true [8, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f082f1f08091f1f09080a172f1f080a080c2f271f081f080a2717083f271f08092f080a0c2f080b,
    0x012727270927080a2f082717082f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5193 : Checked
    (route true [3, 9, 1, 7, 11, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170f170f0f170a090f0f170a090c172f0d3f2f080c0b0d0f08170a090d0f08170a3f2f080d0c,
    0x01170f2f170f1f2f09090f3f090b0d0c170a2708090d170a2f083f2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5195 : Checked
    (route true [8, 7, 11, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5317 : Checked
    (route true [10, 4, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x370d170a092f080f17172f0d0d170a2f08090b0c2f080d170a370d17370d0a090f1f2f08091f0a08,
    0x0117170f17370d170a092f080f173f0d170a092f080b0f17]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5455 : Checked
    (route true [3, 0, 12, 4, 9, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a270f09091f1717090a0f0f0a09080a1f17081f3f0a171f0a090a0e0d0c270f2f0f0f080a0c0a09,
    0x010f170f0f080a0a1f0f090f0f0a17090a1f170817170a1f090a0e170f09171f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5512 : Checked
    (route true [6, 11, 9, 5, 3, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f271f090b172f090809]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5610 : Checked
    (route true [13, 5, 3, 8, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0908090a0e0f2f090f0f170f08080f0f0f08080b090f17080f0f081f0a170f08170908090a0e0c,
    0x011f0f0f0f08080f0f080f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5841 : Checked
    (route true [12, 4, 3, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f080f0a0f0f08170f080f0f090a0c0b0f0f0a0f0f080f0f080a0b271f271f090b0c08090a0e,
    0x0f0b090e0f0f080f0f090a0f0f08272709170f0a0b0c090a0f0f0a0f0b0f0f0a1f080f0f0f08080b,
    0x01170f0f0a0f0f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5929 : Checked
    (route true [5, 1, 9, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x27270809080a172f080b272f080c2f2f080e371f0827372f081f2f08272f0b080b090a370c1f0e08,
    0x012f272f08092f2727080927]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6659 : Checked
    (route true [10, 8, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090b173f0b0a271f1f170a0b091f0e1f0f1f090b0a17172f17080b091f081f271f0a0b0a370e0d0c,
    0x012717270f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6750 : Checked
    (route true [7, 4, 12, 2, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171727090b171f090a27171f09172f081f0a0f1709370a0d0c0b17171f090b0a09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
