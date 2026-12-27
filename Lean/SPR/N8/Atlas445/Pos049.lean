import SPR.N8.Atlas445.Pos043

/-!
# Kernel checks of 811 closed cells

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
theorem tilePos0191 : Checked
    (route true [9, 4, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0265 : Checked
    (route true [8, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0325 : Checked
    (route true [4, 13, 5, 7, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127171f080e270f170b08170e2f09170c0817170809271f2f08170c0827090b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0559 : Checked
    (route true [6, 12, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08091f27080f1f0827270b082f172f080c171f170b0b080a090b1717092f2f0f08172f090a090b0c,
    0x012f17081f0a1717082f0c270a0f0f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1151 : Checked
    (route true [8, 0, 2, 5, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1178 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1228 : Checked
    (route true [7, 10, 8, 4, 7, 12, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727081f0b2f271f0a081f2f083f0a0c0d2f370b270c0e2f091f1f080f092f0a1f0f080e0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1585 : Checked
    (route true [8, 7, 10, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a27270a0e2f1f1f080b1f1f17080b0a1f17080e0c2f2f1f080b1f2f0b0a2f0e37370a170e0c0d,
    0x012f3f1f3f080b092f1f270b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1681 : Checked
    (route true [7, 8, 3, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1709]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos2070 : Checked
    (route true [1, 10, 13, 11, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0e082717080f0f080c0f09270e2f0f0f08080f0f080a1f0f080c1f09170f080e0d1f0f0e080a,
    0x080f0e0f0f08090c270f0f08170b082f09170f080f090e170f0817092717080b170f080e0c0d2f17,
    0x01270f0f080f0e0827091f0f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2217 : Checked
    (route true [8, 4, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717082f0b2f27171f080b090e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2376 : Checked
    (route true [7, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09272f0f090a271f17090a0e0c2f2709081f17080d0b2f1f09270f090a171708270a1f2f090d0b09,
    0x012f1f0f090a3f2717090a3f1717090a0e0c372717090a08271f080d2f17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2542 : Checked
    (route true [4, 0, 10, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b09270e2f170a170e271f081f0e2727080d0b09171f0f090b2f0d08270f082709270e17080a2f0e,
    0x012727371f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2709 : Checked
    (route true [4, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717082f1f1f08081717080e0b170c272f0809272f082f090a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2756 : Checked
    (route true [10, 7, 11, 9, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a1f171f08091f0c1f2f090a1f17082f0a270c0d2f1f0a0e09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2902 : Checked
    (route true [11, 7, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f1708080f0f080a1f3f170a080b0f0f0a09171f081f0b0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2928 : Checked
    (route true [11, 6, 1, 12, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0127272f08080f1708091f2f370a080b2f2717090837270a1f090b0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2946 : Checked
    (route true [11, 13, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17083f0a2f170a0b1f17080f0a170b092f0f0b0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3391 : Checked
    (route true [3, 5, 9, 7, 1, 4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b2f083f27083f27080b2f080c0d170a090f3709080f173f3f0b3f3f0b0c2f080d170a3f08090c,
    0x010f173f27083f27]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3444 : Checked
    (route true [0, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f2f093727080b2f0d270a092f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3479 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4051 : Checked
    (route true [11, 9, 1, 9, 0, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x09090c2f0d0b080f0a090f2f0f0f090f0a0f0f0f09090c0f0f090f0f0f09090c0b2f0d08170a090b,
    0x010f3f0f0f0f09270d090f0f0f09270d090c0f0f090f0a0f0f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4280 : Checked
    (route true [12, 7, 2, 11, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f091f0b1f09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos4471 : Checked
    (route true [1, 3, 7, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17172f090a090f1f0a0f270a09171f1708090d0837270f27090a0917170a171717090a09080c0a0d,
    0x091f1f27080a170f0a09080a1f170f080917170a27270a09272f0a2f171f080a09080a0c17172f0a,
    0x010f0f091f2f0a0f0f0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4624 : Checked
    (route true [0, 12, 1, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0917270a0f170a082f17080d1f1f17080a171f0a0817270a0d0b17170a1f1f0a0b2717080d090a0c,
    0x01271f080f170a172f0a0b1f17080d272708090a272f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4646 : Checked
    (route true [8, 11, 2, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09082f270a0e1f27081f0a2f270a0e2727092f0a271f0a0e08272709370a272f092f0e2f0c080d0b,
    0x01371f0a1f2f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4721 : Checked
    (route true [3, 8, 9, 11, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x372f37370a0c0e17170a1f2f082f2f0a0a0c171f081727080a2f270a370b372f0a2f0b0a0c0e080d,
    0x011727083f170b2f3727170a0a0c2f0b0e08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4770 : Checked
    (route true [3, 8, 6, 9, 4, 5, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c08372f0a2717090a0f1f090f17090a0c271f082f091f1f0827090a171f170809173f090a0c080d,
    0x010f17081f0a0f0f092f0a0c172708270927170a0a3f171f08091f27090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5229 : Checked
    (route true [12, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5458 : Checked
    (route true [11, 9, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f1f090a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5567 : Checked
    (route true [2, 4, 5, 0, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f0a0b0f1708170a0f0f080f17080c0f0f080a37090b0d09170f0f0e0b08370f0f08090f080e,
    0x0f0827171708091f080b2717081f0a1717270809270f080a1f1f170809270f080a0c0b0d0f0f080f,
    0x0117]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5793 : Checked
    (route true [11, 0, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0f080a0f0f08090f0f080f090b170f0a27170a0b0f0f0a090a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6196 : Checked
    (route true [8, 5, 3, 9, 7, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f2f0b09272f0b0a1f1f081f2f090b1f1f0b0a08273f2f0a2f2708371f0a0b08090c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6386 : Checked
    (route true [11, 7, 12, 10, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f271f080b271f1f090b09081717091f1708170f08090b271f08272f090b080a1f2f092717080a0e,
    0x012f271f0a0b1f17082f170a0b09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6622 : Checked
    (route true [8, 9, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f270f08270c0a170e1f0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6688 : Checked
    (route true [7, 2, 4, 5, 10, 7, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a0f17091717090b0c0f17081f0b092f171f090a270f27090a0c171f0a1f170a171f0a0b0c090d,
    0x0117]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6769 : Checked
    (route true [10, 1, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09170f080a0f17090e0f0f090f0f090a0f0f09270a08171f090e0c0d170f08170a1717092f0a0c0a,
    0x010f0f08170a0f0f080e170f080f0f080a2717080e0c1717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
