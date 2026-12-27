import SPR.N8.Atlas445.Pos170

/-!
# Kernel checks of 769 closed cells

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
theorem tilePos0041 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0158 : Checked
    (route true [7, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0340 : Checked
    (route true [6, 5, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717272708091f0c3f1f0c270e1727091f0d080a170e091f0c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0406 : Checked
    (route true [11, 9, 1, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117372f0d081f0b27091f0f0e2f0b17081f0f080f092f0b0d08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0587 : Checked
    (route true [4, 13, 10, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01171f092f2709092f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0714 : Checked
    (route true [7, 3, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0868 : Checked
    (route true [5, 8, 10, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117370b271f27090b09273f090a2f171f0f080b270a090e1f1f2f09270e090c171f09270c0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0909 : Checked
    (route true [1, 10, 0, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f092f092f27091f1709090d1f1f091f1709090e372709171709370a270c0d0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1344 : Checked
    (route true [4, 12, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f2f080b271f2f08170e081f0c0d1f17170f080b0a170e17170b170e0d170c080917270f08090e,
    0x01272708371f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1636 : Checked
    (route true [0, 10, 13, 2, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090e0a0c170f082f0b1f1f090a270f081717080b271f082f171f080b090e2717091f2f090e0a0c0d,
    0x0117170b170f080a0f0f080f0f080b170f08170f0f080b090e0f0f090f0f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1715 : Checked
    (route true [1, 4, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0927080d1f0c0a1f0f080f0f080b1f0c1f09370f09272f081f0e0f090a1f0c0d0f270a0f09080b,
    0x012f1f091f091f17081f090d270f09081f0f082f0a0f091708171708]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1770 : Checked
    (route true [12, 0, 11, 2, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271f0827270b090e27271708270a0e082f2f27092f170e08090c0b1f2f092f27091f37090c0b0a0e,
    0x012f270b27081f1f080b2f17080a3f2727082f0a092717080c271f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1892 : Checked
    (route true [13, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2295 : Checked
    (route true [3, 4, 12, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f2f09081f170909]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2314 : Checked
    (route true [6, 5, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270f080a0c0d1f171f0827091f0d0c2f1708081f271f2708081f09270d0c2f080a0927170f08090b,
    0x012f2717080a2f2f27082f0e09271f082f092708271f080b371f080e0a0c1f1f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2944 : Checked
    (route true [3, 8, 9, 4, 13, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170b271708270a0d0e271f082f1f081f0b271708270b0a0e270f0a2f17082f0b271f090a0e0d0c,
    0x01270f082717]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos3003 : Checked
    (route true [12, 3, 2, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37090f0f08170f081f090e0b0d0a1f17080f0f08170b17080e1f170e0f0f080f0f080e0b0a080c0e,
    0x270a08090c0e17170837171f0a08091717080f1708091717080b0f0f080f092f0f0f08080b271708,
    0x011f0f0f080f17080f0f081f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3338 : Checked
    (route true [0, 3, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3876 : Checked
    (route true [4, 3, 5, 9, 12, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4,
      10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080f17370d170a092f080c0f17370d170a2f080937080f17370d170a092f080c0b0d170a3f0809,
    0x010f170f172f0d170a270809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4144 : Checked
    (route true [9, 13, 4, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0a2f08270e2f2f091f1f090a270f082f0a0c171f09171f090a172f090c270e0d3f270a080b09,
    0x012f1708372f0a2f0c0b3708370e2f17]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4344 : Checked
    (route true [1, 9, 13, 4, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17091717080a08371f17080a2f27092f0b0c1f1f08370a371f0a0c2f17080e080d2f2f1f0b080b,
    0x01270f091717080a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4697 : Checked
    (route true [5, 3, 1, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f0b1f0f0b0a2f1f0a1f2708171f080a082737370a080b0f0f081f0a092f0f0a370b17090a0c08,
    0x012f0f0f081f0a17090c1f0b171f0f0a170b0c0a170f0a0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4751 : Checked
    (route true [0, 9, 4, 7, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f270a0c1f170f08091717090a271f0a0c0e0d0b271709170f090a2f1f092f090f170817090a0b09,
    0x011f2709171f090a1717090f27080a170f090f0f080a170f081f0a0c0e1f37091717090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5345 : Checked
    (route true [11, 9, 1, 7, 10, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x1f08170a170d3f0f0a2f0d080f2f17370d0f2f170a090b0c170a092f08170a270d0f3f09170a080b,
    0x0117171f0d0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5368 : Checked
    (route true [1, 10, 9, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f0a2f1f1f17080a27091f1f090d0a0c2f1f2f0a2f091f0d0a08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5618 : Checked
    (route true [9, 11, 7, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f0f17081f091f1f091717090b0e0827170909]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5628 : Checked
    (route true [11, 6, 5, 3, 8, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717090e0f0f08370c0f0f080f0f080b0e17170f0c2f0b092717170f0b081f1f0b0c090e0d080b09,
    0x0f080a0e082f1717090a0f0f081717090a0e1717081f170837080a2f0f1708271f0a0a090e080d27,
    0x011f170e171f080b171f090f0f0f080a0e0f0f080f0f080a0f0f080f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5776 : Checked
    (route true [4, 5, 0, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171709272f0a081f2f08371f0908093f1f171708080b17170817170908090a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5919 : Checked
    (route true [7, 3, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f172f080c2f2f092f0c0e2f0b]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5963 : Checked
    (route true [4, 0, 12, 6, 2, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01271f081f17081f2f080b2f0c092f1f270b090a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5965 : Checked
    (route true [7, 12, 6, 2, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01271709171709370b1f1f092f0b0d0e1727081f090a370b3f2f0a1f27090b0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6060 : Checked
    (route true [2, 11, 12, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0137270f0b091f1f0908270b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6080 : Checked
    (route true [10, 8, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x2f1f081f081f0b0f1f09370b1f370b080a371f0b271f0f080b0a0e27271708370b092f17080e0c0d,
    0x011f0f08170b2f0f080f0f080f0f080b090a0f1f09170b172f09080e2717081f17081717080b090c]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6453 : Checked
    (route true [9, 11, 13, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17082f0a1f170a1f2f08171f080a0c090d0b37170a170f08370a0b372f0a1f2f09372f0a0e0b0d08,
    0x012727083f270a0927170a1f170a091f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6685 : Checked
    (route true [12, 10, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08170f080a170f0a1f0f080b172f090f0f0a0b0f0f0a0f0f0a0b090d0c171709172f090b080a0c0e,
    0x010f0f080f0f08270f0917080a0c0f0f0f080a0f270e1f080f0f080b0f0f]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos6873 : Checked
    (route true [6, 5, 10, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170a170f0a0f17090e09170f0a370e170f08170f0a0b2f0f0f080a0e090d1f270a17170a0e080a0c,
    0x170a0f0f0a0e17170a0f0f08271f080b0e090d0f0f0a170f0a0b080a27371f1f0b1f0f080e0a0917,
    0x010f1f0a27170f080a0f0f080b091f270a1f1f0a0917]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
