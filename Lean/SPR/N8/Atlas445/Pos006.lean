import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 809 closed cells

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
theorem tilePos0172 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0476 : Checked
    (route true [5, 0, 1, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2709172f0817090b1f2f082f17090b0c271f08371f090b2f0e1f1f080c0e27270b2f091f2f0b0c0a,
    0x012f1f270808]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0561 : Checked
    (route true [11, 13, 12, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0c0d0e2f27091f0f0e3f370e0d0c08170f0f080f080e0a091f1f1f170f080c1f1f0f080c0a08090b,
    0x011f1708272f270b0917170f080b0a0e1f171717080b172f08171708]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0766 : Checked
    (route true [5, 0, 4, 9, 8, 5, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08371f0b080c17091f0a270b2f2f27082f0d0c1f0a170b271f170827090c170a2f0b083f2708090e,
    0x011f1f082727]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1393 : Checked
    (route true [7, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271709270b2f1709170b27270927090c0d2709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1634 : Checked
    (route true [6, 2, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270e2717093f0a2f3f0c1f0a08270e2f1f0b1f0e2f2f17090c1f0f081f0f08270a0c0d1f0e080b09,
    0x0127270a1f370c0b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1817 : Checked
    (route true [3, 0, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f171708091709]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2052 : Checked
    (route true [10, 2, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f091f091f09170f0827091f0e1f170f080b1f0e170f080f0e0c0d370908]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2056 : Checked
    (route true [12, 8, 0, 3, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1717081709080f171709081f090b0f0f081f091f1717080f09080b0a1f27082f09371f080a0e0c,
    0x011f170f0e0f17080a1f09080f270f0b0817090b2f172f0b1709081f0f0f080827090a0e]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos2194 : Checked
    (route true [6, 3, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d1f170c0f0f080e0f0f080f0e081f0f0f080c170f080e170f080f0e080d1f170f0e0e0b090c0d,
    0x080d172f0f080e0b090c171717080e0f0f080f0f0817080e170b09170f080f0f080e1717080f1709,
    0x01171f082f170f080e170b09170f080f0f080e0f0f08270e0f0f0e0837270f0e08170f0e]) (n := 100)
  decide +kernel

/-- 68 leaves below the indicated path. -/
theorem tilePos2383 : Checked
    (route true [3, 0, 9, 1, 11, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f09090c0b0f0f1f0f08090f1f0f08090c0f170f08090f1f0f08090c0b0d081f0a09270a090d0c,
    0x08090d0c0b170a0d0809270a090d0f0f0f08080f0f090f0f0f0f09090f0f0f09090c0f0f0f09090f,
    0x0f0f09090c0f0f090f0f0f09090c0b170a0f0f0f0f0f08090d0f0f0f0f08090d0c0f1f090f0f0f0f,
    0x010f0f0f08080f0f090f0f0f0f09090f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2390 : Checked
    (route true [3, 8, 11, 7, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a0d1f27092717090a17270a1f17090a0e172f0a2f1f090a172f0a2717080a0e0c17170a0d08,
    0x01170f091f0f090a170f09170f090a0e171f093717090a0f1f090f17090a0e0c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2412 : Checked
    (route true [1, 11, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f09270a0f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2486 : Checked
    (route true [0, 11, 9, 12, 3, 13, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a270e17273708092f0c271f081f08270c0a3f270a0e2737270a092f0e0d0b]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2532 : Checked
    (route true [1, 0, 9, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27082f0a2f270a27090b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2758 : Checked
    (route true [4, 9, 13, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f372f0a09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3070 : Checked
    (route true [9, 4, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270b1f1f1f08270e0a1f1f2f0a0a08172f0a0d2f1717080927270e083f0d0b09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3324 : Checked
    (route true [7, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a080b0f173f2f083f2f080c0d170a090f3709080f173f3f0c0d170a090f3709080b0c0d170a09,
    0x010f170f173f2f083f2f080c0d170a090f3709080f173f2f080d170a0937]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3383 : Checked
    (route true [0, 11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3483 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3769 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3911 : Checked
    (route true [3, 11, 9, 7, 1, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f082f080f172f0d170a2f08092f080b0c0d170a09370f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f080b0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4494 : Checked
    (route true [8, 4, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17091f0f080b1f081727091f082f17081f1f0a090f17090e1f17170a090d2f1f17080a080b0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4780 : Checked
    (route true [11, 0, 5, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x272f1f1f0827090c0a273f1f17082727080e0c0a080d271709272f370a0a0809271f27082709080b,
    0x012717091717171f080a0c2f371717082f090c0a0e08]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4793 : Checked
    (route true [5, 3, 8, 2, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f083f3f090a1f370a0c1f2f0a0e2f1727090a370c3f0e08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5129 : Checked
    (route true [2, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17173f091f08173f091f080c3f0b27080d09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5172 : Checked
    (route true [2, 1, 7, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5666 : Checked
    (route true [8, 2, 11, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090b1f080a0f170a0f0f080f0f080f0f08080b1717080e090f17092f0f17082f080b090a0c0d0b,
    0x27170a090c0d0f1f09171f090a170f0f081f0809171f1708090a0c0f17090f0f08090f0f08081f0f,
    0x010f1f09270a0f1709170f080a2f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5701 : Checked
    (route true [12, 3, 0, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e1717080f1708090c0f0f080f0f081f0a0b27170f0908090f0f083f090e1717080f1708090c0a,
    0x010f0f09170f27080b08271f0f0908090f17080f0f08]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5708 : Checked
    (route true [8, 10, 9, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0f08090a27170f080a0c1f171f08092f0c1f1f081f2f08091f1f080c0a271f17080a0e0d08,
    0x0f0f0837090a1727090e27170f08092f1708271708091717090c0a27171708090e0d1f0f0f08090f,
    0x01171f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6477 : Checked
    (route true [12, 0, 9, 11, 1, 5, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f0a1717090f17080a091727081f0a271708370a0e0f1708170a170f0a171708170a0c0e090b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6551 : Checked
    (route true [8, 3, 7, 11, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117270a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6563 : Checked
    (route true [7, 1, 9, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f17172708091f0c0a1f0d172f09270c270d0b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6736 : Checked
    (route true [10, 8, 0, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x171709090a2f27170a09172f090a0e17171727090b09171f170a090a172f0f0809173f090a0e0d0c,
    0x012f0f2708090f17080a1f0f1f090b0f27090a17170f080b1f0f080a0e0d172708170f27080b091f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos6814 : Checked
    (route true [8, 0, 11, 12, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080a0e0c0d0f170a0f0f080f17080a0c0f0f080f17080a0f270a0f0f080f0f080a0e0c0d0a0b,
    0x0f1f090c1f27090a0f0f08170a0f0f090f0f08170a0e0c170f0a0f0f08170a0e0f0f081f0a170f08,
    0x010f0f09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6914 : Checked
    (route true [5, 10, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x27090a0e272f09171f091f1f0909080f1709171709090a2f0f0827270909170f08170f08090a0e0c,
    0x010f0f0927090f1f0b1f170909080f0f090f1f08090a1f0f080f0f08090f0f09080f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
