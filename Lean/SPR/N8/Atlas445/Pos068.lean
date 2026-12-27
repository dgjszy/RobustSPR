import SPR.N8.Atlas445.Pos062

/-!
# Kernel checks of 764 closed cells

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

/-- 7 leaves below the indicated path. -/
theorem tilePos0435 : Checked
    (route true [6, 10, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f091f1f08170a0937082f0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0870 : Checked
    (route true [9, 12, 8, 10, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a082f1f17090b2737090a0e1727093f270a092f1f0a1f2709370a09083f271f0a091f0e2f080e0c,
    0x01171f09270a1717092f0a0917370b171f0b0927271f080b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1054 : Checked
    (route true [12, 11, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0a27171f09090c0f0f17090a0f0f09171f090a1717091f09080c0d0f08090b27171f37090b090a,
    0x01272f0f08091f2f090f1f0a27171f09090c0d270f08080f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1067 : Checked
    (route true [7, 4, 12, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011727082f0a17170927370a0a0b1727081f1f080a1717091f1f090f0f17080a1717090c0d0a0b09]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1112 : Checked
    (route true [2, 4, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1121 : Checked
    (route true [12, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1473 : Checked
    (route true [12, 6, 7, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27171f080f0f08170b0c0f0f081f0b1f2f080c0d1f0e08172708090f1f0f17080c082f0917090b0a,
    0x010f0f17082709170e081f09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1604 : Checked
    (route true [0, 10, 1, 13, 9, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f081f0b271f08080a272f1f27080a2f0e090e0c272f17080a3f271f081f080a2f271f080a0e0c0d,
    0x011717082f1f2708090a1f1f0827]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1654 : Checked
    (route true [1, 3, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2224 : Checked
    (route true [3, 0, 1, 11, 9, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717082717170f17080c0e2f0f0f08170b171f081f170e171f080b0a0d080c090e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2357 : Checked
    (route true [3, 4, 8, 12, 7, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a2717090c1f0e27091717081f081f17080a170f080c0f09270e082f270e1f0f0808370e0a0d,
    0x010f0f08270a270e17091f0f080f0e0a370f082f0e170a0f0e08171f0817]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2402 : Checked
    (route true [5, 0, 3, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080a0e1f270827091727082f1f0808171f081f1708080b0f090a17170817093f1f080f090a0e0c,
    0x010f17080f09271f1708080f090a2727081f1708]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2633 : Checked
    (route true [10, 8, 0, 2, 4, 13, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f091f270827090a1f27091f27090a0c1f27090e27370a1f2f090c270e0d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2799 : Checked
    (route true [4, 7, 5, 3, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09170c1f0e271f08170e0d080b171f08091f2f0f09081f0f09270f09170c270e080b0f0f08090a,
    0x01271f17091f0e08172f081f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3511 : Checked
    (route true [2, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3701 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3802 : Checked
    (route true [7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4018 : Checked
    (route true [8, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4227 : Checked
    (route true [0, 9, 4, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127172f091f0a1f0c0d0f271f08370a170c0d0b1f1f3f3f0a370c2f080d0f2f372f090e0d0b0d09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4259 : Checked
    (route true [2, 4, 13, 12, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a3f2f0a0e271f17090a0d2f1f1727080a0c2f1f17090a2f1f1f090a0e0d0b2f2f081f1f0b0a0908,
    0x012727081f2f080a2f1f17090a0b1f170a270b09373f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4278 : Checked
    (route true [1, 5, 7, 2, 11, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1737091f2708080a0c0d17271708372f092f080a27270827082f2f082f2f08092f2f08080a0c0d0b,
    0x01271f17083f27080a371f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4459 : Checked
    (route true [12, 3, 9, 1, 7, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f09170f090a1717090f09270f090a081f170a1f170a092f1f0a171f08170a09080c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4535 : Checked
    (route true [5, 1, 3, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27081727092f1f081f081f1f080b3f1f081f17080b090a0e1f2f370a090c2f2717082f090a08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4955 : Checked
    (route true [0, 2, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5119 : Checked
    (route true [8, 7, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5168 : Checked
    (route true [4, 10, 9, 1, 7, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f092f080c2f080f172f0d092f080f172f0d092f080c2f080b0d170a093f080d170a3f270d2f080d,
    0x01170f170f3f092f080f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5432 : Checked
    (route true [10, 8, 4, 2, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08170f091f0f080a0c1f0e27170a08370d1f171f0917080c0a]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos5593 : Checked
    (route true [10, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090c2f271f1f08080b27090a0d2f0f081f090f08272f1f1708090b1f1708092f0f090a17080d08,
    0x080917170817090a27171708080f0f090f0f08170a081f0f09270f0a2f09080d0b2f1709091f1f08,
    0x010f0f0827171708080b0f0f]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5709 : Checked
    (route true [0, 1, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370f092f1f080a0e0f17080f17080b1f090f0f080f0f080a1f090a0f0f0817092f17090a0e0c0d0b,
    0x1f090f0f080f09370e0a0c0d0f0f09170f090a171f0a17091f1f0a17090a0c0f0f080f091f270b0a,
    0x010f1f080f0f080a0f17080f091f0f090a0c0f0f080f09170f090a371f0a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5720 : Checked
    (route true [3, 9, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f2f09081717170908091f17090b1727082f0b2f0e0e0c0d080f1708170f0f080f0b0c17090809,
    0x011727082f091f0f0e2f09171708171709080f27080b1f3f090e0c0f270817091717080e0f1f080b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5754 : Checked
    (route true [0, 8, 3, 11, 9, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c27171f090a1f0e271f0a1f170a09170f080e0a1f17170809170e1f17081f1f08092f0e0a0c0d,
    0x012f3f090f0f080f0f0809270e0a1f0f0f0809270f0f0809270e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5872 : Checked
    (route true [0, 10, 1, 9, 4, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01373f0b2f1708081727090c2717080a1727090e272f0b1f0a170e270c0d]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6206 : Checked
    (route true [4, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117172709091f2f2f371f0a09270d0b1f0c0908]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6237 : Checked
    (route true [5, 1, 10, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f271f0a1f0a08270c091f0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6411 : Checked
    (route true [10, 6, 1, 9, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f0b1f2f171f090b090a272f0b17372f1708270e0b091f0c0a081f0f172708090a0d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6812 : Checked
    (route true [7, 4, 12, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01271f0a171f091f2f090a0b171f08270a272709271f0a0a0b09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
