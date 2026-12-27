import SPR.N8.Atlas445.Pos141

/-!
# Kernel checks of 742 closed cells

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
theorem tilePos0054 : Checked
    (route true [12, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0326 : Checked
    (route true [11, 13, 5, 7, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270a2727081f09271717080b1f090d1f270817090a0e0c083f09172f27170f080e0c27090817090b,
    0x012f1f092f271717081717080d082f091f2f0f09080a0e1f270c0f09170b]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0594 : Checked
    (route true [10, 12, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081f0a0b3f0f17081f080b171727080b171f09080d17170817080a1f170817080c091f1f0f08090e,
    0x01271f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0803 : Checked
    (route true [10, 9, 8, 11, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f170917270f090b271f0917090d1708170a2f1f170f08090b270a0e0c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1266 : Checked
    (route true [3, 9, 13, 4, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f082f272f08080e2f272708081727080b1f2f09270e1717082f090a0e0c3f27080d08172f0809,
    0x012f273f0e0c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1522 : Checked
    (route true [12, 0, 8, 9, 3, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f1f0e0e2f0b171f0f0f080e081f09270b1f3f0f0e08170f0f08081f090a1f170e17090b0e0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1554 : Checked
    (route true [3, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f2f370e082f0937272f09080e0c1727082f092f2f1f09082f171f08090e0c0d08173f1f090809,
    0x012f17092f0f1f081709]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1643 : Checked
    (route true [11, 3, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0f0b172f080d0c080f09171f0f08170a17080f0b0c270917271f081f080f0b0c27090d080f0b,
    0x01170f0f1f08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1652 : Checked
    (route true [4, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080b0e1727081f27090e0d2f0c082f1f2f171f08270d0b0e080a0b372f170908270c1727080a09,
    0x01172708171f082709370d081f3f080a270c271f09171f08170b272709271717]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1878 : Checked
    (route true [11, 6, 10, 7, 9, 5, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b2708170a091f0d2f081f17171f0d0d0f0b2708170a1f0d2f08090c1727080a0f0b092727080809,
    0x0127271717171f0d0d0f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2039 : Checked
    (route true [4, 12, 8, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f091f1f2f0b170f08170f080f0e0a0d0908172708170f08080e09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2043 : Checked
    (route true [2, 13, 11, 5, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f090f0e1f09170f0e2f0c0f08170e0f170f090b170f090c0f08370e0d2f1708090b0f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2182 : Checked
    (route true [13, 3, 11, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f080f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2707 : Checked
    (route true [13, 12, 3, 8, 11, 9, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f272f090b1f2f08171f082f0a0b092f2f2709090c272f17091f082f17080c0e0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3098 : Checked
    (route true [6, 9, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a08370e1f0d0a271f082f1f17090a270d3f0e272f09081f0d0a0b090f2f170827270a0a1f0e090c,
    0x0117270a0f170a1f3f0a1717]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3156 : Checked
    (route true [11, 6, 5, 3, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0d27172f090a17270a272f0a0e0927171f090a0d0b372f0a171f0a171f0a0e272f090d0b080a,
    0x01270f370a091f0d17170a17170a1f27090e09271717]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3476 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3558 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3620 : Checked
    (route true [4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08172f0d0b0c0d170a093f080d170a3f2f0b2f080d170f173f0d2f08170a092f080d170a370d0b,
    0x01170f17172f0d2f082f08172f0d0b172f0d2f08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3788 : Checked
    (route true [10, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f08092f080f17370d170a2f080937080b0c0d170a09370f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d170a2f08092f080f17370d170a2f080937080b0f172f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4006 : Checked
    (route true [0, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08270a092f0a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4551 : Checked
    (route true [2, 4, 7, 12, 10, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0b1f1f08170a271f08170a0b2f170b090e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4910 : Checked
    (route true [8, 2, 6, 4, 5, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a2f270a0e27370a1f270a09370d2f08371f0a271f08093f0d27080a2f270a0e0c0b27270a0d,
    0x012f170a2f270a1f081f27090a0c370e2f0f0827]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4934 : Checked
    (route true [1, 9, 13, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17091f2708171f0a0827090a1f171f08091f1f0a171f080937080a080d0c0f37271708080f090c0b,
    0x01171708370f090a0f0f1f08080f0f08170a0f090a0f0f080f0b1f08170f0a170917080a08171708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4992 : Checked
    (route true [1, 7, 10, 4, 2, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f172f0d0927080937080b0c27172f0d172f0d1f080b172f0d1f17270d091f080b0c092f080a0d,
    0x01171f172f0d1f08092f08271f172f0d091f08092f080b1f17370d1f08092f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5120 : Checked
    (route true [8, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5190 : Checked
    (route true [8, 7, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5292 : Checked
    (route true [11, 9, 1, 7, 10, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x0d0f172f0d0927080b172f0d0f172f0d0927080b0c0d170a2f0809170a2f0d0f3f170a091f0a080b,
    0x010f17171f0d0d170a092708170a1f0d0f2f370b09170a080f17172f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5424 : Checked
    (route true [7, 2, 12, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0f090a0f17081f0b170f092f0b08170f0f080b0a0d0c17171f1f0a0a0c0b0f0f080f0a270b09,
    0x010f0f080f0a0f0f0837]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5430 : Checked
    (route true [1, 4, 2, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a3f092f170a0e1f17090d0f0f0a1f091717090e1f0d080c170f081f0f081f0a1f1709080c0a0b,
    0x01170f080f0f08170a1f0f09080c2f0f080d170f091f080a171708270917]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5463 : Checked
    (route true [11, 3, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27082f2f0808271f080f0b0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5785 : Checked
    (route true [3, 6, 9, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c271f1f0e081f1f1f0908091f1f090b270f1708090f17090b0c0d081f1709172708170b2f090809,
    0x01171f090f17081f1709090f0f090b0f27080f0f080b]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos5795 : Checked
    (route true [12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0b080b0f0f080f170a08090f2f080f0f0a081f0f090f0f08170a080b17270817170a08090a0c08,
    0x0a0f0f0809080a0c170f0f080a1f090f0f083f0a0f0f08090a0f0f0a0f0f080f0f080a08170f0f08,
    0x010f1f081f170a0a0f2f080f09170b0f0f0917091717]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6121 : Checked
    (route true [3, 13, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01172f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6428 : Checked
    (route true [3, 5, 7, 9, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f2f17170b0a0c27270a270b0e2f172f08270a0c37270a172f082f0a2f0b0c0e09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6709 : Checked
    (route true [10, 1, 6, 4, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01270f2f0a0c170f0a372f0a0c17170a372f0a0c0d2f170808270e0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
