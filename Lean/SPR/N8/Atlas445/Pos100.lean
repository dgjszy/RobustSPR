import SPR.N8.Atlas445.Pos094

/-!
# Kernel checks of 838 closed cells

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
theorem tilePos0029 : Checked
    (route true [2, 4, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0187 : Checked
    (route true [8, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 78 leaves below the indicated path. -/
theorem tilePos0255 : Checked
    (route true [11, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d09080a0c0d08090a,
    0x09090a0c0d080a0c0d09080f0f0f0f17090f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c,
    0x08090f0f0f0f0f0f0f0909080f0f0f0f0909080a0f0f0f0f0f090f0f090f0f0f0f090f0f090f0f0f,
    0x010f0f0f0f0f0f0f0909080f0f0f0f0909080a0f0f0f0f0909080f0f0f0f0909080a0c0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0614 : Checked
    (route true [2, 8, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f0f08272f1f08091f27093f1f08170f080e090d0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0817 : Checked
    (route true [9, 11, 7, 12, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170f1f0a0b17270f270a0d0b091f2f17081f090b0a0c27080d0b172f27170f0b0d1f090b0f080b09,
    0x012f370c0f0f09171f17090b0a372f3709370a0b0c0f08171f091f1f1f0927090b0a]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1229 : Checked
    (route true [11, 7, 12, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f080f0e0817090a172f081f171708080f0f080f0e1f17080d0c1f09170f081f0e0a080b1709,
    0x0e0f0908372f0a17091f17080f0f08080f090f0f080e1f17081f081f09170f080e0d2709080c2f1f,
    0x011f0f09171708170f08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1289 : Checked
    (route true [4, 12, 7, 2, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08372f1f09080b1f0c272f0809]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos1668 : Checked
    (route true [6, 5, 10, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27091f090b0a1f3f0927081f27091f0f080e1717091f0e0d170f0e080b172f0927270917080b0a0c,
    0x090d0f0f0e082717090f0f08170c0e1f0f08171f090e0d0f1727080e090f170e080b171f0e0f0827,
    0x01270f08170e0f0f0e092f170e1f2708]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1824 : Checked
    (route true [1, 2, 6, 10, 7, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f0f0908]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2111 : Checked
    (route true [9, 12, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f1f080e27171708080c0d09080b3727083f1f1708080b0e091f2f27080f1f081f1708080b090c,
    0x01171f083f0e0f17080f0f0817090a271717081f1f081f1f080a0d0908371f0f1708270e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2177 : Checked
    (route true [10, 9, 8, 11, 12, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270f08090c0e1f1f0b0f080f0f08170f0f080b09170f080f080a1f0f08171709270a0b17080c0e0d,
    0x01172f090f0f08270f17080b0917]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2294 : Checked
    (route true [9, 10, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1717093f09081f170909]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2331 : Checked
    (route true [3, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2589 : Checked
    (route true [12, 3, 0, 13, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080b0917170817080e0a3f2f1f0a2f2f1f0a0b0809271f080e2f272f170a0b091f17080e0a0c,
    0x011f17080f2f080f0f083f0a0b09271f082f080e0f0f0817]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2856 : Checked
    (route true [10, 8, 2, 11, 7, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f0a170f09270a37170a0e082f1f092f091f1709171f080a1f1f0a0e080d]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3111 : Checked
    (route true [12, 3, 9, 1, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2708270a1f09170f09171727080b081f27080a172708090c2f2f1f0f0817090c2f0a0b170808]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3127 : Checked
    (route true [9, 4, 0, 12, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080a1f370a081f0f17080a3727092f0e0c2f3f1f090a0d2f1f3f09270e0a080b092717270a0b0e,
    0x011f1f17080a2f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3313 : Checked
    (route true [12, 9, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3669 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3820 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d170a2f08092f080f17370d170a2f080937080b0c0d170a093f080d170a0f3f092f0d2f080d,
    0x01170f170f172f0d170a2f08092f080f17370d170a2f080937080b0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4059 : Checked
    (route true [0, 11, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0f0f09270d0b080f0a090c0f2f0f0f09270d08170a090f2f0f0f092f0d08170a090c0b1f0a092f0a,
    0x010f0f2f0f0f092f0d0f0f09270d0b080f0a090f370f0f09370d1f0f0a0f0a0c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4485 : Checked
    (route true [2, 1, 0, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f09170f09170f090f0f08090c0f0f081f0a170f0a1f0f09090f0f09170f080a0e0c0d0b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4497 : Checked
    (route true [0, 5, 8, 3, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f2708090f0e1f270a1f17082f270a0b09272f1f17080a090d1f0e0a37172f1f08090a170e0c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4499 : Checked
    (route true [0, 12, 8, 3, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f2f090a170e373f0a1f1f091f1f0908093f0e0a171f1f08090f0e2717082f270a09270e0a0c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4532 : Checked
    (route true [2, 12, 3, 13, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f270b270a1f1f08092f2f080c0e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4538 : Checked
    (route true [8, 3, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f09082717080e0937271f081f1f0808271f080e090b2f1f080c08172f370b271f080809170c0d,
    0x01371f2f081f0b2f2f1f270b09270c0a08092f0c371f2f1f080a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4578 : Checked
    (route true [7, 2, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0b1f1f090a272709270a0b2f1f091f0a370b09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4599 : Checked
    (route true [8, 0, 9, 4, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270c17171f08091737090a172f090c172f091727090a171f090c0e2f171f0a092f270a0e3f0c0d0b,
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4863 : Checked
    (route true [4, 5, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270f0808270d09171f0a171f0a1f17081f17090a090e272717080a1f2f0a0908273f090d0b0a090e,
    0x01170f1f090a0f0f170a0a1f27091f1f08170f0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5003 : Checked
    (route true [0, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5443 : Checked
    (route true [10, 4, 9, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f09171708270a171708370a0d0c1f0e080a0f0f17080a270f0a170f08170a171708370a080c0a09,
    0x01171f1f1f080c0a0f0f0a1717080f0f080a17170a0f0f0a090d0c370e1f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5523 : Checked
    (route true [9, 13, 11, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27170f080b083f0917170827090c0d1f0f0f0809081f2f1f1709170c0d081f090f0f090f0e080b09,
    0x012f2f1f082f1f080f1f08170f0808170f080c0b0d090f1f08170927]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5881 : Checked
    (route true [3, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5992 : Checked
    (route true [1, 0, 10, 2, 4, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f091f1f090a2f272f09091f0c0d2f0b271f081f1f080a270b2f1f081f080c371f08270b2f0c0d0e,
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6249 : Checked
    (route true [2, 7, 6, 4, 13, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271709270b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6478 : Checked
    (route true [7, 9, 11, 1, 5, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f170a091f170a0f1708170a09271f0a0f2708170a172f081f0a0c090d0b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6831 : Checked
    (route true [12, 3, 9, 1, 7, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x27080b0a090f0f09170a1f0f0f080f0a0c17170a0a0b0f17081f0a0f0f080f0a0f0f0a0a0b09080c,
    0x010f0f0b170a0f0f0f090b0f0f0f080b0a0f0f0f090b0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
