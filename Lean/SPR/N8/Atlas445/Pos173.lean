import SPR.N8.Atlas445.Pos167

/-!
# Kernel checks of 731 closed cells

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
theorem tilePos0017 : Checked
    (route true [8, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0098 : Checked
    (route true [7, 2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0261 : Checked
    (route true [8, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0293 : Checked
    (route true [10, 11, 12, 9, 8, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f271f080b270a270e271717080c170a170f08170c0f0a083f0e09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0442 : Checked
    (route true [3, 13, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0546 : Checked
    (route true [12, 11, 2, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080e17091f1f171f080c1f1717080c0a171f0a0e081f090b0f0f0b0f0e0f09270f0b170e27090b08,
    0x012f171f17080e083717]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0806 : Checked
    (route true [4, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x271f171f090b090f08170c0b1f0d270a17170d2f1f2f0d0b17091737090d0b0f081f1f0d0a2f0c09,
    0x0137]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0892 : Checked
    (route true [2, 0, 12, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f17080b2f1717080b1f0a2f2f0c0e0c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1017 : Checked
    (route true [1, 4, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f17090e0d27370b0a0b1f1709170a1f1f0827091f170a1f091f0f080e2f17090c0d1f17080a0b08,
    0x011f0f081f09270a17170a370917170a2f09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1090 : Checked
    (route true [13, 7, 11, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f370f090b1f0a0c171727080f17080b0f090f0a0c0b170a]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos1181 : Checked
    (route true [2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x0f090f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1406 : Checked
    (route true [3, 11, 13, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080c0e1f3f081f1f2708080917172708090c172f091f0c0e0d082f172f081f0937270b2f090d0809,
    0x012f27091f27080e1f1f2708170e08172f1f090809171708272f09090c27171708091717]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1640 : Checked
    (route true [8, 13, 9, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f081f2f082f0e0c0d1f0b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1699 : Checked
    (route true [7, 2, 11, 6, 12, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x0a27170a0c1f170a170c0e171708170a1717081f0a0e092f3f0a2717080e1f17081f17080e090d0b,
    0x012717082f0a270e2f27082717080e092f17081f0e1f17082f0e090d2f3f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1931 : Checked
    (route true [9, 13, 11, 12, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3709270e080d271f09171709270e1717090c2727092f0c2f0e0d080917172f082f0e1f170909080b,
    0x01172708172f081f0c2f0e08272f0927]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2058 : Checked
    (route true [1, 0, 10, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708170e]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2176 : Checked
    (route true [3, 9, 8, 11, 12, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08170a0f080f0f080b0f0f080f1708090f0817170f080f080e0b17170e1f0f0817090b0a0c0d0e,
    0x01270f090f0f080f08270b0f1f080f080f271f08090b1f1f0f080e17080a0c0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2570 : Checked
    (route true [3, 1, 7, 9, 13, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f092f3f09080a27270a0e1f3709272f090a3f0e0c271f1f0809273f090a370e37370a1f0e0c0d,
    0x011f27092f1f2f080908]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3411 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a090f3709080f173f370b2f083f370b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3560 : Checked
    (route true [0, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0d2f0a270a09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4002 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f090d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4152 : Checked
    (route true [0, 8, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08091f1f081f1f08090b271f080e271f08172f093f08270e2f2f08270e0b091f0e0c1f3709170e0d,
    0x011f1f082f08271f081f1f08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4204 : Checked
    (route true [0, 2, 11, 13, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f09270b2f271f0a090c2f2f082f0c0d37272f080d0b1f270a2f0b272f080d1f2708270a0b09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4239 : Checked
    (route true [0, 9, 11, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e2f1f27090e0a1f272f0909172f090a0c0d0b1f2f17082f1f080a0d171f2f2f0a27080d0d0b09,
    0x011f272f090d1f37090a2f2f2f27]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4508 : Checked
    (route true [6, 5, 8, 3, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0f08091f270a1f270a1f08090a0f3709271f2f090937080a0c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4741 : Checked
    (route true [10, 1, 9, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a271f090e172708370a2f2f090e082727081717080a371f0a0e2f27081f1f080a271f0a0e080d,
    0x012f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5285 : Checked
    (route true [11, 9, 1, 7, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0d170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a0937080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c2f080d170a0937080d170a]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5395 : Checked
    (route true [12, 4, 10, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0a0b1f0f0a09080a1f270927170a0b1f170a082f0e170f0a2727080b092f17093f1f0a0b0a0e,
    0x011f170a1f170a0b3f1f0b092f270a3f270a0b272f08272f080b09080f0f0a170f0a0b2f1f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5646 : Checked
    (route true [1, 4, 0, 5, 3, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0f09080b0f0f080f0a0f09170f090f09080f0f08170f0f081f0a0f09080c170f0e0f09080b0a,
    0x010f170f0f080a0f090c0f0f080f0f08170e0f090c0f08080f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5877 : Checked
    (route true [7, 3, 1, 9, 11, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f37270a0c2f0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6003 : Checked
    (route true [7, 6, 2, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0a27172f0a0c271f0a17170a09082f0b1f0f1708093f080a271f2f091f0b082f0a0d0c091f0b170b,
    0x011f271f2f083f2f0a081f0d0c270a092f1f0b37]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6069 : Checked
    (route true [12, 0, 3, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0137172f082737170b082f1f1708080e0a09370b272f3708370b090c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6109 : Checked
    (route true [9, 1, 10, 11, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01271f17170808172709271f17170f08080e1f17171708080e1f0b0d09080c0f0b0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6114 : Checked
    (route true [8, 2, 4, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0f08170f081f0b0927170b0c2f0f0b0f0f080f0f080b0a0f27092f0b0e171f270a090c0d1f1f080b,
    0x0117]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6345 : Checked
    (route true [5, 10, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6356 : Checked
    (route true [10, 1, 2, 4, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f082717081f08091f0c37271708091f0c0a172f090e271708370a083f271f0a092f0c270e1f080d,
    0x011f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6697 : Checked
    (route true [7, 1, 13, 4, 2, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f27080d09080c0b370d1f170a37170a0f1f0927170a09271f0a1f2708270a09080c0b27370a0d0a,
    0x010f0f0a171f082f0a0c17170a1717081717080a0e17170a3f1f27080a091f2f0a371f1f090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
