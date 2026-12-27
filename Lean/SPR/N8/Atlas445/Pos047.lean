import SPR.N8.Atlas445.Pos041

/-!
# Kernel checks of 823 closed cells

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
theorem tilePos0180 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0183 : Checked
    (route true [9, 5, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0357 : Checked
    (route true [0, 12, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f090e270f090f0e0a0d27170b090f080b1f17170917090b0c1f0f090e0f0f170b0b1f0c0f0e0a,
    0x011f0f081f0c170a170e0f081f0f170c0b0f08170f090e270f080f0e0a170f0b1f2f090c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0359 : Checked
    (route true [6, 9, 7, 12, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f17082f2708170a1f0f090827090b270e2f0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0489 : Checked
    (route true [1, 3, 13, 11, 9, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f092f1f17090c172f080a271f090b08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0786 : Checked
    (route true [10, 12, 8, 11, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01271f090f081f2f090f080c2f0e2f0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0986 : Checked
    (route true [10, 4, 5, 3, 0, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x17081f170f080b2f0a1727090e1f3f0b270a0d1f370b1f0e1f0d080c270f0917080927170817090a,
    0x012f1708]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1088 : Checked
    (route true [1, 9, 7, 6, 7, 11, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f170a1f0f170a0f170a090f0f0a080f0f080f0f090a17170a090d0c0b]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1137 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1234 : Checked
    (route true [0, 11, 5, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f17090f1f0f0809080c1f27080b0d1f0a0d1f0a090d0c2f0a0f0f0f27090d2f0a0d370a0b090809,
    0x090f0f09080f17090f0f09080c1f27080b0d1f0a090d0d2f0a0f0f080f0f0f0f17090f0f0f080908,
    0x01272f0f0f0f0f0f0f17]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1454 : Checked
    (route true [5, 1, 7, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f2f080c0e1f2f170908271f0b0b172f080f1f081f090b0c171f080f1f081f090b1f17080c0e0a,
    0x0127372f09082717090b37372f09080c2f2f2709]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1486 : Checked
    (route true [0, 3, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f170a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2006 : Checked
    (route true [5, 9, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090e0d2f0b2f3f091f0b1f27082f0b0e0c0d081f3f3737272717090a0e0c1f0b0d08091f17090b0e,
    0x01171727080d1f091f1f092f27172f080e0c272f2727]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2249 : Checked
    (route true [12, 7, 3, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090c1f1f0e1f0b0f17080f0e171f0e0b0c0d0a08370917171f080827090e17272f09080f1f08090c,
    0x01170f170817092f1717080e1727082f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2373 : Checked
    (route true [8, 0, 1, 0, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2618 : Checked
    (route true [11, 12, 3, 8, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01271f170f0e08090f0f081f0b3f090f0f08080a27270f08170e09170f090f0e0f080a0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2796 : Checked
    (route true [9, 11, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727092f27091737091f0c0e081f1f083f080d2f1f1709081f2f080b09]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos3238 : Checked
    (route true [0, 12, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a2709171708270a1f09080b1f0f0927082f091f170a1709271f081709080b0a170f08170a090c,
    0x170a0f09080b0f0f0a2f081f091f17082f081f090b0a170f0a0917170a17092717091709083f0f0f,
    0x010f0f0a0f090f0f0a0f09082f0f090f0917]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3330 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4037 : Checked
    (route true [10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4382 : Checked
    (route true [13, 11, 12, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d1f1f092f1717080a081f170f0a0809271717080a27370a170e0817270817170a270e08090d0b0a,
    0x1f081f3f0809370f1708090b0f0f08270a3f0e0f0f08170a09271f08272f08081717081f17090809,
    0x011f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4437 : Checked
    (route true [4, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270f080a090f2f090c0f17090e17272f09090d270f081f2f09090f27090d0a172709270a080b09,
    0x012f2f0a0f2f090a172f0f08090f0f090a1f0827170a1717]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4541 : Checked
    (route true [7, 12, 1, 10, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c27270a1727091727090a0b1717081f17080a2f0f17080a371f17080a0d0b0917171f09090c0e0a,
    0x0127271f1f081f1708090a0e1f1f0a27271f080a0b17]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4589 : Checked
    (route true [11, 7, 5, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0809270d081f27091f17082f0a0b271f080d1f1f0927170a0b2f0d092f2f0a1f1f0a092f0d080a,
    0x011f1f091f370a0b2f1f1f090a091f27090d2f2f0927]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4630 : Checked
    (route true [0, 2, 4, 7, 12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f0c0d1f370a272717080a0e271f090d272727080a1f2f27080a2f171f090a0c0e17370a0d0b09,
    0x011f270a1f272f080a272717080a0e1f27080c0b2f2f2f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4803 : Checked
    (route true [7, 2, 4, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a171f091727090a0b1717091727080a1f17091f17090a0b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5021 : Checked
    (route true [8, 7, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5069 : Checked
    (route true [0, 11, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5082 : Checked
    (route true [4, 3, 9, 1, 7, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f170f3f2f08090f3f2f08090c37083f2f083f2f080c2f080b0d170a093f080d170a3f2f0d2f080d,
    0x0117]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5181 : Checked
    (route true [2, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01173f1f083f2f0b1f080c370b0d2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5346 : Checked
    (route true [8, 7, 10, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5798 : Checked
    (route true [12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0a0f0f08170a0f0f080f0f080a0b0f0f080f0f080a090f0f080f0f081f0a0b170f0a090a0c08,
    0x01170f0a1f0f090a0f170817091717091709080f17090f0f08090a0c0f0f080f0a1f090f0f08]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5833 : Checked
    (route true [11, 2, 12, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a092f1f083f0a37170a09170f0a0f0f08170a081f0f090f0f0a080a170f090f17080a090b0d0e,
    0x011f170a2f17090a170f080f0f09170f08080b1f0f0f080f0f08080b0a1f1f0a2f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6143 : Checked
    (route true [11, 9, 0, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01171708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6420 : Checked
    (route true [10, 5, 7, 9, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f0a37272f0b0937271f08090a37370a0c372f0a0e09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6501 : Checked
    (route true [0, 2, 11, 13, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127170f080a37270f080a271f0a27370a0b0c0e1f3f0a1f3f0a17170a17270a0b0c0e0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6565 : Checked
    (route true [5, 3, 1, 0, 2, 4, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f270b09371f370b090a1f270f08092f2f1708090a0e1f2f080c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
