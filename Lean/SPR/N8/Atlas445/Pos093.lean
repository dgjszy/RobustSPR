import SPR.N8.Atlas445.Pos087

/-!
# Kernel checks of 807 closed cells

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
theorem tilePos0006 : Checked
    (route true [9, 5, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0275 : Checked
    (route true [8, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0436 : Checked
    (route true [0, 13, 10, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f170b170e0f170f080b170e0c2f0f082f1f090b17270f080b1f0e0c0d27270f090b0a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0596 : Checked
    (route true [1, 6, 10, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08080f092f1f370b170a080f090b0d17170f090b27091f270b17170b0f090b0d0f08080c170f0b0a,
    0x01371f0f08080f0f080f0f0b080d2f09270a170f0b170f09080b1727081f171f0b080b2f09271f27]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0610 : Checked
    (route true [0, 1, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0f0e1f0c17090b1f0a170e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0628 : Checked
    (route true [11, 2, 8, 3, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f081f082f0b1f1f082f370809171f080b0d]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos0924 : Checked
    (route true [9, 8, 7, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x370b17170a0f0f0a09080c0f0f091f0b1f17093f0b081717091f27080b2f1f0a1f1f090b080c0d0b,
    0x080f0a0f0f090f17080a080f17091f27080a1717091717090a080c0d0f0f0a0f0f092f0b080f0f09,
    0x012f0f0a0f0f08170a0f0f090f17080a080c0f17]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1039 : Checked
    (route true [12, 11, 7, 3, 1, 2, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172f171f0a090f170a170f0f0f080b0a0c0f08090b0f1f371f0f080f08090b0b0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1162 : Checked
    (route true [11, 5, 0, 1, 2, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0f0f090f0f090f0f0f09090a0c0d080f0f0f17090f0f0f09090f0f0f09090a0c0d080a0c0d09080a,
    0x010f0f0f0f0909080f0f0f0f0f090f0f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1223 : Checked
    (route true [7, 5, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b2f2f081f1f080e270d370a2f0927170817092f0a08171f081f0e2f0a1f0f091f0a080b0c2709,
    0x012f2737081f0d0c2717081709082f2f080a1f171708]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1354 : Checked
    (route true [1, 7, 3, 9, 11, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0f08081f1f080c17091f17080e1f17081f08270e27090d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1478 : Checked
    (route true [1, 13, 4, 5, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f270a092f271708082f2f170f08080f1f080b090a1f2f3f080937271f081717080b090a0d0e080c,
    0x013f3737271f17080d270b090e082f172f0d2f090e2f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2036 : Checked
    (route true [4, 5, 8, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b2f1f1708170f080f0e0a09170f08170e2f0f081f0f080e1f0c0a0d08271f090f2709082f0c0e09,
    0x012727081f2727090827]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2082 : Checked
    (route true [11, 8, 5, 0, 2, 10, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082f091f27270f0e082709080b0a17270f09081f1f091f090b1f1f1708083f170f080f09080b0a0e,
    0x010f1f080f17081f0e1717090b3f09080f0f0f080f0e]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos2086 : Checked
    (route true [12, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1708082f090f0f1708081f090b0e17171f08080f1708090f171709081f090b1717080f1708090e0c,
    0x17170a17090f0f080f090e0f1f081f090c0a0d082f1709090f0f2f080f17080e3709081f090b1717,
    0x01170f091717090f1f082f090a1f2f091717090e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2155 : Checked
    (route true [8, 13, 9, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17081f170e0c170b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2415 : Checked
    (route true [12, 3, 8, 11, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a270f0f080a1f091f0f091f170f080a080b27170f08080f0f08090e1f17080f0f08080f090a0c08,
    0x010f0f090f0f090a0f17080f090f17080f090a0c0f2708271717080a081f09270f0f08080f09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2512 : Checked
    (route true [3, 8, 0, 2, 13, 11, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370f1f08090e171f09271f090a171f080e0c2717270809171f08172708090a1f27080e2f37090c0d,
    0x0137272f0908171f1f09080f2f08090a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2734 : Checked
    (route true [1, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081727082f0a081f0f092f1f0a1f09080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2848 : Checked
    (route true [4, 1, 9, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f170809]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2952 : Checked
    (route true [13, 5, 3, 0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170a1f081f1f090a3f270a3f1f0a0b1f1708370a082717081f0f0a0b272f09080a0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3159 : Checked
    (route true [11, 6, 12, 3, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08170a170f0a091f170a17170a0e1f170a0f17080a090d0b170f08170a1f170a170f080a0b080a,
    0x01271f0b1f172f0a0a1f1f1f080a0b091f0f1708091717090a17]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3517 : Checked
    (route true [10, 11, 9, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3670 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3796 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4060 : Checked
    (route true [2, 1, 7, 11, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x01173f0d1f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4065 : Checked
    (route true [8, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4136 : Checked
    (route true [1, 5, 9, 13, 11, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a3f3f0a37270a0e0c3f1f1f080a08371f2f0a080b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4388 : Checked
    (route true [3, 2, 13, 5, 11, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e082f1f1f080a272709370b1f0e0c1f1f17080a17270a0c170e080d2f1f17080a371f1f080a0809,
    0x011f170a270b170f081717080a1f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4754 : Checked
    (route true [2, 4, 0, 12, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f08170a271f090e171f081f0a2f2f090e080d0b0f17080f0f080a170f0a0f17081f0a080b09,
    0x012f1f09272f09083f1f0a27170a080d1717081f0a1f17090f0f080a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4830 : Checked
    (route true [10, 9, 1, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a0e17170a27170a1f170a090e0c1f1f090d1f170a170f0809170f082f0a1f1709090c270d08,
    0x010f0f0a170f0917]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5249 : Checked
    (route true [10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f173f3f27080b172f0d3f27080b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6101 : Checked
    (route true [5, 6, 2, 0, 10, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0b08090b2f2f2f08092f172708090b0a172f3f0e0917271f1f0808090b173f0917171f08090b0a0c,
    0x01170f0a17170b0927170b37270b090d1f0f080f0f081f0a0e0817272f17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6290 : Checked
    (route true [13, 10, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27270a27371f0a0b3708270e090a172f2f0a09171f2f09090a0c172f2f0a092708270c0d3f3f0a08,
    0x012f2f0a2f17083f270a1727090c1f1f0a0d0b270e1727090809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6485 : Checked
    (route true [8, 4, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f0b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6906 : Checked
    (route true [13, 9, 12, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a170f0f080a0c0d090b2f1708170f0a0a170f0b0f0f08270a0a0b0827170f08270f0f080a0b090c,
    0x012f171f080f17090a090f0f081f0f0f080a170f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
