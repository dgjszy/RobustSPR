import SPR.N8.Atlas445.Pos101

/-!
# Kernel checks of 830 closed cells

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
theorem tilePos0053 : Checked
    (route true [9, 5, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0101 : Checked
    (route true [7, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0464 : Checked
    (route true [7, 8, 10, 4, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727081f1f08092f0b272f080c272f080e3f2f0b1f1f080e0a2f2f08270b370c370e0d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0507 : Checked
    (route true [11, 12, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a2f0e0f17082f0a270e092f371f091f0b080b0e1f1f0b170a2f091f170b272f0817270b080e0b0a,
    0x011f170b2f170a0f1f083f0b080c27270b0a170f0b270a0937170b0b172f0b171f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0756 : Checked
    (route true [2, 8, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f08270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1154 : Checked
    (route true [12, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 80 leaves below the indicated path. -/
theorem tilePos1195 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d08090c,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0f0f09090f0f0f09090a0c080d090a0d08090f0f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x010f0f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1530 : Checked
    (route true [6, 11, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013727170f080c082f09271f080a17170f0f08170b0c170e082709271f17080817090a0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1874 : Checked
    (route true [2, 5, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f170f270809272708080f171f08080c0e0f0b27170908]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1914 : Checked
    (route true [4, 7, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0d2727270808090a2f0b3727082f0b1f0e0e372f08372708092727081f1f08090a370b1f1f080e0d,
    0x012f27272708080d1f1f1f2708080d091f2f170b08371f270808]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2067 : Checked
    (route true [6, 11, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f090f0f08092f0f09170e0b0f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2191 : Checked
    (route true [3, 1, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0f0e0f0b0817090f0f0e080f0f080f0b2f170f0f080e080f0f080b0c1709171f0e080d]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2279 : Checked
    (route true [0, 1, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f080b0f1f080f09270f090b0a171f0827091f17090b0e2717092f092717090b171f0837090e0c0d,
    0x0f091f0b1f170b1f090a2717090f0f090b0e0f0f0817091717090b0f0f081f090e0c17270817090f,
    0x0127]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos2617 : Checked
    (route true [4, 12, 3, 8, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x2f0e0f0f080f0e270f0f0e080b090d0f0f080f0e080a1f170f080f081f0e0927170f08090f080a0e,
    0x0f090f0e080f3708170f0e080b090f0f080f0e0f17081f0f080c0b0f0f080f0e2709091f0f082f0c,
    0x011f2708270e1f2f170e0817]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2967 : Checked
    (route true [2, 4, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f081f0a0e092f170a1f0e271f082f0e370a090d0b371f0a270f08170a2f170a0e371f0a0d0b08,
    0x011f1f0a272708270a092f17081f0a2f17080e272f08170a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3002 : Checked
    (route true [13, 5, 3, 2, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170f08091f2709272f0a3f0b1f17081f0f080a080e0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3183 : Checked
    (route true [10, 9, 0, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080a170f09091f0f08170f08090c2737091727090a17082f370b271f090a0917270f08090c0d,
    0x011f0f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3587 : Checked
    (route true [10, 13, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f082f17080a0d0b1f2f170f080a2f1f0827080b0d090e0a17271f0809272717081f0a090a0c0d,
    0x011f170917170a2f0b1f090a1f37091f1f1f080a272f17080a27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3738 : Checked
    (route true [8, 7, 3, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3903 : Checked
    (route true [8, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f27090a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4140 : Checked
    (route true [4, 5, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727170827370a0b2f0d2f0c1f0e27080927171f092f0a1f08090a170e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4162 : Checked
    (route true [5, 7, 8, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f27092f081f0d171f270f080a090c0a2f0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4597 : Checked
    (route true [3, 1, 0, 9, 4, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f17090a172709171f090a0c0e271717080a1f1708171f080a0c1f17082f17080a37270a0c0e0d,
    0x012f27081f27080a1727091717090a0c3f27]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4633 : Checked
    (route true [11, 7, 12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0b17270a172f0a0b091f271f080a1f2f1f090a0b2727090d171f0a172f0a0b2f1f080d09080a,
    0x012f171708091f1f1f080a1f2727]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4717 : Checked
    (route true [7, 12, 10, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f0b17170b0a1717080f1708093f1f090a0c1717080f0f08092f17090a171f09271f080a0c0e,
    0x010f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4730 : Checked
    (route true [10, 8, 2, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0e08170f09170a1f2f080f0f080a0e1717082f090f1f080a171f081f0a1717081f0a0c0e080d,
    0x011f270b0f0f080a0f1708170a1727080f0f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4760 : Checked
    (route true [2, 4, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f0808170a1727080b0f1f0809]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4824 : Checked
    (route true [11, 12, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080f09170b0e0f0f0a0f0f0a0f0f0a0f2f080b080f0f0a090e0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4859 : Checked
    (route true [4, 3, 5, 9, 13, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27091f1f090a171f082f171f08090b271f37090b0a1727081717081f090b1717082717090b0a090e,
    0x012f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5283 : Checked
    (route true [2, 1, 7, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5309 : Checked
    (route true [2, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27081f1f1717270d0d0927080937080b17172f0d1f08092f08271f1717270d0d092f08093f080b0c,
    0x011717270d1f0809]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5381 : Checked
    (route true [4, 0, 8, 10, 9, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708171708090a2f2708271f0808270e271f0a091f270a1f2f0a082f370a090b0a270f27090a0e0d,
    0x012717170817090a171f0a3f2f0b2f0e080f0f270808090a27271f080a0e1f1f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5520 : Checked
    (route true [1, 7, 2, 13, 11, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e37091f170827080c0f1f080f0f080f0a082f092f17080e170f080f0f080a1f09170f080e0c0b0d,
    0x010f0f080f09272f1708081717080c1f090b1f0f0817]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5851 : Checked
    (route true [12, 4, 8, 3, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b1f0f0a0f0f0f080a0b0f1708170a0f0f080f0f080f0f0a0a0c0b080f1f0a0f0f0f080a08090a,
    0x01170f0f080f270a080c0f0f08091f0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5874 : Checked
    (route true [8, 9, 4, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080a371f0a0c172f090e2f1f08170e170c0d2f2f2f08082f27080e1f1f081f0e0c3f170e2f0c0d0b,
    0x01271f17082f0b092717]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6414 : Checked
    (route true [0, 2, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a270c270e0d172709170a1727091f0a0c2f37170a091f1f0a0c0e2f370b270a2717082f0a0e0d0b,
    0x011f270b370a1f1f0a0e3f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
