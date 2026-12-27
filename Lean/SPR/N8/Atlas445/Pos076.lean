import SPR.N8.Atlas445.Pos070

/-!
# Kernel checks of 787 closed cells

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

/-- 35 leaves below the indicated path. -/
theorem tilePos0301 : Checked
    (route true [4, 10, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b2f0f0e0f0827170f0c080f0927082f0e17270b0a0b090e1f170b2f171f0927091f0a0b17080e0d,
    0x012f2f0f080b372f0d0f0a3f1f0c27082f0e2f1708270c1f0e0d2f0f080a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0506 : Checked
    (route true [12, 10, 13, 9, 4, 12, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b170f17080b0e080c0f0f080f17080b0f0f0b2f172f080b080c0a1727083f2f0b081f1f0b0a09,
    0x010f0f0b17170b0f270b0e081f1f0b370f1f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0555 : Checked
    (route true [10, 11, 6, 5, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f1708270c091727090a1f2f1f0c0b170f081f0c1f0e0d1f1f080a1f0f08170c0f0a0809]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0888 : Checked
    (route true [2, 0, 5, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f270b1f0a2f2f0827092f0e0c]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0971 : Checked
    (route true [9, 5, 7, 4, 3, 7, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0d0f0a0b090d17170a3f170a171f17172f0d0d090d17171717270d0d090d0a0f08090d0c0b0f0809,
    0x01171727092f0a0b170f0f0f0f0f172f0d0f080d090d090c0d17170f0f0f0f0f0f0f080b090c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1031 : Checked
    (route true [5, 4, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127370f27092f0a2f2f080d0b1708370c2f0a0b173f27090b1f0a2f0d09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1188 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1669 : Checked
    (route true [13, 5, 10, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f170b2709272717080b2f0a170f081f0b170a090c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1707 : Checked
    (route true [13, 0, 5, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171708271f2f08080a270b273f091f3f083f090a0c]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos1721 : Checked
    (route true [12, 2, 10, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09170f080f0e080d0b1f090f0f08170e27170f08081f090b0f090a0c1f0f0e2f0f0e170a0c0f0908,
    0x1f0f0f0808170f0f08080b0a2f09270f0f08081f091f0f093f0f0e080d1f0f090f0f080f0e081f0f,
    0x01271f0f0e08171f0f0e080b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1775 : Checked
    (route true [0, 3, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b3f2f2f0b0e080a091f171f0837272708080a090c0e1f2708272f171f080e370b092f27080c0e0d,
    0x012f2f37080c272f08372f2f0808371f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1833 : Checked
    (route true [13, 4, 8, 10, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f171f0f0a091f270817170817090a0d0e170b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1981 : Checked
    (route true [8, 10, 9, 11, 5, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271727080e2f3709270b1f2708270b270c0e08372f0e2f0b272f08270b370c273f090e080d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2135 : Checked
    (route true [12, 8, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17080f0f080b0917170f08090f080e0f0f082f0e0f081f27170e0c17080b27170f090b0f080e0a0c,
    0x01171f0f0f0e08090f0f080f08170f090e0a0f0f080f]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2209 : Checked
    (route true [6, 0, 8, 10, 11, 5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0817090b0a171f2709370908172f170a2f0c081f0f09091f1717092f170c0e0f2f0809080b0a0c0d,
    0x0827090f170817091f0f17080e27090b0a0c0f270817091f1f0f0937170a0e1709080f0f0f080f0b,
    0x011f0f1708170f0a0f0f080b0a080f0f]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos2388 : Checked
    (route true [4, 7, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0b0f0a090c0f0f2709090f0f0f09270b0f0a090c08092f0a27271f080f0a090b0d2f27080a09,
    0x0e0a0f1f08270a27090f0f0f0f0f09090f0f0f09090c0f1709081f0b0f0a090f0f0f0f09091f0f0a,
    0x011f1f37090a2717082f1f09171709080b2f0d17]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2495 : Checked
    (route true [4, 7, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f370a09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2550 : Checked
    (route true [3, 5, 8, 7, 13, 9, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0b1f0e272f081727082f0a0b090f0f080f0e082717080f080e270f091f0e0f08170f080e0a0c,
    0x011f17082f1f080b1f170a09170f0808270f0f08090f080e1f0f0e0f080f0f080e0a2737]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2954 : Checked
    (route true [5, 10, 0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080b2f080a0c1f0f081f170a0b1f27090827170a1f080a2f371f0a370e09172f2f08090a0c0e,
    0x011f0f0a1708270f080a17170927170a0b27170a0817]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2960 : Checked
    (route true [8, 5, 10, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f080b0a1f1f17082f0e092f1f0f080b0a0c1f3f270a091f1f0f080b0a2f17081f17080a0c0e,
    0x01170f0a1f0f0f080b09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2968 : Checked
    (route true [0, 9, 4, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270f080a172f1f08091727090a0c27171f090b2f17080a172f090c0e1f17082f0a2f270a0e0d0b,
    0x011727092f0a1f170a0e272f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3350 : Checked
    (route true [12, 10, 11, 9, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f3f0c2f080d170a093f080f173f2f080d170a093f080b0c0d170a090f3f09080d170a,
    0x01170f170f173f3f0c2f080d170a093f080f173f2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3579 : Checked
    (route true [12, 3, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos3954 : Checked
    (route true [10, 9, 1, 9, 0, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f370f0f0f09270d090f0f0f09270d090c082f0f0f0f09092f0d0f0f0f09092f0d0c080b0f0a090c,
    0x010f0f27090f0f0f09270d090f0f0f09270d090c0f0f0f09090f0f0f09090c2f0d0b080f0a09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3995 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4310 : Checked
    (route true [11, 5, 0, 3, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17082f0a1f3f0a0b1f270809171f08171f080b27090a1f2f0b17170809270e1f17081f090a0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4844 : Checked
    (route true [2, 8, 6, 4, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172709172708171f0909271708271f08091f0f08271f0a09270c0d080b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4896 : Checked
    (route true [2, 12, 3, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f081f1f1f1f0a080c1709271f080a2f170a0f0e270a080c2f09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos4915 : Checked
    (route true [0, 1, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708370a1f0f090e0c1f1709270a1f1f0a2f08171708091708271f0b0a1f0f081f09170a0e0c0b0d,
    0x1f0a1f0f0a0f0e1f170a170817090f082f0a1f0f080f0a0e0c0b270f080f0a170e27170a171f0809,
    0x011717170917090c1f0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5011 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f270b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5301 : Checked
    (route true [2, 1, 9, 1, 0, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5625 : Checked
    (route true [9, 5, 7, 10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f091f17091717090e083f170f091717090e080b1f170f0f080a0809271727080a1f0f09090c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5725 : Checked
    (route true [1, 2, 4, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a1f0f081f0f080a0c0d0b1f170817170809170f091717090a0f17081f090f0f081f090a0d0b08,
    0x012f1708170f080a0f0f090f0f090a0d170f09170f090a0f0f080f090f0f0817]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5950 : Checked
    (route true [6, 4, 5, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f17080b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6362 : Checked
    (route true [9, 13, 11, 5, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c27270a0d1f0e371f2f080c370e2f2f0a2f27080c270e0d0b091f1f0a2f1f1f0a3f0c090b2f0e08,
    0x01271f2f0a0b27170a172709]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6669 : Checked
    (route true [11, 6, 3, 5, 0, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f1f08090f0f081f0b0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
