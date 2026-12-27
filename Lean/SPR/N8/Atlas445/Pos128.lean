import SPR.N8.Atlas445.Pos122

/-!
# Kernel checks of 788 closed cells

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
theorem tilePos0135 : Checked
    (route true [2, 5, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos0228 : Checked
    (route true [9, 11, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x090f0f0f0f090f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0665 : Checked
    (route true [2, 0, 8, 5, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f0b1f1f082f092f3f1f27080c081737082709272f2709080c0d0b0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0666 : Checked
    (route true [5, 9, 0, 8, 5, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170b3717370b1f0a171f0809083f1f090b0e1f2f0b2709370b2f371f090b1f271f0b3709080b0e0c,
    0x011f170b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0755 : Checked
    (route true [10, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f0b170f2f08090d272f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0829 : Checked
    (route true [0, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos0920 : Checked
    (route true [9, 8, 10, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090a080f0f081709170f090a0e1f170a17170a093f270a0f0f091f0a0908272f091f1f090a0e0c0d,
    0x0a0e0f0f090f0f090a170f0a0f0f0a0908170f090f0f090a0e0c170f090f0f090a1f172f080b1f0f,
    0x010f0f090f17080a0f0f0817]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1002 : Checked
    (route true [13, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f0b09270a0d0c171717170b0f0a0c170f08170f0b2f080f0a0c0d0f09270f090b0f0a0c0b170a,
    0x01270f0a0f17082f0f0f08170a0b0c37091f0a172f2f080c273f1f081f0a0c0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1164 : Checked
    (route true [7, 1, 2, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1502 : Checked
    (route true [3, 2, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17082f0b2f0a1f091717081f092f0e271717080b0a0e37270b270a272f082f090e0d0c08172f0809,
    0x012f172f08270b0e1727081f1f08270a27090e2f2f2f080e0d17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1782 : Checked
    (route true [8, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f37081f0c2f0b372f0b270c0e271f08270b1f270b0e0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1795 : Checked
    (route true [1, 12, 7, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f08093f171709080c271f1727080c2f0b080b270f17080b1f17090c37170b2f27370b080c0b0a0e,
    0x011f1f0b1f091f0a2f0b2f0f1f080b0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1918 : Checked
    (route true [7, 8, 9, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f081f092727080d27171f083709081f1f080e1f1f081f1f0809270e0d0c]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2246 : Checked
    (route true [5, 0, 3, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f0a0f0e0c0d0f0f08090f1f0e0b1f081f17090e0a170f1709092f0f090f0f090b0f08270e0a0c,
    0x0117170c0f0e172708093f0e2708171709170b270f080e1f0f090f0a0f0f090e0f27]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2557 : Checked
    (route true [1, 0, 9, 13, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17081f0a1f170a17090b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2704 : Checked
    (route true [1, 11, 9, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f08080c2f091f1717080817090a2f0f09270a080b171f082f0a2f37081f1f080a0b2f1709080d,
    0x011f3f08270c1f09272f080a1f0f091f0a08372f1f0e0827]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3024 : Checked
    (route true [5, 10, 8, 2, 4, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a27270a0e272f0a2f270a0e08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3659 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3827 : Checked
    (route true [2, 4, 7, 5, 5, 3, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08080a0c2f2f27080a0b2f27092f083f1f08271f092f0b27080a0c3727080b092f27092f0b370908,
    0x01271708372f0927080a271f081f082727083f092f1f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3985 : Checked
    (route true [2, 10, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4012 : Checked
    (route true [8, 7, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4183 : Checked
    (route true [9, 4, 6, 5, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c3727080b0d172f09081f0e1f37370a1f270d1f080c0d172f2f0a0d0b272709271f080b170e0809,
    0x013f170b273f0d1f0827]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4318 : Checked
    (route true [1, 3, 2, 13, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17093f0a0f1f08170a2f0e1f1f082f0a0c082727081f0a270e1f1f092f0a270e080d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4457 : Checked
    (route true [2, 1, 7, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f08091717091f2f080a080c170f1f09090f17090a271f1f0909172f090a08372f170a090c0d0b,
    0x01172709170f090f0f080a2f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4473 : Checked
    (route true [10, 7, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f270a0f0f090f0f090a0f0f090f0f090a083717270909171f09272f0909080c1f1717090a0d090a,
    0x010f17170809]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4804 : Checked
    (route true [9, 4, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170b1f1f091f0b09172f09172727080a092f3f090b08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4843 : Checked
    (route true [1, 6, 4, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171708092717091f17080a1f0f080c27170a090d080b2f1f091f1f09170f0909371f0a3f09080b0a,
    0x010f1708171708091f17081f0908271709171708090f17092f0a1f170a090d171708370a]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos4889 : Checked
    (route true [5, 3, 13, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27270a1f2708271f1f08080a0b0f0f080f17080a17170a2f1717080a081f1f17080a0d0b090e0a0c,
    0x0a0f1f0a08170f0f080a0d0b171f0a172f0a08090e0a170f1f0f1708090a2f0d0e171f09171f0a0b,
    0x011717091f0b17370a1f0f0f080a0f0f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5148 : Checked
    (route true [0, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f082727080b2f0a270a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5200 : Checked
    (route true [2, 1, 7, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5653 : Checked
    (route true [11, 0, 5, 10, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f080f0f080f170908090e0f0f081f0a0f0f080917080a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5876 : Checked
    (route true [0, 3, 1, 9, 11, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0d0e271f08370b370a2f2708271f0837270b0b09273f0b0a0e37270b270a1f1f2708270a090e0d0c,
    0x01371f0b1f17082f0b2717080a272708270a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5978 : Checked
    (route true [3, 2, 4, 0, 5, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f172f0d08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6034 : Checked
    (route true [10, 8, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0137271f080b3f0a1f2f09082f1f083f0b171f0b081f2f090a2f1f370b090c0d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6651 : Checked
    (route true [5, 4, 7, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b0f0f0a092717090b2f170a27170b0b1f0f0a3f0b09080a272f1f08091f0f081f1f080b0a270e0e,
    0x013f270b1f2f08091f0b1f1f081f2f090c1f0e1f2f080b2f371f0b0c270b09082f27]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6827 : Checked
    (route true [12, 3, 9, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080f0f08170a0c170f0a0a170f0f081f0a0c0f0f0a0a090b170f0a0f0f08170a2f0a0b080e0c,
    0x1f0f0a0f0f0a1f0f1f090f0f08090c0b2f170b0a0f0f0f080b170a080e170f0f0f08090c1717090a,
    0x010f17091f0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
