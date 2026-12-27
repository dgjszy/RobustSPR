import SPR.N8.Atlas445.Pos151

/-!
# Kernel checks of 737 closed cells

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

/-- 25 leaves below the indicated path. -/
theorem tilePos0469 : Checked
    (route true [11, 0, 8, 10, 11, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f2f08091f37080b2737093727090b1f0e0e272f081f2f080b0a273f08270b2f27080e27270b0a0d,
    0x0127270827270b083f0a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1022 : Checked
    (route true [2, 8, 0, 3, 11, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f0b1f1f0827092f0a0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1214 : Checked
    (route true [12, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1233 : Checked
    (route true [7, 4, 5, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717081f09270d2f1708081717082f090b1f17081f0b1f1f080d09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1859 : Checked
    (route true [11, 0, 5, 10, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f170a09271f082f0b37170a1717080b2f270a080a0e]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos2153 : Checked
    (route true [0, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170b080e1f0f0b3f0f0f080f0a08171f0f17080c080b0917170817270827172709080b090e0a0c0d,
    0x170f0f0f0808090e0a0c1f0f0f080e170f0f08170b09170f0f08171f0b08090e0a1717270e082f27,
    0x01171708170f081f17080e0a170f1f080f0f0b0e091f0f0f080f17080b09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2639 : Checked
    (route true [5, 3, 8, 0, 2, 13, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27092f0e0a0e1f1f2f0808173f08091727081709272709270e172f0809080a1f2f081f1f090a0e0c,
    0x0117270827091f2f2f0a0827090a2737092f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos2727 : Checked
    (route true [11, 6, 12, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0a0e0f1708170a170f080e090d0b270f0e170f09170e0b08371f091f0f0e171f08090b0f0f09080a,
    0x270f0a09170f08170e0f17080f0e090d0f0f08170a1717090e1f1f0e0f0f080a091f2f170a09270f,
    0x010f0f080f0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2900 : Checked
    (route true [12, 3, 8, 9, 4, 7, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a1f0f0f080b0f17080a17170a0f0f080a170f1708170f0a0b082f092f37170f090b080a0c0e08,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3043 : Checked
    (route true [10, 8, 2, 4, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f2f080a170f0a270a1f170a170927170a0a0c0f1708270a0f17080a2727091727080a0c0e080d,
    0x010f0f08170a0f1f081f0a0f170817090f17080a0e080f17080f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3279 : Checked
    (route true [13, 1, 7, 5, 6, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3345 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d170a093f080f3f2f08170a0937080b0c0d170a090f3709080d170a1f3f270d2f08090d,
    0x01170f170f173f0d170a093f080f3f2f08170a093708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3442 : Checked
    (route true [8, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3457 : Checked
    (route true [5, 3, 4, 9, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2708170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3482 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3810 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3843 : Checked
    (route true [0, 10, 5, 9, 1, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b0f0a090f0f0f270f0a0d090f0f1f09090c0f0f0f09090f2f090c08270f0a0b0f0a090c092f0a,
    0x010f0f0f0f1709090f0f1f0f0a0d090c0f0f0f09090f0f0f09090c08270f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3869 : Checked
    (route true [12, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4188 : Checked
    (route true [12, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c37170b1f09171f0a1f0b0a1717082f0a270e2709370b2f2f091f08370b170f0a1f0b090a0c0e,
    0x0137171f0a0a2f0b17170a27170a370a0827092f0b2f170b1f17090a0f170a092f1f090b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4452 : Checked
    (route true [13, 12, 9, 3, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09370a1727081f0a09271f091717090a0f0f08170a091f1f09171f090a170f091f27080a090d080c,
    0x01171709171f080a0f0f0a091f1709272f080a170f0a0908171f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4489 : Checked
    (route true [12, 3, 9, 8, 0, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0f090f0f090a081f17090f0f090a0e17170917170909272f09170f0a0908272709272709090e0c,
    0x010f0f090f0f090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4537 : Checked
    (route true [7, 12, 1, 3, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0a2f2f092f0b2f2f092f2f1f080a082f27090b2f2f270808270b090a0e272f371727090a090e0c,
    0x0127271f092f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4707 : Checked
    (route true [12, 3, 1, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1f090e0f1f082f0a270b2f1f0a270b1727082f09172f0827090a0c0e08]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4848 : Checked
    (route true [3, 9, 1, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f0a090e0c171f080f0f080a0f1708092f17092f1709080f0f08171f080b0a27170a090c080d,
    0x0f0a17090f0f0a0f090f0f080f0f080a0f0f08090c080f0f080f0a2709171708170a271709171708,
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5113 : Checked
    (route true [0, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a270a09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5203 : Checked
    (route true [4, 10, 9, 1, 7, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b0d2f08170a0937080d170a173f2f08270d2f08090d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5405 : Checked
    (route true [12, 4, 10, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a0f0f0a0a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5422 : Checked
    (route true [8, 10, 7, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a172f09172f091f270a271f1f1f08090a0b092f2f2f080b2f2f0b0f1f0a1f3f0a0b0c09080a0d0c,
    0x0127171717171708090d272709080a0d1f17091f170b2709171f092f09270b08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5477 : Checked
    (route true [1, 10, 6, 9, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f0f0f0f080a2f27270a0a080c]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5911 : Checked
    (route true [2, 4, 0, 12, 1, 9, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f0827272f08092f0b0e3f17272708090e0d372727270b090e08272f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6017 : Checked
    (route true [3, 7, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6233 : Checked
    (route true [8, 7, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f090b080c272f1f0a09173f090c0d0b271f0a171f08370a17170a2f2f0a080c2f272f0b080d0b0a,
    0x011f2f082f0a271f0b0f17091f2f080b082f270b0f1f0917]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6311 : Checked
    (route true [2, 4, 13, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f272f1709092f1f080b3f170b080e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6483 : Checked
    (route true [3, 1, 4, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127370e2727082f0e082f270e270b37270b081f1f081f080e0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6623 : Checked
    (route true [11, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0b2f08272f1f0a27271f080a0b170e0c2f1f170817082f0a2f372727080a0c1f2f0a080b0c090a,
    0x01172f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6681 : Checked
    (route true [7, 2, 4, 6, 5, 10, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0917170a0b0c090e2f17270b0a17170a372f2f080a0c091f370a1f270a17170a1f2f0a0b0c090e0d,
    0x01170f0a0f0f0a0b1727080f17080b092717170a0b170f0a1f1f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6723 : Checked
    (route true [8, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a09270b2f271f0b0a0e1f172f092f27370b080a092f2f0f080a0e0c1f17370a1f0c270e090d0b,
    0x011f172708270a091f1f0a0e17171f08370a090c1f2f0a0d1f27]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
