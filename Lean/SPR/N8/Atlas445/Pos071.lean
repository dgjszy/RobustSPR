import SPR.N8.Atlas445.Pos065

/-!
# Kernel checks of 763 closed cells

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

/-- 16 leaves below the indicated path. -/
theorem tilePos0577 : Checked
    (route true [10, 9, 12, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f1708170f0808171f081f1708080d170f080a2f09170f0817090c1f17080e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1018 : Checked
    (route true [0, 8, 4, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b1717080f0f081f090b0a0d1f1708170f08090e1f17081f1708090c0d170f0827092f0a270e0a0b,
    0x0f0809271f090a2727090c1f1f090e1717080f0f081f090b2f1f17090b0a1f27080f17080f0f0809,
    0x012f2f091f0a0f0f080f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1020 : Checked
    (route true [10, 7, 8, 4, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f27091f0f08170f08091f17080e0d2f27090a]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1131 : Checked
    (route true [2, 5, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1138 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1400 : Checked
    (route true [8, 3, 11, 13, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b09172f1f08091f080c172709170c0e371f17081f0817170817080b0927270f080b0c2717080e0d,
    0x011f0f08170e171708170e171709081f17081708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1487 : Checked
    (route true [1, 7, 3, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171708171f081717080e0c1f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1525 : Checked
    (route true [1, 5, 0, 9, 10, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f081709]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1527 : Checked
    (route true [11, 8, 5, 0, 9, 10, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x01271f270b082f092f0f17080b1f090a0f170817091f2f0f0e080b170f0f080b1f090a0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1687 : Checked
    (route true [13, 10, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f0f0a2f0b08170f0927271f0f090b08270927170b0a08270f09271f2f0b081f091f170b0a080d0c,
    0x011f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2340 : Checked
    (route true [0, 1, 10, 7, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2534 : Checked
    (route true [12, 3, 8, 0, 9, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f091f3f081f090a272f09271f080a0e371f09272f091f27080908271709372709080a2f2f090e0c,
    0x012f27270a08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2632 : Checked
    (route true [3, 8, 0, 2, 4, 13, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x371f1f09081f17093f2f09080a0c2f171f08091f2f080c0e272f08171f08271f090a0c1f2f090e0d,
    0x011727081f370827090a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2793 : Checked
    (route true [10, 6, 2, 11, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0809270c1f2f08091f37091f2f090a370c1f2f081f0909081f27091f2708092f3f0a27170909080d,
    0x012f171f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2840 : Checked
    (route true [1, 11, 2, 7, 5, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1709271709081f170a2f27092f09082f17091f1f0a080d0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3116 : Checked
    (route true [13, 3, 5, 9, 8, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0a27170f080b271f090a092f1f2f090b1f171f090b0a2717081f271f0a0e0b2f1f1f090b0a090c,
    0x011f1f0f080b271f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3381 : Checked
    (route true [12, 9, 7, 1, 4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3470 : Checked
    (route true [2, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01171f271f17370d092708091f270908272717370d092f08091f2709080b0e0d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3565 : Checked
    (route true [5, 3, 11, 9, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2708170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4142 : Checked
    (route true [6, 4, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4394 : Checked
    (route true [10, 1, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0909371f0a170f0a09081727090c2f1f0a1f170a090e0d27270917170909171709270f08090e0a,
    0x01170f090f1708091f0f082f090e1f1f0917]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos4406 : Checked
    (route true [3, 1, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a1709170b270f091f0b0f1f082f0a370b080a1f170817091f0b270f08270b17170a090a0e0c0d,
    0x170a0f0f08090a170f0f080a1f091f170a0f0f08090a0e0c270f1708170b0a1f0f17080a270b0e17,
    0x01170f0f080a2f0b0f170a170917]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4926 : Checked
    (route true [7, 3, 1, 9, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170f2f080a0817090f1f082f0b1f090e1f17092f1f270a0827090a1f270827370827090a0e0d0c,
    0x013f1709]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4931 : Checked
    (route true [1, 2, 13, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0f0f08170a270f09083f1f0a17091717081f0a1708080d171f080f090a0f0f0a0f0a0f0a0b0c,
    0x010f0f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4976 : Checked
    (route true [12, 9, 7, 1, 7, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5020 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f08170a0937080f17370d2f08170a0937080b0c0d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f17370d2f08170a0937080f17370d2f08170a0937080b0f173f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5076 : Checked
    (route true [11, 3, 9, 1, 7, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08090f3f2f08090c37083f2f082f083f2f082f080c0b0d170a093f080d170a372f082f0d2f080d,
    0x01170f170f3f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5423 : Checked
    (route true [0, 2, 12, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080b17170b09270f08270a0a0e0d0c37371f1f0a0a270b0c0b170f0a170f090a170f1f080a0b09,
    0x080f0a1f0f090a170f0a17091f0f090a0e170f0a170f0a0b170f0a090f0f0b0f0f080a0a1f0f0827,
    0x0117170b0f0f080a0f0f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5954 : Checked
    (route true [13, 11, 5, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0b270e3f2f0e2f0b0927170b270e2717081f0b270e0c271f0b2f2f0b0c370e0d080a17172708080b,
    0x01271f0837370e37270e373f0c270e080d09271f0817]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5961 : Checked
    (route true [3, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127272f3f0c08170b08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6119 : Checked
    (route true [8, 7, 2, 10, 11, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x170f080b170f0f080a1f0b0f0f0a170b0e170f080f0f080f0f080a09170f080b17170a270b0e0d0c,
    0x01170f170a091f0f0f080a0f0f0a0e0d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6238 : Checked
    (route true [12, 1, 10, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0b37270a0a09081f0f0f0a371f0a090b2f17170a171f091f2f080a090b080c2f271f0c09170a0a,
    0x011f2f081f0a2f1f0a171f090a091f2f081f2f08370a0b1f3f27]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6390 : Checked
    (route true [0, 3, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2708270e271f08270e0b091f0e0c272f1f08270c2f0827270827081f0e0b2f270827080c09270e0d,
    0x013f17170837082f0f0f082f08092f0e0d2f1f1708080b09370e1f1f1f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6806 : Checked
    (route true [2, 3, 8, 0, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0e0c0f0f090f0f090a170f08170f080a0e1f270a0f27083f0a09272708271f080a2f270a080e0c0d,
    0x010f1708270a0f0f081f0a0e0f0f090f17090a2f2f0a1f2f0908]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6816 : Checked
    (route true [2, 8, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012f27373708170a090b2f373f270a090b1f1f2717080b1727090c0b08370a0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6894 : Checked
    (route true [4, 13, 2, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0117170a27170f08272f170a090e0b1f2f1f0a0e0a09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
