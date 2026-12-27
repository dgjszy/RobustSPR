import SPR.N8.Atlas445.Pos112

/-!
# Kernel checks of 765 closed cells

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
theorem tilePos0081 : Checked
    (route true [2, 11, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0307 : Checked
    (route true [13, 12, 7, 9, 1, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091717080c2f271709080a0d0e1f2f1f170c2709080e0b0837092f1f1709083f091f170927090b0c,
    0x0137172f0f090c270d1f0a27171f081709082727090c171f081f0c2f090a1f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0498 : Checked
    (route true [6, 9, 4, 5, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f081f2708091f0e1f1f2f08081f1f2f0808092f2f2f09080d3f0e0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0519 : Checked
    (route true [2, 10, 8, 6, 12, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011727170b08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0591 : Checked
    (route true [0, 11, 13, 3, 12, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f170f0809170f080e1f0f082f170b0f080c270f08270c0f080e0b171709170f08170f080e0b0a0d,
    0x01172f091f0e170f08170f0f08090c1f1f0f08090e0b170f08371f0e0b0a]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos0640 : Checked
    (route true [13, 10, 9, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b270917170f080b271708090c0d0a0f170f080b1f0e17170f090b17170f0e0b0c0d1f17090a08,
    0x0b1f0f1f080b09170f0817172708090b0f17080f1708170e0b090c0d270f081f09271f0f090b0c0f,
    0x01170f0f080b171f0b09172717080b27270f090b090c0f0f08271708]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0717 : Checked
    (route true [5, 9, 0, 8, 10, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f17080b08170f1f08170b08091f3f082f270b090e1f171f08081717270808092f0f1708090e0c0b,
    0x011f170927270908371f2f080809171708171708090c1717083f090e1717092f2709]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0848 : Checked
    (route true [0, 8, 3, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b09271f080e271f08270a270e2f2708270a091f0e0c272f0b270e0a2f370b1727090c1f0e2f0a0d,
    0x012f1f1f080b370a2f2f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1348 : Checked
    (route true [7, 1, 13, 11, 12, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01373727090e0f0b2f3f1f090e2f2f1f091f27090e080c0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1550 : Checked
    (route true [11, 12, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17170f0808092f270f0e0c0f0f08090f0817170817080b0a170f081f0e170817170b170e0f080a0e,
    0x0117]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1998 : Checked
    (route true [9, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080d1f27082f2f0d082f0b09081f27082f27082f0b080d0c1f2f1f3f082709171f080d080f0b0c09,
    0x013f3727270908171f080d082f1f09172f1f2f090c0837272708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2536 : Checked
    (route true [1, 7, 9, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1709271f0a0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2644 : Checked
    (route true [6, 11, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f080f17080937371f1f090b08170e0f0f170808090a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3048 : Checked
    (route true [12, 3, 1, 4, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0b2f172f08092f27090b0c0e2f2f2f092f080a272f1f081f080a27372f2708370e0a090c0e08,
    0x012f1f3f1f090c081737]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3219 : Checked
    (route true [0, 4, 5, 5, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f27083f270b0a2f082f370a090d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3271 : Checked
    (route true [12, 7, 1, 6, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3881 : Checked
    (route true [8, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4015 : Checked
    (route true [4, 9, 1, 7, 10, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a2f080937080d170a370d170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f0d0b,
    0x01170f17172f0d0d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4175 : Checked
    (route true [12, 1, 3, 0, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717092f2f092f090a1737090c2f0b171f08270f082f090a270b171f0f08090c0e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4217 : Checked
    (route true [0, 9, 13, 11, 5, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f090a0b27370a27270a1f1f08272f080a2717082f17080a0e0c0b091f3f0a272f1f080a090d,
    0x011f1f0a2f27]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos4374 : Checked
    (route true [5, 7, 1, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f17090a371f1f0808271f081f1708080a0b1f17081717080a090a1727091f0f08271708090a0e0c,
    0x0b171f0b0a0f0f0a090a1f27081f1f0a0f0f08090a0e1f1f17083f0b0a170f17080a091f0f092708,
    0x0117270817093f1f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4490 : Checked
    (route true [10, 9, 8, 0, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011727081f0a2737090c0f1709270a172f090e27172708090c0d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4605 : Checked
    (route true [7, 9, 11, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f08091f27090a0c3f1f1f080a171f09172f090a0c0d0b1f17081f17080a2727081f27080a0b09,
    0x011f1f08370a0f1f09172f080a0c2f3f0a0d1f27080f1f080a2f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4659 : Checked
    (route true [10, 1, 9, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708370a1717081f0a0f0f08170a0e080f17081f0a271f090e1f1709171f080a1f27082f0a0e080d,
    0x011f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4816 : Checked
    (route true [12, 3, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f17091f1709170f091f0f0f08170b0a0f1f0809082f0b0e0c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5158 : Checked
    (route true [2, 1, 7, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5253 : Checked
    (route true [0, 10, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f081f0a09270a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5280 : Checked
    (route true [8, 7, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5303 : Checked
    (route true [8, 9, 1, 0, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5497 : Checked
    (route true [2, 3, 7, 1, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a1f0f080f0a0f0e081f1708170a0f17080f091f0f080a0b271f170817080b170a080c0f090d,
    0x010f0f08170a170f08081f1708170a0f0f08080c0f090f17080f0927]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5755 : Checked
    (route true [7, 8, 3, 11, 9, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f08170f080a171708090a1f1f17080a0e3f2f1708091f0e2f2f0a271f0a091f0f080e0a0c0d,
    0x013717092f17081f090a2f0f0f0809170e170f08170f08090f0f080e0a0c1f17082f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6212 : Checked
    (route true [7, 11, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a272f1f0a091f0d1f170b171f092f0b082f172f09080c172f090d0b37371f0e270c1f0d0b0a09,
    0x01170f27080b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6425 : Checked
    (route true [10, 7, 2, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1709370a0e091f0f08170a2717081f0a0c271f0a0e1f1f0b1f0a171708170a271f082f0a0c0e090d,
    0x012f0f081f0a2f170a0e0f0f080f0a27]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6638 : Checked
    (route true [2, 4, 1, 10, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08091f2f0927170a090b1f170a1f170a09272f081f27082f0a0c27170a09271f0a17170a090d0b08,
    0x011f1f27]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6892 : Checked
    (route true [0, 11, 6, 2, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f0a2717082f0a172f090a0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6965 : Checked
    (route true [8, 3, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080a090c0f0f0f0827080a2f2f08171f170a1727080b090a2f27082f1f0a171f17080c0b0a080c0d,
    0x011717083f1f0f0f08080f1708170b1f0f08270b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
