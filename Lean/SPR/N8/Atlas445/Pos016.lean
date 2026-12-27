import SPR.N8.Atlas445.Pos010

/-!
# Kernel checks of 732 closed cells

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

/-- 14 leaves below the indicated path. -/
theorem tilePos0602 : Checked
    (route true [0, 2, 1, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f09271f0a170e0b1f1f0b271f0a1f0e0b1f2f0f090b0c0d2708]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0630 : Checked
    (route true [0, 1, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170e1f0a270f0f080f0e0b0f2f0b270f0f080f0e0c2f0a0f090b0d0f081f0f090e17270f090b0a0c,
    0x0117170b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0669 : Checked
    (route true [1, 12, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f17270808270b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0947 : Checked
    (route true [2, 6, 11, 5, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127170b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1029 : Checked
    (route true [10, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0c0b272f2717080c271708091f0f090a1f1f092f09080b17372709270a2f1f08080b0c0d2717080a,
    0x01373717091f0a3708270f083709]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1227 : Checked
    (route true [0, 10, 8, 4, 7, 12, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f080c1f0e0f0f080f0e0a0f091717081f0a270827092f17092f080c3f0e1f0f080f0e0a1f090d,
    0x01171f080f0f08081f0f080a17092717080f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1514 : Checked
    (route true [6, 11, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f272708080f0f08091f1f080f090a270e272f271f0808170e08370927271f17080c081f090a0b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1563 : Checked
    (route true [6, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082f17091f1f080c271f090d08270e171f170808090a1f2717091717082f0c0d170e08271709090b,
    0x01171f2708082f1709091727]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1599 : Checked
    (route true [0, 10, 13, 2, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08271f090a271f1f1f080b091f27090a0e0c273f0b370a2f270a27081f17080a2f3f170a090e0c0d,
    0x011f1f0b2f082f17080a371f17080b271f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1751 : Checked
    (route true [4, 6, 0, 5, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1727080908172708172f08090d271709172f08270e1f170909082717093f1f0e27170909080d0b0a,
    0x01171f08272709092f1f1f09090b171709172708]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1812 : Checked
    (route true [5, 0, 4, 2, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f08270f0817090a0e1f2f0b2f0a2f080d0c0f2717081f090c0b2f170b0a17170817080f0b0f0a09,
    0x012f170a27092f0f082f17081f0f080f090b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2213 : Checked
    (route true [5, 6, 3, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f170b080e09081f2f2f090e3f2717080f080e170f081f170f0e090e0d1f171f08080b080a090c,
    0x0127371f17170817172f0e083f0f0f081f0b09171f080f0b1f170b080d0a0c0e081f0b093f1f1f2f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2387 : Checked
    (route true [8, 11, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a17091f0d0a172f0a2717090a17270a170f090a0e17370a2717090a172f0a1f0a0e0c1f170a0d0b,
    0x01171717090a1f0f0f090a0e1f1717090a1f0f0a0e0c0f0f0a0d1717]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2494 : Checked
    (route true [9, 11, 0, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271727082f2f090a1f1f080c17270908370d270e171f082f09170f080e2f082f0d0b09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2740 : Checked
    (route true [13, 0, 3, 12, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011f0f0f080f0f0a0b083709171717170b080e0a1f0f1f08270a080f1708092f3717090e0a0c]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2961 : Checked
    (route true [12, 10, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a0c0e170f0a1f0f0f080b0f17080a0c170f0f080b0f0f080a0f17082709170f090a0c0e09,
    0x011f0f080f0f080a170f081708170f080a0c170f0817080f0f080a271f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3004 : Checked
    (route true [6, 5, 10, 2, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f08090b271708170f081f090b2f17083f090d0a2f270a2f1f2f08090b1f17082f1f080b0a080c,
    0x012f1f092f1f080a3f270a081f17082f092f1f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3273 : Checked
    (route true [13, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3477 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a09372f0a080f173f370b2f083f370b2f080c0d170a09372f0a080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3597 : Checked
    (route true [0, 11, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3685 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3692 : Checked
    (route true [5, 3, 11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3719 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f37092f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3739 : Checked
    (route true [0, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3900 : Checked
    (route true [11, 9, 7, 1, 11, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a093f080d170a0f2f0927080d0b,
    0x01170f17172f0d172f0d0c0d2f08170a0937080d170a3f0d]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4425 : Checked
    (route true [5, 1, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170b370f17080b0a0f170a09080a2f27091f092f2709370b1f1f09080f0f080f0f080a090a0e0c,
    0x01270f0f0a170b0f090a37170f0a1f0b17090a0e1f1709170b1f0917170a2f0b0f0f0a09171f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4731 : Checked
    (route true [1, 9, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f092f0a2f1709171f080a0c0e080d1f2708271f0f090a0f1f081f0b1f0f17080a370b0e0d080b,
    0x01170f0a170f0a0f2f08270a0e08170f090f17080a1f1f0b0f17080a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4913 : Checked
    (route true [9, 13, 4, 5, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f0a2f0b1f0d2f2f1f092f080a2f0d09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4971 : Checked
    (route true [0, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081709]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5067 : Checked
    (route true [9, 1, 7, 4, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0937080d170a3f27080d0c170f172f0d170a092f080f172f0d170a092f080c2f080d170a2f0d0b,
    0x01170f17172f0d370b2f080d170a0937080d170a3727080d170f17172f0d370b2f080d17]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5509 : Checked
    (route true [10, 7, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170827091f17080a2f1f1f0808171f08092717090e2f17090c1717081f090a0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6466 : Checked
    (route true [5, 0, 9, 11, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f090a271f1f0a090c0e271f0a270b2f17091f0b1f1f081f0b2f270b0a0c0e09271f0a2f09270b0b,
    0x011f1f09270b2f1f1f0a090c1f2f091f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6562 : Checked
    (route true [0, 1, 9, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x171727080a0d273737370e0d1f0b09172717080927080e1737270b090c17371f0b1f0e1f0c090d0b,
    0x010f2f091f171f092f1f2f0a080b1f370a0d090a171f1f2f0a0a090e1f0f2f090a0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6714 : Checked
    (route true [11, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f0f2717081f081f17170f080b090e0c0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6778 : Checked
    (route true [2, 7, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01371f0a3f1717080f0a0c091f172f0b1f0a1f0f081f0b0f1f0b2f0a0c0d0e173f170b0c090b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6933 : Checked
    (route true [12, 8, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x17080f0f08170b0f2f091f0f0b0b170f0a1f0f0f080c0b080a09170f0f08170f081f27080b0a090c,
    0x0127]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
