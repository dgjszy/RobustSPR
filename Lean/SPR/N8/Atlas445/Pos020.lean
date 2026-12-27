import SPR.N8.Atlas445.Pos014

/-!
# Kernel checks of 752 closed cells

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
theorem tilePos0071 : Checked
    (route true [12, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0491 : Checked
    (route true [1, 10, 13, 11, 9, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717091f0f17080b1f1f090c082f1f091f2f0b270e080d1f270827370b080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1021 : Checked
    (route true [1, 0, 3, 11, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0b0f0f08170a2f090c1f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1211 : Checked
    (route true [7, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1309 : Checked
    (route true [4, 5, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f091f08091f0f0f090b1708170c170e2f0f082f0b170c090a1717090e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1485 : Checked
    (route true [2, 13, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f170f080e27091f081f170b170a17081717090f080e1f1f0b1708171f090e0d0c1f2708090b3708,
    0x01172f0b370e2f081f0f08170e1f080d1f270809]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1546 : Checked
    (route true [9, 13, 4, 5, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x170b270e2717081f0e0d370f17081f0e0c171708270e0d2727082f0d2f0808172f082f1708080b09,
    0x012f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1673 : Checked
    (route true [2, 3, 8, 4, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717093f17170827091717080a1f27082f0a0d1f0c0e08]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2203 : Checked
    (route true [11, 1, 12, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270a0c080f092f170a080d0a270f0f0f08080f090c1708170b270f171708080c0f092f081f0b0d0b,
    0x0f090f0f0e080f0f0f08272f0f0e0a0c080f09170f0e080d0f1f170e081f0f0808170f1f080f2708,
    0x010f0f0f1708080c]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos2205 : Checked
    (route true [11, 8, 12, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f080f0f081f0b08090f17080f0f0f08080f0b0f0f080f0f0e080f0f0f08080b0c090d0e0b,
    0x08170b0f27081f0f0f080b080c090f0f080f0f0f0808090f0f081f1f0a170f0e08090c0a0e0d0f17,
    0x010f2708170f1708081f1717170808090a0e170f17080f0f080f0f08080a0e170f0f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2313 : Checked
    (route true [11, 10, 1, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f1f1f0f08082f0b0f1f17082f0b090c0d370b1f0a090d2f0a080d090817170817173708090d0a,
    0x011727090f0f0f08170a1f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2795 : Checked
    (route true [10, 13, 2, 11, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0a37091f2f082f09271f27080837090a271f090c08271f082709272f083f09370c080d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2817 : Checked
    (route true [9, 7, 11, 6, 12, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x011f170e171f3f0e080927270827270a0f27080e090d371f0e1f272717090e08090b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3013 : Checked
    (route true [9, 4, 7, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f09171f0827092f1f090f0f08170b2f091727082f09171f080b0d0c0e080f2f081f0b09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3085 : Checked
    (route true [10, 1, 9, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e271f0f080a1f170f080a0e082f2f27090a271f27080a0e271f270927080a1f2717080a0e080d,
    0x011f1717080a1f171708]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3152 : Checked
    (route true [5, 2, 10, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e2f1f090a171f083f0a090c2f270a270f080a2f1f0a1f0a092f1708370a273f091f17080a090c08,
    0x010f0f080f170a0b370d0f0f081f0f09080a27170a092f1f270808170f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3441 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3585 : Checked
    (route true [12, 7, 10, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f0a17090a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3641 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a093f2f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3643 : Checked
    (route true [8, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4246 : Checked
    (route true [12, 3, 8, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a08170b3f27370a08270b0a1f27091727092f27090908270b171f091f0b3f1f270909370b080a0c,
    0x012f2737]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4487 : Checked
    (route true [2, 8, 0, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f0f092f0a2727090e0c1f2f090f0f090a170f09370a0e171f091f170a090f17092f0a0e0c0d0b,
    0x01272f090f1f08170a1f0f0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4571 : Checked
    (route true [12, 10, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f1f1708090a0c173709172f090a2f1f080c0e371f1708093f3f090a372f0a0c27270a270c0e08,
    0x013727081f1f08092f1f17080b271f08090a1f1f1708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4572 : Checked
    (route true [2, 11, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0827081f17080a0d1f27083f1f0b170a2f2f0b1f0a08372f08270a0d0e0b271f08170a1f1f080b09,
    0x013f2f27082f090c1f1f080a2f370b2f0a08271f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4864 : Checked
    (route true [1, 3, 6, 11, 5, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0b271f17080a090e0a0c2f171f0a2f1f08091f2717080a270d17270a090c0a080f1f1f090a0d,
    0x011f271709171717080a0f170a090e0a2f2708173f0a270d17270a1f1f17]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4892 : Checked
    (route true [2, 4, 5, 3, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081f0a2f1f08083f0d1709271727080908]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5051 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5157 : Checked
    (route true [0, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5459 : Checked
    (route true [1, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a2f27081f17080817091717080f0a0a170f0a0b0c]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5478 : Checked
    (route true [8, 10, 6, 9, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f0a090e0a0f0f081f092f0b17170a1f1f0a08171f0a1f270a080b272f081f1f0a08090a080d0c,
    0x0a0f1f0817092f0f09170f0f0a0f0f080b0c080f0f08090a08371f09171f0a17091f1f0a171f0a0b,
    0x010f0f0f080a1f272f0a0a080f0f08170f0f080a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5568 : Checked
    (route true [9, 4, 5, 0, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2708080a1f1f0908171f0f0f080b270e08170917170a0f0e0f08080b091f1708372709091f080e,
    0x011f2f0a37080f0f080f0f0808172717170808090c0b0f1708270e17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5775 : Checked
    (route true [10, 1, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0f0f0917093717090a0d171f0817090f0f080f090a0f0f080f0f080a1f0927270817090a0d08,
    0x01170f090f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6100 : Checked
    (route true [3, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01171727080f0b08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6494 : Checked
    (route true [13, 12, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f0f0f080f0b0809171f08171708171f081f0f17090a371f2f0b0a080d0e171f080b090c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6611 : Checked
    (route true [2, 13, 4, 12, 7, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0d0b3f270b2f270a0b091727092727082f1f080c0b2f0e271f082f0a2727082f1f0a1f0e0c0b0908,
    0x012f3f0b170e2f371f0b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6618 : Checked
    (route true [8, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x083f0b2f0e090a271f1f0b1f08372727080b3f080a2f0e090c171f27270a0a2f0c170e090d0b170e,
    0x011f17170a3f0a1f0e091727270a091f080c171f0a0d2f1708170b2708271f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
