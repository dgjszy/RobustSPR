import SPR.N8.Atlas445.Pos182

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

/-- 1 leaves below the indicated path. -/
theorem tilePos0091 : Checked
    (route true [8, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0226 : Checked
    (route true [9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0517 : Checked
    (route true [1, 6, 12, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01371f0b0f0a1f0b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0613 : Checked
    (route true [12, 9, 7, 1, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f17081f09172f081f171f080b270a08171708170f08080c27092f17080e0b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0622 : Checked
    (route true [8, 6, 10, 13, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f09081717081f0a0f0f080f0b0f0a09172f09170f1f081f0f0808170f080a0e090c0b0d1f270b0a,
    0x01171f092f0a27082f1f081f2f081f0a090b171f0f0f08090e2f17080a271f1f08090c1f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0790 : Checked
    (route true [10, 9, 8, 4, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01371f09171f09270a2f080f1f09270a0d0e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0901 : Checked
    (route true [13, 4, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x013f370b0f0a1f09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0922 : Checked
    (route true [9, 1, 7, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0c0d0f0f0a171f0a0f0f090f0f090a080c0f0f091f0b0f0f090f0f090a17170a0f0f0a09080c0d0b,
    0x010f0f090f1f080f17080a0c170f0a0f0f090f17080a0f0f090f0f090a08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0967 : Checked
    (route true [11, 12, 10, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a171709370a0c1f3f0b1f0a2f27091f17080a0c080d0b2f37270f092f080d0b09171f17080b0a0e,
    0x011f1f081f0f090f0a0b0f0a1f1f1f081f0a0d170f0a3727090c371709270a08170f091f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1389 : Checked
    (route true [13, 11, 8, 5, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x091f1f080c0d27170909080b270f09172f0b1f0e3709082717170e171f08270e0d082f0f09090b0a,
    0x011f170917091f17091f0e171f08170c1f0e0d2717090908172f08170f0b1f1f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1494 : Checked
    (route true [0, 3, 9, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1591 : Checked
    (route true [4, 12, 0, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f272708270e0a093f2727082f0c1f2f08270c2f27081f0e080b090a2f1f17080a0e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1617 : Checked
    (route true [11, 5, 0, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0a091f1f081727082f1f0a08090b3f272f170f08080b090e2f0f08171f090b172f0f080b0e0a,
    0x01271708171f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1864 : Checked
    (route true [2, 11, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f0b370f0b0f0a09270b2f3f271f082f0b0c0e370a2f1f0f08080f0a09170f080b0d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1996 : Checked
    (route true [7, 12, 4, 8, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f090d2f0a2f09170b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2167 : Checked
    (route true [1, 11, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0817080f0a271f080f080c0d0f09270f0f081f08170a1f0f08170b1f0a0d0f090c0b0f0f080f0b0a,
    0x010f1f0e1f080f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2290 : Checked
    (route true [4, 5, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f0f17082f0b08090a1f1f092f090b2f371f09081f172708080f1f08090a1f171f082709080b0e,
    0x0b2f170909082f17091f1f0b170f090f17080e0c080f1708170b0f0f093f0b17170b2717090e0c08,
    0x010f170927170e1f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2409 : Checked
    (route true [1, 4, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170827170a0f0f0817090b0d170a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2635 : Checked
    (route true [9, 4, 13, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f082727092f0e082727082f27090809]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos3101 : Checked
    (route true [2, 3, 5, 1, 11, 6, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f091717082f090c2f0e1f17090f0e08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3473 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4067 : Checked
    (route true [12, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4223 : Checked
    (route true [2, 13, 11, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0927170a0b09271f0a171f09171f080a171f081f0a2f1f0a0c0d0b3f1f0a272f08171f080a0b0908,
    0x01171f09271f0a0b1f1f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4356 : Checked
    (route true [4, 12, 0, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f1f09172709083f0e0d1f1f092f270908090b1727090e2f2f09371f0a2f2f08090b271f080e0a,
    0x012f1f08272708091f1f09272f09]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos4416 : Checked
    (route true [13, 11, 5, 10, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d082f1f17090b171f0b09170f090f0f080a0f0f0a091f2f090f1708170a0b170f091f0a090d080a,
    0x0a171f08170a0b171f08170a091717092f0a171f08170a1f1f091717080a0c0b170f0a1f0f0a0b09,
    0x01272f091727081f0a0b2f0f090f0f0a0b090f0f080f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4663 : Checked
    (route true [0, 5, 10, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08081f17080e0d0b091727090c1f0f082f0a2f0e2f1f081f1708270a1f17080e0b09171f090c0a,
    0x011f0f081727092f080b1f17080e1f1708170f080a1f1f082f0a171708270a270e082f1f0a2f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4880 : Checked
    (route true [7, 5, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17171f2f08090a171f0a171709171f090a09172708171f090a171f0a1f1f08272f080a0b09080a0c,
    0x1727091f2f0a0b371f0f090a09171f0a171f08170f090a171717090a0d0b1f1f082717090a09080a,
    0x010f2f27090a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5090 : Checked
    (route true [2, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f17172f0d1717270d091f080b172f0d1717270d0927080b0c2f080d09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5318 : Checked
    (route true [0, 3, 11, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f0809270a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5426 : Checked
    (route true [4, 5, 2, 11, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b27080a0b2f3f370a2f080e271f082f1f080a2f080b090d1f1f08270a27370a0b272717080a0908,
    0x011f2f270827082f1f080a2f17082f2f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5461 : Checked
    (route true [0, 12, 4, 3, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717081f1f081f1f08080c0b1f1f1f081f1f081717080b0c0e091717081f0a272f080b2f2f08090a,
    0x012727081f1f0a1f1f0a081717081f080d0c]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos5773 : Checked
    (route true [11, 9, 12, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a090f0f08171f0a0a0f1708171f0a0a17170f080a170f080f0f090a0c0e0d0f0f0f080a090b08,
    0x0f0f080f0f090a170f17080a0f0f080f0f090a0c0d0f0f0f080a090b17370a171708270a0a271717,
    0x01171f091717090a0f0f081717080a09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5893 : Checked
    (route true [3, 1, 2, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f3f0e2f2f081f0b2f272f082f0e090c08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6231 : Checked
    (route true [2, 1, 7, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370a082f370a0f1709171f090a080c1f170a1717091727080a08271f0a171f091f2f080b080c0d0b,
    0x010f0f0a271f0a0c1f2f082f0a0d0f0f0a0f1f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6547 : Checked
    (route true [5, 3, 0, 11, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f2f090a0c090a0f270a271f1f0a27370a171f0a08172f0a0d0b090a17171f2f0a09270d0a0c0e,
    0x0137270f170a0f0f0a171f0a0b0e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6679 : Checked
    (route true [3, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f08372f081717081717080827271708170b0d1f1f082727082f2f27080a0e0c2f0b090d0e0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
