import SPR.N8.Atlas445.Pos002

/-!
# Kernel checks of 762 closed cells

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
theorem tilePos0181 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0257 : Checked
    (route true [7, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0287 : Checked
    (route true [5, 7, 9, 1, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270e271f271f0a081f091737171f080c0b0a1f2f0a0e082f090b2f27171709081f091727090e0b0c,
    0x01273f2f0c08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0460 : Checked
    (route true [9, 3, 4, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0137372709172f090e2f2f09170e0c272f270908272f080e0d081f2f1f09270b0809]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0512 : Checked
    (route true [4, 12, 10, 7, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a1f0f1f090a270d090a170b1f270837092f0b2f270a2f0b0a2f0b2f2f081f0b372f0a0a1f0b0908,
    0x01371f1f09091f2f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0638 : Checked
    (route true [9, 7, 13, 3, 9, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e080f2f080b090c3f0f17081f0b0e1f0b27170b2f27080e1f0b0f17082f0b27091717090b090c0d,
    0x012f272f090e1f0b1f1f1f0b091f0b1f0f1f0817]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1269 : Checked
    (route true [0, 9, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e270d0a271f08271708171f0809270d1f17081f1f08092f0d0b0a1f2f1f1f080b090e0c2f08270d,
    0x012f2f1f092f1f09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1439 : Checked
    (route true [12, 0, 3, 11, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f091f08271f081f270809271708080b2f171f0917080b0c0a2f2f0f080b1f0c270f08170c0a0e,
    0x012f3f2f082f0e091f270827270e2717081f0e08090b2f2f27080b2f080c]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos1549 : Checked
    (route true [13, 4, 12, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f09082717080f0f080f0e0c170f0e09170f0e170f08170e0c171708270f0e0c090d0f0f0e080b0a,
    0x080f2f080f0f0e080b090f1709170a170e1f0f0e090f0f090f0e0f0f090f0e0c0f0f080f0e090d17,
    0x011f2f081737170e090c370f0f080f0e0c2f090f0f080f0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1702 : Checked
    (route true [11, 13, 12, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127372f271f09080f17080b090e27371f0a0e271f080b2737081f0a1f1f080b090a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1834 : Checked
    (route true [11, 8, 10, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f3708090f0f080f08270b271f0a17082f0f080b0d0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2054 : Checked
    (route true [4, 5, 8, 0, 3, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082f090b1f0f0f080837090f2708170f0e1709080b0a1717082708170f081f090b1f0f0817090a0e,
    0x01170f09171708170c1f09080f170f0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2057 : Checked
    (route true [7, 3, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17091709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2079 : Checked
    (route true [3, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09171f2709080f2f08090c27371717080e370908172f0f0e2f09080f17082f090e0c0d080f1f0809,
    0x010f1f0f27080e27]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2085 : Checked
    (route true [9, 10, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f0827091717090c0f17081f0e0f2f08091f2f09172f080e0c0d080f170809]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2322 : Checked
    (route true [13, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f1f3708093f172f08092f1f0a3f0f0a090d0a3f0b0c170f090f0f0a0a090f0b]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos2325 : Checked
    (route true [5, 4, 8, 12, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0837170b17080d0c081f17170a170b27090c171f1f0b0f0e0c080a090f171f0f0808090b0e,
    0x2f0f0f08170b090a0f0f080f0b170f080f0f08081f0b270f0f08170b090e0a0d0c1f0f090f0f080f,
    0x01171708170b0f0f091717080a090f0b17170817]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2698 : Checked
    (route true [4, 12, 10, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f170a2f0e272f090c2f171f08091f1f080c1f0e0d0b091f1f0a2f2f270a09370e0b080a1f370a0e,
    0x011f271f17080a3737081f0e0b091f2f0a1f2709]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2772 : Checked
    (route true [10, 7, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709171f080a0e0937270a3f0e270c171f080f1f0809270c2727090a272f081717080a2f0c0e090d,
    0x01170f08270a1f1f0a0e0f0f0827091717090a1f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2801 : Checked
    (route true [0, 12, 3, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0e0f0f0e0b0f080f0f0e0a170f090f0e170f090a0c1f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3201 : Checked
    (route true [12, 10, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3301 : Checked
    (route true [13, 11, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3408 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3501 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3576 : Checked
    (route true [2, 11, 5, 7, 5, 3, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092708372f092f080a1727092f082f2f080a0c1f27092f080b092f271f090a2727090b2f27090908,
    0x010f2f092f081737090a2f1f082708270c0b2727]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3779 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos4908 : Checked
    (route true [9, 7, 12, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a08170f090f0f090a170f090f17080a270f170a083f09271f0f0a080f090a0c080d0b2f0f0a090c,
    0x090a0f170a0f370a0f0f08092f0f0f080a0e0c1717081f0e0a080d0f0f0a171f0f0f0a080c171708,
    0x01170f0f080f0a17090c2f170f08081717080a0f0f0a170f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5031 : Checked
    (route true [12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a093f270a080d170a,
    0x01170f170f173f2f080d170a093f080f173f3f0c2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5219 : Checked
    (route true [2, 1, 7, 11, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5630 : Checked
    (route true [12, 3, 8, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e0f0f0b170f0f080a0f0f080f0f080e080f1708170f0f080e080b09170f17080f17080b090c0e,
    0x011717171f080f0f080b]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5722 : Checked
    (route true [5, 0, 8, 10, 9, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708091f0f0f08090b1f1f08171708171f09080b1f170927170f090b08090a1717081f1f090a0e0c,
    0x0f0f08090f1f080b2f0f0f08081717081f1f09080b0f1708170f0a08090a1717081f1f090a0e2f17,
    0x01170f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6301 : Checked
    (route true [0, 9, 4, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127270a1f0e37270b27270b0a1f270a0c2f1f080e0b2f272f0a170e0b0d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6387 : Checked
    (route true [5, 3, 8, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08092f1708271f0a272f0a270e0b1f2f17080b08090a270e271f2f0b1f271f080b27080a09170e0c,
    0x011f2f17082f0b270e3f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6531 : Checked
    (route true [2, 3, 1, 11, 6, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f09170f080a171f091f0f080a0c1727092717080a1f1f2f09090c0d370e271f0a08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6670 : Checked
    (route true [13, 3, 5, 0, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f17093f271f0a1f081f0b1f0f080f0b0a0e0c]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos6926 : Checked
    (route true [2, 4, 12, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f090a0f0f080f0f080a270f080c0e0f1f092f0b0f17090c270f081717090a1f27090c0e0d0b0908,
    0x1f080f0f090a0b09271f0a0f17091f0b170f0f090a170f08172f090a0e0d0b0f0f091727080a270f,
    0x01172f09170f17080a0b27170a0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
