import SPR.N8.Atlas445.Pos153

/-!
# Kernel checks of 749 closed cells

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

/-- 23 leaves below the indicated path. -/
theorem tilePos0330 : Checked
    (route true [6, 5, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f0e091f1708271717080c170f08270d170c082f171f080c1f372f080b1f0c080a090b170e270c,
    0x011f2f170c37]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0633 : Checked
    (route true [12, 9, 7, 1, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0808270a0f0f080e27091f170b0f0f08172f0b27170e0d170a0c27090817092f27080f090e0b0c,
    0x01171f081f0f1708080b2709270f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0688 : Checked
    (route true [11, 5, 2, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f092f1727080b171f082f17090b0d081f270b0a2f270b092f27092f2708081f1f08270a090e0b,
    0x01171f08271f08082f0a171f0809371f090e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0727 : Checked
    (route true [3, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1303 : Checked
    (route true [5, 6, 4, 8, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f092f1f091f0b27080a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1407 : Checked
    (route true [1, 0, 2, 10, 11, 13, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f0a270c27091f1f090e272f082f090d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1893 : Checked
    (route true [12, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2257 : Checked
    (route true [12, 3, 8, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01370f17080f1708171f0f1f080b090a082f271708080e0f1708171f081f1708080a0c09]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2700 : Checked
    (route true [2, 13, 11, 12, 10, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f081717080a370e0c0d0b09371f0a27170a2f170a270e0c271f0a370e2727170a091f0e0c0d0b08,
    0x012717082f2717080a0b171f08270a170f0a17170a0f0f080e0c1717080f17080a17]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2837 : Checked
    (route true [2, 0, 5, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09271f0908171f090d372f0a37091727081f090a2f1f091f0f090a1f08083f1f1f090a0d0b370c09,
    0x01173f09270e173f091727090a2f2f0a0e1f1f1f08090d0b270c2f1f092f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2852 : Checked
    (route true [8, 9, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f37172f080a09170f17081f0e0f1708270e0b3f0c090e2f27171f080a2f0e2f0c090d0b171f090c,
    0x012f1f270a092f1f1f080a0e271f171f080a090d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3110 : Checked
    (route true [7, 5, 3, 9, 1, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0a27170a092f3f081f17091f1f08370e080b1717081717081f2708080b0a1727081717080a090c,
    0x011f27082f1f0a0827171708]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3137 : Checked
    (route true [10, 1, 4, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a091f0f0f0909081f0f270a090d271f081f090f0f09082717081f170809171f09081f0c0d0a,
    0x010f1f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3366 : Checked
    (route true [8, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3463 : Checked
    (route true [8, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3532 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3627 : Checked
    (route true [12, 10, 4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a093f080b0f173f2f080d170a093f080f17372f080d170a093f080b0c0d170a093f2f0a080d170a,
    0x01170f170f173f2f080d170a093f080f17372f080d17]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3889 : Checked
    (route true [0, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17092f080f17092f080b1f0a2f0d1f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3895 : Checked
    (route true [12, 9, 12, 9, 7, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3963 : Checked
    (route true [12, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4255 : Checked
    (route true [6, 5, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08091f270a2f370a0b1f172f090a0d170e1f082f171f090a2f371f1f090a0d0b1f2f0a08090a0c,
    0x01171709171f0a17170a0b171f1f090a0d1f2f09083f0e2f1f270b0a17270a08090a1f27]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4436 : Checked
    (route true [12, 8, 10, 7, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f09170f091f0b171f081f093f0b080a27172f08091f1f091f1f09091f270a1f1f0a09080a0c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4581 : Checked
    (route true [3, 8, 0, 9, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f27090e270b2f2f0a270b3f271f080a2f0b37271f080a0c0e0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4596 : Checked
    (route true [2, 4, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f270a0b2f1f0a1f1f092f0a0b09271f0a1f3f09170c2f2f080a0b2f2f08270a3f2f092f0a0b0908,
    0x013f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4855 : Checked
    (route true [7, 5, 3, 9, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a27170a1f0f090a0908271f0a171709171f080a09172709171f090a271f17090b1f1f090a09080c,
    0x01272f091717090a1f0f091f0a09372f1f090b1f170f090b]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5161 : Checked
    (route true [4, 10, 9, 1, 7, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c37080f0f0f09170a090f0f0f09170a090c2f080b0d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f0f0f09170a090f0f0f09170a09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5475 : Checked
    (route true [13, 2, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a17171f08171f080b0f0f08090e0f17080f0b0a270f0a0f0a0b0c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5556 : Checked
    (route true [0, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080b0f0e]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5674 : Checked
    (route true [8, 2, 11, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0f090a0f0f090f17090a0f0f090f0f080b170f08080f0f09170f090b0f0f09080a0c0e0d0b,
    0x0f08170a170f0f08090f27090a0c0e0d0f0f0f080a0f0f0f080a0f0f0f0809170f0f08090a0c0e17,
    0x010f0f0a0f0f080f0f080a0e0f0f080f0f080a0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5931 : Checked
    (route true [7, 12, 1, 9, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0117172f0908371f0b2f2f08271f0b09080a2f2f080c1f0b2727081f0b3f0c0e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5985 : Checked
    (route true [8, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f27372f0c080c0d]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6229 : Checked
    (route true [9, 1, 10, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a171709270a09081f2f091717090a0e271f2f0909172709271f0a0908271f2709092f080e0c0d,
    0x090a0f0f09370a0e0f17090f0f090a272f0917170a090e1f1f09270f080a0e0c171f090f0f090a27,
    0x011717090f0f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6553 : Checked
    (route true [4, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117172f081727081f171f270a090b082f0d1f0c0a09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6585 : Checked
    (route true [3, 1, 7, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x092f0b080a0c2f2f2709083f0f1f08090a2f0b271f2f0909270b1f1f2f08091727092f0b080a0c0d,
    0x011f1f091f17090a270b171f08171f08091f0b1f2708170b1717]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6677 : Checked
    (route true [8, 10, 5, 7, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117371f0f0a0b091f170f080b0a171727082f2f08271f0a0e0b09171f27170a0b090a0c]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6833 : Checked
    (route true [8, 7, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0b0f171f080b0a093727172f0b0c0b1f1f170a0b0a080c0d0b171727171f170a0b09170a0c0b0a,
    0x0f0a0f0f0f080b0f0f0a0a090f0f0a0f0f0a170f080a0b080c0f0f0f080b1f0a1717081f0a172717,
    0x010f27170a0c0f0f080f0a0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6844 : Checked
    (route true [4, 5, 3, 1, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x090b091f17080f0f081f0a0b17170827170a0b09080a2f1f081717080b1f17080f0f082f090b0a0e,
    0x01272f092f1f09091f2f092f270909080f17091f3f09080b271f082f170a0b1717081717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
