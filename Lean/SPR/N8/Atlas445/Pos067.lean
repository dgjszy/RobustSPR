import SPR.N8.Atlas445.Pos061

/-!
# Kernel checks of 830 closed cells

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

/-- 7 leaves below the indicated path. -/
theorem tilePos0352 : Checked
    (route true [6, 9, 7, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013717170827083f090b1f0e1f0c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0781 : Checked
    (route true [8, 4, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090b0a171f09170a08270f080e1727090c1737091f0c0a0b272717082f0a1f082f0a1f0c1f0e0b0d,
    0x01171f09170a2f2f2f09091f171f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0801 : Checked
    (route true [4, 3, 9, 8, 11, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0d0c270a0b270f08170f08170e0b170a090e3f2f0b170a1f17092f27091f090b2f0d270a0e2f080d,
    0x0f0a1f170b0b0f0f08091708170a272f090f0a270f081f0f080f0a0f08270e272717080b1f082f0e,
    0x012f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0918 : Checked
    (route true [1, 10, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f080a0f0f09270f080a0e0f1f081709170f090a27170a0f0f0a090e0d0c0f0f0a170f09370a0c0a,
    0x010f0f092f0a0f0f091f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1105 : Checked
    (route true [9, 5, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1115 : Checked
    (route true [12, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1165 : Checked
    (route true [8, 2, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1421 : Checked
    (route true [12, 7, 9, 1, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e083709170f0f08081f090b370f081f090e170f081f091f1f082f080a1f0f081f090b170f090e0c,
    0x01370f0f080f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1541 : Checked
    (route true [8, 3, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0917080e1f1f081f0f081f0e0c271717080d1f1f09081f17080b0937170f080f082f0e090e0c0d,
    0x01170f08170f080e1717081727080f0f0e08091f0f08170f080f0e090e0c1f1708170827]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1556 : Checked
    (route true [5, 8, 0, 2, 10, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f272f08080a2727093727090a0e271f2708081f2f080b2f271709083f371709080b0a2f37090e0c,
    0x011717082f0b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2128 : Checked
    (route true [6, 4, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f0808170f080a3f09171727081f0e0837092f170f08081f090a0b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2312 : Checked
    (route true [9, 4, 10, 1, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f170808170a090f0f1f0f0f0908370b0d170a090c0d2f0a0f0f27090d1f0a0b0d2f0a0908090d08,
    0x011717170f080f0b0c080f091717083f090d0f0f080f0f0f08081f0a0917270f0f0f0f1f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2452 : Checked
    (route true [10, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01373f0a2f1f080e1f1f0a1f17081717080a0c372f0a271f0a0c0e092f37090d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2561 : Checked
    (route true [7, 9, 13, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f2f08270a170f09370a0c0f0f08170b1f0f090a2f0f09170f090a271f090e0c0b0d0f0f081f0a09,
    0x01170f092f0a3f1f0a2f090b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3161 : Checked
    (route true [5, 2, 10, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a091f1f0a2f1f082717080a090c1f171f0a0b1f0f1f090b0a271708270a08171f1f0a090c0e,
    0x01170f081f0f080a1f1f0817]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3323 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3680 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3797 : Checked
    (route true [7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3943 : Checked
    (route true [0, 1, 11, 3, 7, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011737080f37090c172f080f37090c0b170a270d170a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3986 : Checked
    (route true [2, 1, 4, 9, 10, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4107 : Checked
    (route true [11, 5, 7, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2717080a2f08272f0a092f1f090d271708270a2708270f0a093f1f090d0a37271f0909172f090a0e,
    0x012f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4123 : Checked
    (route true [9, 13, 4, 5, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f082f27080a2f270a0c2f2f080d370e27270a08271f0a372f0a0c2f370a081f1f082f080d0b09,
    0x012f2f1f17080a270d092f0c3f08270e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4210 : Checked
    (route true [2, 4, 13, 12, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0a171f090c3f2f0a0d272709370a0b3f170a371f0a0c17170a2f0b2f1f0a0c0d27270a0b0908,
    0x011f2f092f0b271f0a270b091f2f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4842 : Checked
    (route true [10, 12, 9, 13, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f09171f0a170f0f080a09171f090d0e0f27082f2f0a090c]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4899 : Checked
    (route true [2, 0, 1, 9, 4, 0, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f09]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4987 : Checked
    (route true [11, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d0927080b0c092f0f0f0b0f270f0f0f0b0b090c0b090a2f08092f1f09080d0e0d1f1f081709080d,
    0x0117170a1f371f2f270a2f082f0f0f0b0f0f1f080b0f0a0b17270d1f081f1717270d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5112 : Checked
    (route true [8, 7, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5377 : Checked
    (route true [0, 10, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a2f170a1f27081717080a0c0b171f0827170a0b09172f090e3f27170a0b270f0a093f0e0a0d0c,
    0x272f080a171f080f0f08170a0b170f0f080b09271f090e0f0f080f0a0f0f08090f0f080e0a171708,
    0x0137170a2f091f17080e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5437 : Checked
    (route true [1, 4, 2, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0f08170a0c0f0f0a0f0f080f0a1717081f0a080c0b0f0f080f0f0f08170a0c0b0a]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5547 : Checked
    (route true [2, 4, 5, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08170a0c0f0f08170e170f080a170f081f0e1f0f080a0c0d0b0827170a2f1f270837080b090e,
    0x081f0a2f0f0a0f0f08170a0c0f0f091f0a0f0f080f0e0f17080a0c0d0b09170f081f0a0f0f08170a,
    0x0127170a17170c0f0f080a0f0f081f0a270f080f0f080a0c0d0b0f17]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos5552 : Checked
    (route true [4, 12, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17091f170808090e17170f0a0b0f0f080f0f08170a0b091f0f0f081f0a0b081f1717081708090e0a,
    0x0f090f0f090a0b090f0f080f0a0f0f0a1f080f0f080f0f080a0f0f080f0f080a0c0d0b08170f081f,
    0x010f0f0a0f0f080f0f080a0b1f0f0a17]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos5656 : Checked
    (route true [3, 8, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0a0e170f0f080a170f0f080a1717080f1f170a090a0c0e080d1717170f0f08080e080b090c0d0e,
    0x0f080f0f08081f0b2f1f1f080e170b0f0f17080a0f0f080f0f08170f080a0e080f170827170f0f09,
    0x0137170f17080f0b090c170f080f0f080f0b0f0f080f0f0a080f0f080b090c0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5850 : Checked
    (route true [9, 5, 4, 8, 3, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f081f0e0a0f17082f0f0f080a17090a170f0f080a0e0d0c08170f17080a090f0f1f080817090b,
    0x010f0f0f080f0f080f090a0c0f170a0f0f08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6055 : Checked
    (route true [1, 10, 0, 9, 11, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01170f0b2717080a1f170a2f0b0d1717081f0b37170b0a37170b1f0a170f08170b3f170b0a0e0d0c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6070 : Checked
    (route true [7, 3, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f3f1f27090e08170b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6643 : Checked
    (route true [3, 7, 1, 9, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f082f2f09170b272f082f0d2f0b08271f080d0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
