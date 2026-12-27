import SPR.N8.Atlas445.Pos057

/-!
# Kernel checks of 745 closed cells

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
theorem tilePos0270 : Checked
    (route true [8, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0348 : Checked
    (route true [9, 1, 11, 13, 12, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270a170e090e0c373f27170f08082f170f08080a090e272f27170808092f1f0f080b1f080e0c0d08,
    0x0127271f270c27090c0e1717081f27080f0f080b0e1737081f0b2717]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0461 : Checked
    (route true [1, 10, 4, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2708270c2f0b2727080a37270b2f0927370b0c2f271f090b0e2f3f0b0a1f2f0b2f091f1f080a0d08,
    0x0127]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0664 : Checked
    (route true [1, 5, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f27270b082f0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0807 : Checked
    (route true [2, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x270d0d09270c171717173f1f0b0f080d0f2f170f080b0d0a090d091717270f080d090c0b0d0f0809,
    0x01172709272f0c0f0f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0886 : Checked
    (route true [8, 10, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x082f090a272727090b270c1f0e370a08270f08271f0a092f0c2f27090a2717081f0a082f0f080e0d,
    0x011f170a17170a09171f090c2717080e2f17]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0929 : Checked
    (route true [1, 7, 6, 11, 7, 9, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x08370a2f0c0d090c0f080d0d090b1f2f0f08170f2f0d170f17270d0f080d09270c0f080b0d090d0a,
    0x080f1f0f270f080d270f080c090f080d090d27170817080f172f1717270d0f080d092f1717270d0f,
    0x010f170f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0998 : Checked
    (route true [9, 8, 7, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080b09080c171717082708271f0827080b0d0f1f092f170b0b2f2f1f0a0927271f08090b080c0b0d,
    0x010f0f0f090f0a0c17371f0b0c0b2f270e1727092f17171f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1093 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1199 : Checked
    (route true [11, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3,
      9, 1]) := by
  apply checked (s := stream [
    0x09090f0f0f09090a0c0d080f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0d0809,
    0x010f0f0f0f0f0f0f090f0f0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1635 : Checked
    (route true [3, 13, 2, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f080d0e0827170b171f0f080e270b171f0837171f0b170b090e270f08171f0b17080e0a0d080c09,
    0x011f37170b0d1f271f2f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2026 : Checked
    (route true [5, 0, 8, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e272f0f0f080e2709081f0f0f08081709170f170e080b0a17170f08082709271f0817090a0e0c,
    0x01170f1f08081709170b0f170f0e081f091f1f08371f0e0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2162 : Checked
    (route true [9, 4, 12, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0808270f2708270f0e0a090c081717171f0808080b09270f17081f17080817171f08080b090e,
    0x01171f081f1f17090c27]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2453 : Checked
    (route true [11, 6, 12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f0a1f370a2f080e3f3f0a090b372f090d1f270a0827170a3f170a0b2727090d3f2f0b093f080a,
    0x012f370a1f1f0a09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2972 : Checked
    (route true [2, 11, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090a27170a1f170a090d1f27092f0a3f170a091f1f09270a2f170a090d0b1f270927170a0b08,
    0x01371709]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3055 : Checked
    (route true [11, 13, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27170b2f2f081f0b090e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3181 : Checked
    (route true [2, 0, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f0e2708270c0d170f08170f080a170f09093727090c2f1708270a170827170a092f0f080c0d0b,
    0x011f170a170f090917270937170a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3455 : Checked
    (route true [0, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f37082f0d270a09370a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3547 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3767 : Checked
    (route true [7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3822 : Checked
    (route true [8, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3976 : Checked
    (route true [12, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4225 : Checked
    (route true [7, 9, 13, 11, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a172709171f090a0b1f2708270a2f1709370a0b09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4564 : Checked
    (route true [12, 3, 1, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f2f083f27090a0c0e3f1f0a2f1f1f08081f27080a0c1f2f082f2f0b0a2737092727090a0c0e08,
    0x012f370a271f2f08]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4725 : Checked
    (route true [0, 9, 4, 7, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f081f0b171708270b0a1f3709171f090a0c0e0d27370a1f0b0b270f091f0b0f1708370b0a3f0b09,
    0x01271f0a0f0f09270a0c271709171f080a171709171f080a0c0e1f1f0a270b1f27091717090a0c1f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4785 : Checked
    (route true [7, 12, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f27092f090c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4813 : Checked
    (route true [9, 11, 0, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f080e0f17081717080e0817270f0908090f2f080f0f08090b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4906 : Checked
    (route true [0, 12, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f090b170a1708372f0a0f091f1f0f090a0f090b270f080f0e0a0f0f08080c1717080a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4928 : Checked
    (route true [7, 10, 1, 9, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17270817090a0e1727082f091f1f0a17170a17170a0b08171f08090a1f1f091f17082f090a0e0d0c,
    0x0137171f080f090a0f1708170b0f090f0f080f17080f0f080a0817090a1f0f09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4967 : Checked
    (route true [11, 5, 9, 8, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f370a271f08092f080e2f1f082f1f08092f080b2f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5102 : Checked
    (route true [10, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d092f082f080f172f0d170a2f08092f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5534 : Checked
    (route true [5, 3, 8, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0e091f271f0b270e091717081f0e0c0d080b091f1f1f081f2f080b090e1f1f1f082737080b090c,
    0x011f1f0b0f1708172f080a2f1f17081f2f0a2f0e0d0908272727090817171708]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5677 : Checked
    (route true [4, 13, 2, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f27091f0f081f0a0e1f27090a0b1f270f091f0a27082727081f091f1709081f17090a0d0b09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6304 : Checked
    (route true [0, 2, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2709270a2f1f2f091f0a0e0b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6818 : Checked
    (route true [11, 5, 9, 8, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x2f1f082f270f0f0a0b0f0f081f0a2f1f0a0c0d090b271f082f272f0a0f170a17170a0c0d090b0a08,
    0x012f1f08271f080a1f27080f0f0a2f0f0a0c1f2f0b2f171f080b0c0d0b3737270a0b0a09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6890 : Checked
    (route true [9, 11, 13, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0d0f0f080b0f0f0f080a0f0f0f090a0f0f0f090a170f080f0f08170e0a0c0d0e2f0f0f08080b0809,
    0x011717080f0b0f0f0f080a0f0f0f080a0c170f0f090a0f0f080f0f090a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
