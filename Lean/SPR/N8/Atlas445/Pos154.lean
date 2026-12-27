import SPR.N8.Atlas445.Pos148

/-!
# Kernel checks of 714 closed cells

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

/-- 12 leaves below the indicated path. -/
theorem tilePos0553 : Checked
    (route true [4, 6, 5, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01173709171f0b1727081708171727080b27080a270c090b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0748 : Checked
    (route true [12, 1, 11, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0754 : Checked
    (route true [8, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1106 : Checked
    (route true [12, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1226 : Checked
    (route true [3, 8, 4, 7, 12, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b170f080f080f0f080b0c0f091f0f080e0f0f0e0f0e0a2717081f0b1f0e2717080f0e0a1f090d08,
    0x012f1f09172f082f0b0a2f09170f080f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1561 : Checked
    (route true [6, 11, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013727092f17092727092709080a370e173f0827090b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1567 : Checked
    (route true [13, 4, 5, 8, 0, 2, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x1f09080b2f172708370c370e080f2708093f1f0f17080e2f2f0a1727081f0e0c0d080f2708090b0a,
    0x011727081727082f0c370e080f2708092f272f0e]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1683 : Checked
    (route true [8, 0, 5, 6, 10, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f270b0817090b0a3f27091f0f092f1f0927090817171f08083f090d0b2717092f2f1709080b0a0c,
    0x01271727083f0e080f1f08091f172f081f270b2f090e080f1f08090b2f370f090817]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2149 : Checked
    (route true [5, 7, 10, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b171f0b0e0f170b17090a0f2708170f090b0f0f0f080b2f090e1f0f17080b170f17080b0e0a0c09,
    0x1f08170f080e0f1f0b170f080e0a0f0f08270b270f0f080b0e170f0f080b170f0f080b0e0a0c1717,
    0x0127]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2454 : Checked
    (route true [13, 12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e2f0d2708270a2f370a2f0f08270a0b3f0d1f1f0a370f0a0b272709083f0d0927170b1f090a0c,
    0x01371f270a2f1f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2502 : Checked
    (route true [5, 3, 8, 7, 2, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f082f1f0f08080b09272f1f081f0e090a2717080e2717081708170e0c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2625 : Checked
    (route true [6, 11, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0817270f080b0f080a1f0e1717081708170f080f080b0f0f080f0e0f080a09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2666 : Checked
    (route true [10, 8, 7, 13, 2, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708270a2717081f0a0c3727081f0f080a3f1f0a0c0d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2778 : Checked
    (route true [5, 10, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c092f0f081f0a1f1f09270a090a27371f17082f0a0b1f17080e091f27371f0a0b090a0f2f090c0e,
    0x012f2f2f0a0b2f08170c1f2f091717091f1f080a1f37090827271f0a0e0d0b1f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2784 : Checked
    (route true [9, 1, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117270817272f08082f090a373f090c1f2717090a08370d0f2708270917270837090c3708270d0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3268 : Checked
    (route true [2, 6, 5, 7, 1, 6, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x012f27172f0d091f08092f27172f0d09090c2f082717270d092f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3553 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3710 : Checked
    (route true [8, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3836 : Checked
    (route true [12, 2, 4, 5, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4070 : Checked
    (route true [7, 3, 8, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708173f27080f171708090c0d0b0a172f1f081f17082f090a0d09271f1f090a1f2f0a09080a0d0c,
    0x0f092f0f09371f2717080b1f080a272f1f080a2f08090d0a3f270f0f080a17090a171f090f1f091f,
    0x010f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4089 : Checked
    (route true [5, 7, 3, 1, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f090f1f09270b3708270e1f1f09270b271f0808090a17272f0a090c272f0a0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4434 : Checked
    (route true [1, 10, 7, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1709080a0c17170f0f080a0f090a3f17091717091f09270b271f090f0f0809272f080b080a0c0d,
    0x010f0f0f0f080a0a1727080f0f0a0f09170f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4592 : Checked
    (route true [8, 9, 4, 0, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c3f0e1f37091f2f090a1f1f0a0c1f1f0a0e3f3f0a2f0c2f0e08272f0a3708270f080c370e0d0b,
    0x012f270a271f08081f0f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4891 : Checked
    (route true [10, 13, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e0c0f170a0f1708171f080a0f0f080f0f080a090e17170a171f0a172708172f080a090e0c0d0a,
    0x01171f17090a0f0f0a0f17081f090f0f0817090a0e1f2f091f1f0a171f080f17080a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5037 : Checked
    (route true [0, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a270a09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5078 : Checked
    (route true [11, 10, 9, 1, 7, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d1f08170a090f172f0d2708170a090c37080b0d170a093f080d170a17372f082f0d2f08090d,
    0x01170f170f17370d2708170a090f17370d2f08170a090c3f080f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5324 : Checked
    (route true [8, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5448 : Checked
    (route true [10, 8, 0, 5, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717080f0f09270a27170a0e1f27090d0c27170a0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5928 : Checked
    (route true [8, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f080b092717082f17082727080b090a2f1f080c27370a2f08170c0d2f370a0e3f2f0c271f080e0b,
    0x01272f2f0b17]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5964 : Checked
    (route true [11, 0, 12, 6, 2, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x092f27270b090e0d2f170827270b270c0e08372f372f1f0b080e090b372f2f08092f171f08090b0a,
    0x013f2f092717081f270b090e2f27]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6160 : Checked
    (route true [12, 3, 9, 7, 11, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f08171708090e2f1f0b0b2727080a1727091f17090b2717090a1f2f092f27090b2f1f090a080c09,
    0x0127271f27080b271f080a271f0a0c091f2f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6240 : Checked
    (route true [2, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f2f1f17090b1f080b0c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6269 : Checked
    (route true [9, 1, 3, 0, 4, 5, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a271f090b081f0f081f0a2727080b0e1f271f0b09272f2f09092727090b081f1f370b090e0d0c,
    0x012f1f0b271f093f0b2f3f0b0e0d1f2f09270b1f1709]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6320 : Checked
    (route true [4, 1, 5, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f27272f0a0b270d082f0c09272f270a273f0b2f0c08090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6627 : Checked
    (route true [11, 6, 3, 12, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f27091f08272f0b27080a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6740 : Checked
    (route true [5, 4, 10, 1, 0, 9, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f172f0b0a0d171708170b1f2f092727090b0c09080a17270f080917270927270b090f3709080a0e,
    0x011717270809172f080b172f0a37270b091f2708171f090b]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6931 : Checked
    (route true [9, 11, 12, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f090a0c0f0f080f0f090a2f0f0f090a0e270f0f090a0f0f080f0f090a0e0c0d091f0f1709090b08,
    0x080f0f090a0f0f0f080a170f17080a0c0d090f17090b0f0f0f080a0f0f0f080a0c2f0f0f090a1f0f,
    0x010f0f1708090f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
