import SPR.N8.Atlas445.Pos165

/-!
# Kernel checks of 820 closed cells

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
theorem tilePos0008 : Checked
    (route true [8, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0085 : Checked
    (route true [7, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0126 : Checked
    (route true [7, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0494 : Checked
    (route true [9, 7, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0a1727082f0a09370b271f081f1f08092f0c271f090b0c1f1708171708091f0e2f0c3f2f090b0e,
    0x011717082f0b2f1f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0824 : Checked
    (route true [0, 6, 12, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012717091f0f082f0a0b3709372f1f0a0b0a]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0834 : Checked
    (route true [3, 9, 7, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f0f08092f0f080b0a172f17172f0d2f0b0d090d272f17172f0d270b0d090d0a17080917080d0c,
    0x011f273f1f08371f080a172f172f0d2f0b090f080d090d17080d1f0f1f090a3f270b2708]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0964 : Checked
    (route true [4, 5, 10, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012727080f2f092f2f17080f0927080b090e]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos1068 : Checked
    (route true [0, 11, 12, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0a0f0f08270a0f0f08170a0f0f08170f080a0e0d0c0a0b0f0f0a0f2f0a0b170f091f1f0a0b0a09,
    0x0c0d2f27090a0f0f0a0f0f092f17090e0c0f0f081f0a0f0f090f17080a0f0f080f0f080a0e0c0d0f,
    0x010f17080f0f090c0f0f09171709]) (n := 100)
  decide +kernel

/-- 71 leaves below the indicated path. -/
theorem tilePos1148 : Checked
    (route true [4, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d080a,
    0x0a0c0d080f0f0f0f0f09090f0f1709090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09,
    0x0f09090f0f0f09090a0c080d090f0f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c080d09,
    0x010f0f0f0f0f09090f0f0f09090a0f0f0f0f0f090f0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1565 : Checked
    (route true [1, 0, 2, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f081709]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1586 : Checked
    (route true [6, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f2f272f080b2f0d0a09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1726 : Checked
    (route true [12, 6, 3, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f080e1f0f0c2f090f0f080f0c0e0d0f2f090f0e0f0f0e170e0d0817171f080e0f0f0e080b090c,
    0x08170f0f0e0c170f08080e0f0f080b09170f080f0c0f0f0b0e170f08170c270f080e0d170f082709,
    0x011f1f170f080c0e170f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1895 : Checked
    (route true [3, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2709272f2f0908172f090c1f27092f0c0d272f080e0827172f0827092f27090e17270827090d0809,
    0x012f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1929 : Checked
    (route true [3, 2, 13, 11, 12, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f172708270e370b27270b270b2f37090c0d081f2f1f09270b0809]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos2364 : Checked
    (route true [3, 1, 0, 9, 1, 0, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f09090c0b0d0f0f0f0f09090f0f0f09090c0f0f1f09090f0f1f09090c0b0d08270a0d090c2f0a,
    0x0f1f0f08090f1f1708090c0b080d270a0d090f0f0f080f0f0f0f09090f0f0f09090c0f0f0f09090f,
    0x010f0f0f080f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b0f1f0f08090f1f0f08090c]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2985 : Checked
    (route true [13, 12, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0f080a0f2708270a0f0f090f0f080a080d0b091f1f0f080b1717090a1f3f0b1f0a090a0c,
    0x0f0a080e0f0f09170a27080a171f091f0f080a0f0f08170f08270a0e1f27090a0b1f1f090f0f080a,
    0x01170f0a1f0f0a1f0f08170a0b0f0f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3312 : Checked
    (route true [11, 5, 9, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7,
      3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f2f083f2f080c0d170a09372f0a080f173f3f0c0d170a09372f0a080b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3840 : Checked
    (route true [13, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0917270a37173f0a2f080d271f17080a090e0a0d0c172727092f172f1f17081f090a0d0e0c0d0b,
    0x012f2f270827090a1717370a0a0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3890 : Checked
    (route true [2, 7, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f090d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4111 : Checked
    (route true [11, 12, 7, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17081f17080a0b3f2f0a09271f0a3f1f0a0b27170a090a1f2f092f1f0909170e2f170f08090a0e,
    0x011f0f08170f080a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4151 : Checked
    (route true [12, 7, 1, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717081f091f37082f2f08271f08080d172f080b2f272f0808090a2727083f1f1f08090a270e0e0c,
    0x0127273f081f090a271f1f081f090a0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4165 : Checked
    (route true [6, 5, 3, 1, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371727091f17080b270c092f1708081f0e2f1727090f08090a1f17080c]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5019 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f080937080c172f0d2f082f08172f0d2f082f080c0b0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f172f0d2f080937080f172f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5045 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5110 : Checked
    (route true [4, 10, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f08170a090f173f0d2f08170a090c3f080b0d170a090f2f09080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a090f173f0d2f08170a090c3f080f173f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5495 : Checked
    (route true [11, 9, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0f0a0f0f0f0a0a0f0f0a090e170f170817090a0d0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5651 : Checked
    (route true [2, 4, 0, 5, 10, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a270f0f080f0a09270f080a0c0e0d0b170f0a27080f0f0a37080f0f080f0a170a171f0e080d0b09,
    0x011727090f0f080a170f080f0f080a170f080f0f080a0f0f0817]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5735 : Checked
    (route true [7, 2, 4, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f17091717090a272f09371f090a0d0b0f0f090f0f090a0f0f090f0f090a1f17091717090a0d0b09,
    0x01271f091717090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5794 : Checked
    (route true [7, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27170a17090a2f1f170a080f1708090f1f080b171f0b170f09090f0f0a0f0f0a0b0f0f0a09080a0c,
    0x010f1f080f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5916 : Checked
    (route true [13, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01272708170a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5918 : Checked
    (route true [12, 0, 3, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f2f0e2f0b1f27082f0b0d080a09170b2f27270808270b2f0e0e2f2f272f08082f0b092f17080e0c,
    0x0137171f3f0e082f2f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6048 : Checked
    (route true [3, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6288 : Checked
    (route true [9, 13, 11, 12, 7, 3, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f0a0c1f0e0d272f2709270e0d0b091f370b271f1f0a09170e2727091f1f082f0c0d1f0e0b0908,
    0x011f270a2f27080b270e2f171f080a2717082f0b0c1f17080e2f271f0a09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6316 : Checked
    (route true [2, 11, 6, 12, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f270a092f270a2f1f082f0a1f1f0a0e09372f1f0a090d0b2f271f0a0b08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6850 : Checked
    (route true [10, 8, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0b092f0e170f1f090b170e0a0d17170f0a090f2f090a17171f090917081f0e1f0f082f0a0a0d0c,
    0x010f0f08170a0f0e0f2f090a1f17170f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6923 : Checked
    (route true [12, 1, 10, 0, 9, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1708090a1f0f080f0f080f0f08090a0e0f17090f0f080f1708090a0f17090f0f080f0f08090a0e0c,
    0x010f17090f0f080f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6924 : Checked
    (route true [8, 10, 0, 9, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x013f170f0f08090a1f0f37090a2717170f08090a0e0d371f171f08090a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
