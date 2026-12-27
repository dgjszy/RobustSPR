import SPR.N8.Atlas445.Pos078

/-!
# Kernel checks of 744 closed cells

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

/-- 9 leaves below the indicated path. -/
theorem tilePos0282 : Checked
    (route true [12, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f171708170f080a1709081709372f0908]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0500 : Checked
    (route true [10, 13, 9, 4, 5, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0b08272f081f370b080c0d2f2f1f0908371f270b080c0a1f170b1f1f0b1f270b0c0827270b0a09,
    0x0127170b27270b1f27080e0827270b272f0b2f0e080c2f1f0927]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0524 : Checked
    (route true [0, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0544 : Checked
    (route true [4, 2, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08170b0817090b1f1f1f0f0908172708090b0e0d372f1f0b0b172f0b37170b0f0f090e0f080b0d08,
    0x0127171708080f09171f170a080f090b17171f081f090b0e1f0f170b081f090f091f1717]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0563 : Checked
    (route true [4, 13, 5, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f08270b0e2f2709170f08270b0e0d1f170b1f0c0f27090e0f0f081f0b1f0c1f2f0a0e0d080a09,
    0x010f1f08371717080e0a2f1f1f090e2f1f17080f0e091f17081f0f080e270c0d08271f09]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0896 : Checked
    (route true [5, 8, 10, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x17091f0a2f0e0c0a1f1708270a171708170a09270e1f1f0a371f0a09170e0c1f1709170a1f0e0a08,
    0x080b170f080a170f08170a091f1f090e2f17083f1f0a0b2f2709170f080a092f17080e0c2f170a1f,
    0x01170f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1163 : Checked
    (route true [12, 0, 1, 2, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1173 : Checked
    (route true [8, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1560 : Checked
    (route true [9, 10, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f083727093f3709171f080e0c3f2f090d081f2f1f090809]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1771 : Checked
    (route true [5, 7, 11, 2, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f271f082f0a090b0e1f27081f0b270a2f2709270c1f270827091f2f080c0b372f17090b0a0e09,
    0x012717082f0b2f1f080a2f27]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1779 : Checked
    (route true [13, 12, 0, 10, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f082f2708081f1f080b09372f080c271f083f2f170a090e1f2f270b0e081f2f3f08090c0a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2434 : Checked
    (route true [0, 12, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0a3f093f1f090a2f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2622 : Checked
    (route true [0, 10, 1, 9, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e0f0f080f0e170e0c17081f1f0f090a0f0f080e27083f271f0917090a0f0827270f080a0e0c0d,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3014 : Checked
    (route true [11, 7, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f090f17082f1f0a0a080f0f2708080b0f3f0a09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3029 : Checked
    (route true [10, 1, 2, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f170808170a170f0e080f0f08170a1f0a2f27170a0b17091717080a0c1f0f090f09170a080d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3106 : Checked
    (route true [1, 4, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08371f090a271f081f17080a270c2f1f0a09171f091f1709092f08082f27081f091f0f09080a0d0b,
    0x012f271709170a0d1f2708370a171f08091f17090c1717092f092f0c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3164 : Checked
    (route true [1, 4, 0, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1708170a2f0d2708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3207 : Checked
    (route true [8, 6, 4, 10, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f092f08372f092f080a2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3387 : Checked
    (route true [12, 9, 1, 7, 11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3847 : Checked
    (route true [8, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709081f1f0a2f170809271f090c1f1f1708090e1f17092f1708090d2f1f0937091717090d080b0a,
    0x011737170f08090a370d17170a27091f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3961 : Checked
    (route true [8, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4090 : Checked
    (route true [12, 7, 3, 1, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f37093f082f0e3f27270837080d09371f270837090d0b0a3f3f2f17080a090c1f1f2f0a09270c0e,
    0x01271f081f270809]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4158 : Checked
    (route true [5, 7, 1, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f091f0f08093f0d2f3f090e17370a270817270f080a091f1f090d172f0f08090e0c0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4522 : Checked
    (route true [7, 12, 10, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170c0f2709171f093f0a0b1f1708270a1f1f081717080a0b090f37090c0e171f09270a371f0b090a,
    0x010f17091f1f08270a0b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4988 : Checked
    (route true [0, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f173f2f08091717080a092717091f2f17090a2f1f080b1f371f081717080b09271f080a090d0c]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5018 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a0937080f17370d2f08170a0937080b0c0d170a09371f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a0937080f17370d2f08170a0937080b0f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5322 : Checked
    (route true [8, 7, 3, 11, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5637 : Checked
    (route true [2, 4, 6, 5, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f0b2f0a090d0b0f0f0a0f0f081f0a0b270f082f0a0f0f080f0a170f17090e0f0f080a0c0b0d08,
    0x0f080a0f0f08270a090d0f0f0a0f0f08170a0e0f0f08170a090f0f080f0a270f0f080c0f0f080a0e,
    0x010f0f080f0a0f0f0a0917170e0f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5933 : Checked
    (route true [3, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f171f1f2708080a2f0e090e0c1f0b2f1f27080e170b272f1f2f080c08170b272f08270b0e0c0d08,
    0x01272f091f3708272f170b08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5976 : Checked
    (route true [0, 2, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080c0927170b0b2f1708270b0a2737270b0e271f27082f27080c370a0e092727080b371f0b0a0d0c,
    0x012f170b2708170a370b273f1f0b0e0f17081f0b1f170b2f270b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5993 : Checked
    (route true [8, 0, 10, 2, 4, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01371f1f0a091f0b2727082f08270e370b0e172f09270b0d1f2f080c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6072 : Checked
    (route true [6, 11, 5, 0, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f081f1708172708271f08080b09271f2f090b3f080a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6104 : Checked
    (route true [9, 0, 10, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0f080e080f1708170b170f0817170b0e080d0a09170f17080f0f080f0f080e0a090c0d0e1727080b,
    0x011727082f3f0f0f082f0b0a170f0f08080c09171708170f0f080e170f0b1f0f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6524 : Checked
    (route true [6, 1, 2, 5, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117170a17272f0a091f1f1f0a090a17170a0d17170a080b17170a0c1f0e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6539 : Checked
    (route true [10, 9, 0, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f271f0a1f1f0a0e09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6935 : Checked
    (route true [0, 11, 5, 2, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f081f0f08090e0c0d0b0917271f0a0b2f0f0f090f17090c0f1708170a27171708090c0d0b090a,
    0x090f0f080f0a271f090e1727091727090e0c1717090f0f090a171709170f080a0e172f08171f0909,
    0x012737271f0a090b1f27]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6945 : Checked
    (route true [8, 7, 2, 6, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0b1f0e27170a0a0d0c3f0f0b170e1f170f080a370b0f0f080f1f090a370b171f0f080a0e0d0c0b,
    0x01270f08170a1f170a170f080a1f1f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
