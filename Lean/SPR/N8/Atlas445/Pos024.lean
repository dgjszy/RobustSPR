import SPR.N8.Atlas445.Pos018

/-!
# Kernel checks of 842 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0002 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0077 : Checked
    (route true [8, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0107 : Checked
    (route true [12, 1, 0, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0306 : Checked
    (route true [6, 12, 7, 9, 1, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127172709082f0c17171708080927172709170c082f1f09090b17172709090c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1291 : Checked
    (route true [0, 9, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082f2f270809270d2f3708090a2f1f2f2f09090e0c2f08270d]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1395 : Checked
    (route true [12, 0, 10, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e2f1f080a0e271709170f092f1709080b170f08170f0817090b0a1717080e0c171f08270a1f0e09,
    0x1f2f08080f0f08092f0f090f0f08170c270e0f0f0809080b2737081f1f0f080837090b0a372f0827,
    0x0117]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1903 : Checked
    (route true [3, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f083727091f27090e3f2f090d0c08172f0809]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1962 : Checked
    (route true [2, 11, 5, 10, 7, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f272f2f2708080d0d2f27092f3f2f0e080d0c270b2f272f171f081f082727080c0e0d0d1f0b0908,
    0x01272f0f27080f0b090d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2035 : Checked
    (route true [9, 13, 11, 12, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f27081f0e08082f091709]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2291 : Checked
    (route true [11, 5, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17091f0f0f08170b080f0f08090a1f0b171f081727082709081727080b0e]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2371 : Checked
    (route true [3, 9, 1, 0, 1, 0, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09090c0f0f090f170f08090c080f17090f1f09080f17090f1f0f0809080c0b0d1f0a0d092f0a0d0c,
    0x010f0f0f0f17090f0f09080f17090f0f09080b1f0a0d0d092f0a0f0f090f0f0f0f0f090f0f0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2544 : Checked
    (route true [4, 7, 10, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a09272708171f093f0a0b270e271f0a2f0909082727093f09273709271f0809080a1f1f081f0a0e,
    0x013f3f270a0b270e2f1f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2695 : Checked
    (route true [10, 1, 13, 11, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08370e270f0f080f080a2727080e0c1f17081f0f08270e0a271f082727270a090a2f1f080e0c0d08,
    0x01270f17080f0f080e0a370f17081f0e0a0f17080f1f082f090a172f090e0c0d0f0f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2808 : Checked
    (route true [0, 12, 10, 9, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f092f27090d0f080f0f0809170f090f0e1f0f0b0f0e0b17080f090a270f091f0e0f0f08090c0f08,
    0x011f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2842 : Checked
    (route true [9, 7, 5, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f27080a1717080e370c1f27081f2709081f1f080d0b1f1f17090a271f2708080b091727090c]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos2964 : Checked
    (route true [7, 9, 11, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f0f0f080f0f080a0c1f270a1f17081f0b170f08170b0a0c0e0f0f0a17270b0f170b0a0c090d0b,
    0x170a170f0827170a091727090a0c0e1f17270b0e0f2f080a090d0f0f081f0f0f080f0f080f090a0c,
    0x011f0f0f080b0f0f080a0f0f080f0a091727090f0f080a170f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3168 : Checked
    (route true [3, 8, 11, 0, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08371f0b37270a371f0a0e0d0c2f093f1f0a2f0d17090827170a1f0827090a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3375 : Checked
    (route true [5, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0d09173f170a2f0d27082f0d090c173f2f0d2f0827082f0d09173f170a2f0d27082f0d090c0b,
    0x01173f2f0d2f0827]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3507 : Checked
    (route true [8, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3896 : Checked
    (route true [8, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3960 : Checked
    (route true [8, 7, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3975 : Checked
    (route true [8, 7, 10, 5, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4050 : Checked
    (route true [4, 9, 1, 9, 0, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d0b0c080f0a090f370f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b2f0d08170a090b,
    0x010f0f27090f0f0f09270d090f0f0f09092f0d0b0f0f0f09270d090f0f0f0909]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4154 : Checked
    (route true [4, 12, 7, 8, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f370d1f0c2708272f082f3709081f2727090a2f1f08080d092f1f082f27270808090b2717080e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4342 : Checked
    (route true [1, 2, 13, 4, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a1f170a081f0f09170f080a1f17081f0a080d170f0a0f0f080f0a08371f0a1f170b370a080d0b,
    0x011f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4561 : Checked
    (route true [3, 8, 2, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a2f27091f1f080c370a0e2f1f0b170a272709270c370a0e08272727080e270a2f3f0e270a080d,
    0x011f2708]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4895 : Checked
    (route true [11, 5, 3, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d0c0f0f0f0f08090d0f0f1f1f0f0808090d0c0b1f0a0d08270a09090e081f1708270d1f1f08080a,
    0x0117270a2f0927170f1f0f0f0f0f0f08090d0f0f1f1708170a09]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos4923 : Checked
    (route true [4, 12, 8, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b08170f0a170f091f0a0b17170f080b080a371717082f270a0b170e092f1f17080917080a0e0b,
    0x170f08170a270e0a0f0f08170b170f08170a0f0f080f0f080a0b0c170f0a0f0f0a0b091f0f0a271f,
    0x01170f091f0f08170a0b0f0f080f0a08172f090e]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5427 : Checked
    (route true [11, 5, 2, 11, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f092f27080b2f082f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5486 : Checked
    (route true [2, 8, 6, 12, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117270f17081f0a0d0c0f0f0a170f09170a170f0a1f0f17080b0f17080a0d080c0b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5734 : Checked
    (route true [8, 0, 2, 4, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17091f0b1f17091717090f0f0909080f0f090c0a271f092f0b2f0f08170f08091717090c0a0e0d0b,
    0x011f1f091727080917170837090a0f170837090f27082f090a0f0f091f0b170f083f090a0e1f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5812 : Checked
    (route true [1, 6, 2, 11, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0f170a080f170a0f0f080f0f080a080d0f0f0a0f0f0f080a080f1f0a0f0f080f0f090a080d0b,
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6727 : Checked
    (route true [5, 10, 1, 0, 9, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f2709270817372708270e090c0a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos6771 : Checked
    (route true [9, 3, 8, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09170f08170a08170f081f0a0e1f0f08270a0f170b1f170a0a09270f0f0a0b08271f170a0b0e0c0d,
    0x0f0f08170a09170f0a0e0f0f0a1f0f08170f080a090f0f081f0a0e0c170f08170a1f2f091717080a,
    0x010f0f0a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6839 : Checked
    (route true [9, 4, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x082f1f08090a0d172f090e2f2f2f0a0a082717170809370b1f17080e17372f0b092f0c370e080b09,
    0x012f270b2717081f0f0f08090a3f2f0b1f0f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6939 : Checked
    (route true [0, 11, 5, 9, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x090a0e0c0f1f092f171709090a3f27170f08090a0e1727081f171f08090a371f37090a0e0c0d090b,
    0x1f1f081f2708171f080a090a27172f090a0f0f090f1f090a371717090a0e171f080f17090a371717,
    0x0117172f0909]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
