import SPR.N8.Atlas445.Pos137

/-!
# Kernel checks of 734 closed cells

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
theorem tilePos0051 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0066 : Checked
    (route true [7, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0159 : Checked
    (route true [2, 4, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0496 : Checked
    (route true [1, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09272f0a1f090b1f1f0827091727081f090b0d0e080c27170a1f0b171f0b1f1f081f2f080b0c080a,
    0x011f2708170b27170a1f09370b08272f0827091f0b171f082f0b1f09270f090b2727081f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0879 : Checked
    (route true [2, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f0827170827080b3f09170a271708271f09272708080b3f1f08091f17080a0c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1515 : Checked
    (route true [3, 13, 11, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137372f271f0a270b080c1f3f270b0c0a083f09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1575 : Checked
    (route true [11, 5, 0, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f272f0809370b2f27090a37373f0b1f0e092f2f092f080a0e]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1676 : Checked
    (route true [2, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c081f093f2f1f0f0b0f0f0817270c0b0f0f080a1f092f0f17080b0f17080a1f090d0c0e080f090b,
    0x01271f0b1f2f170f0b080e270a171f08170f0f080b2f091717080a1f270827090d0e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2265 : Checked
    (route true [12, 8, 10, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0a170f170817170b08090f0f080f1708171708080917171f270808090b1f27171f080b090e0a0c,
    0x01170f080f0f080f0f080b17171f0b09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2583 : Checked
    (route true [6, 2, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f1f082f080b09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2643 : Checked
    (route true [9, 13, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e37092f1f2f0908172f080e0c172f08270b1f2f080e2727270909270e0c0d081f1f0f091f0b0809,
    0x01271f090f170817]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos2674 : Checked
    (route true [13, 2, 11, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c0b0d270f0f0e0817092f170a1f0a1f0f0a171f1f0a080f17080a0c0b0d090f0f0e170a0f0808,
    0x08170e0a0c0b170f08170a3f1f08170f080a0c2f1708170f080a271f082708270f080e2727170a09,
    0x011f17081f0a0f0f08170a0f0f081f1f0e090f0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2820 : Checked
    (route true [13, 5, 10, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012737091f27090a1727091f1f0f08080b2f2f1708080d171f081f1f0f08080b0a092737270a090c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2903 : Checked
    (route true [2, 4, 0, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012737092717081f0a0b17270d091708]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3204 : Checked
    (route true [11, 6, 3, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f1f172f0d091f172f0d090c17270d0b092f172f0d1f17270d090c1f2f090b090a2f080d270809,
    0x012f27092f0b2f082708]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3213 : Checked
    (route true [7, 4, 5, 3, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f080b270c0a0d0d3f2f091737090c2f08271f091f080b372f09170c27081f1f091f080b0a09,
    0x01272f172f1f08093f081f0c1f2f092f080b2f270e17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3508 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3663 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a0937270a080b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3691 : Checked
    (route true [10, 4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f17370d2f08170a0937080b0c0d170a093f0f0a080d170a173f270d2708090d,
    0x01170f170f17370d170a2f080937080f17370d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4243 : Checked
    (route true [12, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b09272f0927270a0b1f17091f2f080b0908271f0a170f0a092f1f1f090b1f170f090b09080a0c,
    0x01170f0a270b2f1f0a3f0b080f0f09270b0f0f08171f080b0f0f0a09080a171709271f090b0f0f09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4311 : Checked
    (route true [12, 0, 3, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f171f0a080b17170a0927170a0f0f081f0a0b0f0f0a090a1f27080f0f08091717081f090a0e0c,
    0x010f0f081f0b170917170b0f090a171f0817090f0f0817090a0e0f1f080f0f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4435 : Checked
    (route true [5, 8, 10, 7, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b171f092f0b1f17091f0b09080a1f1f2f0909172709272f0a092f370b1717091f2f080b09080a0c,
    0x01172709170b27171f08092f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4445 : Checked
    (route true [10, 8, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f081f170a090f2f090c172f090a271f0a0d1f0f0a081f0e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4587 : Checked
    (route true [0, 5, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27092f2f0a0a2f2f093708270d372f092f08270d0a0c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4626 : Checked
    (route true [11, 7, 12, 1, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717090f1f0a17270a172f0a0b272f08090e0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4959 : Checked
    (route true [0, 9, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5211 : Checked
    (route true [0, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08092f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5235 : Checked
    (route true [8, 9, 1, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5278 : Checked
    (route true [10, 4, 9, 1, 7, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5900 : Checked
    (route true [11, 12, 0, 1, 9, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f082f0c170e08092f2708272f081f0b2f2f080d2f0e2f2f2f0b091f0e08091f273708090b0a2f0e,
    0x01271f2f0d270b270e27]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6044 : Checked
    (route true [8, 9, 4, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f270b270a2f082f1f08370b2f1f08270b270f08270b0c0d0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6066 : Checked
    (route true [12, 10, 8, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x080a0e0c0d2f0b271f0b0a0817170827270a09270a2f0b271f081f1f0a091f2f080b17270b0a080c,
    0x0117270a270b3f0a1f0b17270a0f0f083f0a0c0f0f081717080a0f1f0a0f0f081f0f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6257 : Checked
    (route true [8, 3, 9, 7, 4, 6, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0e171f0b0f17090a17370b082f170a0e1f3f0b17270b0f170b0a0927170f0a0b080f27090e0d0c,
    0x01172f0b1f0f081f17080b0d]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6639 : Checked
    (route true [9, 4, 1, 10, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0d0b27270a271f0a093f171708090d37370a1f170a27270a0c0e3f370a091f270a17170a090d0b08,
    0x010f1f091f170a091727082f0a2f1f0a091f1f0a1f270a09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6752 : Checked
    (route true [5, 9, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f0f0f0809171f17171f0a090b2f1f1f1f2f08090b0a080f17080d090c0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6775 : Checked
    (route true [2, 0, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012f27092f1f0b0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
