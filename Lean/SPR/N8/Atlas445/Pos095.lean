import SPR.N8.Atlas445.Pos089

/-!
# Kernel checks of 739 closed cells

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0015 : Checked
    (route true [9, 5, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0036 : Checked
    (route true [12, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0369 : Checked
    (route true [10, 11, 9, 13, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f082f0a1f0e1f370b2f0c2f0e371f0e0a09270f082f0d1f0c2f0a270e08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0723 : Checked
    (route true [9, 4, 0, 8, 10, 11, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0b08171f0b0a0f0f081f0a091f2708171f08090e27370a1f091f0b172727090837170b090e0b0d,
    0x010f0f0b0f0f080a170f0a0917170837090e1f2f0f0b2709081727080f2708090e0b1f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0728 : Checked
    (route true [2, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f1f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1300 : Checked
    (route true [3, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1336 : Checked
    (route true [7, 8, 10, 2, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371f09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1376 : Checked
    (route true [5, 8, 7, 3, 9, 13, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270e0f0f0e090f0f09080b0a2f271708091f080e1f1f170809270e37081f1f17080917080a270e0c,
    0x08170e090f0f0e08171f0e2f0e1f0f0e27170e0d170f0e08090b1717091f0c170f08090f08171709,
    0x010f0f09170c170e1f0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1413 : Checked
    (route true [0, 1, 3, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f270d170b170e1708]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1791 : Checked
    (route true [10, 9, 6, 12, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f17080b270f27080b09170f08170f0e0b17270b0f17090e0d08272f271f0f08080b090c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1896 : Checked
    (route true [0, 1, 2, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f090b0a272f09271f090a270c0c2f3f09270c0e1f2f082f09171f081f090a2727080c1f1f080e0d,
    0x012f37082f0e1f1f08091f2f0827090b1f1f081f093f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1910 : Checked
    (route true [10, 9, 13, 4, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27270827170808170e0d1f2f08270e1f27081f0b272f090c3f0e081f2708270e3f2f0b1f0e080d09,
    0x012727091f0e2f270b270c170e08]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos2122 : Checked
    (route true [12, 0, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f080e0c0d170f0e090b1f082f0f0e17170b2f170b270e0c0f090b0f080a170f090f0a1f090e0c,
    0x081f0e0c0f0f08090d170f080f080f0f08170b0f08170f090e0c170f0e17081f0f081f0b0f081717,
    0x010f0f080f0a1f0f080b17090f081f0f090e1f0f080f0e17080f0f0809170f080f0e270f0e0f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2206 : Checked
    (route true [4, 5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a1f0f1708090f2f080f1f08090a0d0e08172717091f17270817270809080e080b371709270b09,
    0x01170f090f27081f0937271f092709080d0f17090f170817]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2222 : Checked
    (route true [12, 7, 11, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f082f0b0a0b0e1f0f090f0a170b170f090f1f080c27170f090c0b1f0f091f1f2f0b080b0a0e09,
    0x010f0f082f0a170b0f0f081f0c1f0f080a0f0f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2629 : Checked
    (route true [9, 13, 11, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082f2f1717080e370b090c2f2f0f17080e17090c1f0f0e0f08080f1f082f0f08080b09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2650 : Checked
    (route true [9, 13, 4, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2727080a1f0e2f0c2f0d37171f082709370e272f0908270d0a2f2f2f1709081f1f09080a270d0b09,
    0x011f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2692 : Checked
    (route true [8, 13, 4, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f270b2f0c0a370e]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2771 : Checked
    (route true [12, 3, 7, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f2f0817090a1f27091717090a0c0f0f092f2f09080f1f080f0f08090a1f2f081727080a0c0e09,
    0x011f0f0f080f17080a09171f0a0c1f2f3f0a091f17080c0e170f091f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3254 : Checked
    (route true [10, 9, 8, 5, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f09171f0927080a0f1f09272709091f1f0917170909080c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3447 : Checked
    (route true [2, 12, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3520 : Checked
    (route true [2, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01171f1f1f17370d092708091f2709080e27272717370d092f08091f2709080e0b0d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3696 : Checked
    (route true [0, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0a270a09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3705 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3734 : Checked
    (route true [0, 3, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3928 : Checked
    (route true [0, 1, 10, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273708270d1f0a1f0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4025 : Checked
    (route true [10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a093f080d170a3f1f0d27080d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4693 : Checked
    (route true [5, 3, 13, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717080f170817090a08271717090a2f371f090a080d092f2f0b1f37270908090b171f270b090c0e,
    0x011f2f082f0b27172f090a37]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4995 : Checked
    (route true [10, 11, 2, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b172f0d172f0d1f080b0c092f082717270d172f0d0b172f0d172f0d0b0c092f080a0d09272f0908,
    0x012f2708171f172f0d172f0d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5006 : Checked
    (route true [10, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a0937080b0c0d170a0937270a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a0937080b0f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5147 : Checked
    (route true [8, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5466 : Checked
    (route true [7, 12, 4, 10, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b271f0a0917170a1f1f0a0b27270a09081f2708272f080b170f0a092f270a3f0a1f170a09080a,
    0x0117170a1f1f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5505 : Checked
    (route true [2, 11, 5, 3, 7, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f17090b3f091717081f1708170a2f0e0b17170809081f0f0817090e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6373 : Checked
    (route true [2, 13, 11, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f080a3f170b0b092f270a271f08270b2f0e0b1f1708270a1f0e272f08270b2f1f0a2f0b0d0b0908,
    0x012717082f0a270e272f08270b0b2f270927]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6412 : Checked
    (route true [13, 1, 9, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117171f0827370a0a0f1f0a0d091f0c17272727270b0e0a37370b0d091f0c0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6715 : Checked
    (route true [4, 5, 3, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x272f0b092727081727082f0a0c172f0d0b09080a172f1708270b09170817371f0b091f080a170e0e,
    0x011717171f080d2f0b093f2f0b1f2f081717080d2727080b090827271f0a270b0927]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6720 : Checked
    (route true [6, 4, 12, 10, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0137172f17080b0927170808270e27171f090b1f080a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
