import SPR.N8.Atlas445.Pos074

/-!
# Kernel checks of 769 closed cells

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
theorem tilePos0264 : Checked
    (route true [12, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0600 : Checked
    (route true [12, 9, 8, 6, 10, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090c171708170a170b2f1709270b170a092f1708270b1f271f0b2f2f17080908271f080a0e090c0b,
    0x011f170f080b3f0a1717081727080b2f0a091f2709371717080b270a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0805 : Checked
    (route true [0, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1110 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1282 : Checked
    (route true [6, 2, 11, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f3f2f080b09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1411 : Checked
    (route true [4, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a1f0e1f2f091f081f27090a1f0c0f0f08170b0f0e171f09170e0d0f0f09081f0c0b091717090e,
    0x011f171f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1701 : Checked
    (route true [4, 13, 12, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f2f081f1f09082f2f0f08080b090e2f1f0837270a0b1f1f082f0a2f0c37170a2f2709080b090a,
    0x0127]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1740 : Checked
    (route true [0, 2, 11, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f0f080f0e0f0f0e0f0f080e0d170f080f0f080e0f0f0e0f0f090e0d0b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1741 : Checked
    (route true [3, 7, 2, 11, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0e09171708172f170a090c170f081708270f0e0c0e1f170f0e0c2f0b1f1f0e0f0f080f0a0c0e090d,
    0x011f1f170f080c091f0f080f0f0e0c0e270f17081f0a0c0f0f08170c2709]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1967 : Checked
    (route true [5, 8, 2, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3709170b270c271f08272708093727090a3f2f090b2f370b0c08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2168 : Checked
    (route true [2, 8, 11, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f0e0f080f170e270a0f080d0e0f170f270e170a0c0f080e0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2574 : Checked
    (route true [0, 2, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a270e1f0f081f0a2f1708270a270f080e0c2f17082f0a0d0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2685 : Checked
    (route true [1, 11, 13, 5, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a270e272f1f081f080a1f0e0c2f2f27080c0d083f172708270e0c272f080d2f271708370e0a080b,
    0x0127171f081f0e0a2f3737090a270e0c171f17080a2f0e0d1737]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2691 : Checked
    (route true [7, 10, 1, 13, 4, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a172f080e0f17081717090a1717080e0c172709370f1f08090a171f080e271f27080a1f0e0c0d,
    0x011f2717]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2701 : Checked
    (route true [9, 13, 11, 12, 10, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f272f091f370a081f2f0837170e080b09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2702 : Checked
    (route true [2, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a2717091f2f09270c2f0a0e2f1f2f090e0d0b27171f080b0f0937082727081f080d09371f090c,
    0x011f2f09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2769 : Checked
    (route true [1, 5, 3, 7, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080b0f2f08090a273f091f27090a0c272f093f171f08090b1727083727090b0a171f082f0a0c0e,
    0x01271f1f090837172f082f2709080d0b270f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2911 : Checked
    (route true [0, 12, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17082f0a1f1f092f082f0f080a0c0e0d0b270f08171708170a1f080b0927270f08170a0b17090a0c,
    0x0f0f08170a0b0f0f080917170b0a1708272709370a170f080f0a172709270a0e2717081f0a2f0827,
    0x01270f08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3146 : Checked
    (route true [2, 4, 0, 12, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f2f0a1f17080a0e0d0b27270827080f1708170a270f09080f1f08270a2f0a2f17091f0a080d0b09,
    0x01171f09270a170f08170a1f17081f0a0e270f081f0a172709170f080a0c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3341 : Checked
    (route true [11, 9, 1, 7, 3, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f083f27080b0c0d170a093f080d170a3f270d2f080d170f173f0d2f08170a092f080d170a370d0b,
    0x01170f17172f0d2f082f083f27080b0f3f09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3756 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a0937270a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos3859 : Checked
    (route true [7, 10, 9, 1, 1, 9, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0a090f0f0f0f091f0d090f2f090c0f0f09270d080f0f0f09090f2f090c0f0f0908270d0b0f0a090c,
    0x0f0f0f091f0d090f0f0f091f0d090c0f0f091f0d080f0f0f09090f0f0f09090c0f0f0908270d0b0f,
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3862 : Checked
    (route true [2, 1, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3910 : Checked
    (route true [10, 4, 9, 7, 1, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f3f092f080b2f080f370927080f3f092f080b2f080c0d170a093f080d170a0f2f09270d2f080d,
    0x01170f170f370927]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4049 : Checked
    (route true [2, 1, 9, 0, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4293 : Checked
    (route true [2, 13, 12, 0, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2708272f0809271f0937270a081f1f0837082f0e0d1f1f0937270908090b2737090c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4359 : Checked
    (route true [6, 11, 5, 7, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f1f09091f27090a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos4423 : Checked
    (route true [12, 10, 7, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f08091717090f0f0909080a0c2f170b170f090a0f0f090f091f0f091f09080f0f091f090a0c09,
    0x1f0f0909170f17080b0f0f0a09080f0f0a0f2708090a2727091f17090927170a170f0a0908171f08,
    0x01170f0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4643 : Checked
    (route true [7, 10, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0927090a170f09171f080a1f1709170f090a0f0f081f0a090e1727090c172f081f0a1f0f09090a0d,
    0x010f17081f0a171708091f17]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5570 : Checked
    (route true [12, 0, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f08170f080b0f0f08170917080a171709370f1708090b1f08171f091717080917080a0c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5782 : Checked
    (route true [7, 10, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170827091717090a271f091717090f0f0909080f0f090c0f0f090f2708090a0d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5806 : Checked
    (route true [13, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f090a0e0f0f0817091f0b0f1f08170f0a0f0f080f0f080a081f170a090e0a0c0d1717090b,
    0x010f0f0a0f0f080f17080f090a0c0f0f080f0f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5875 : Checked
    (route true [2, 11, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01272f0b271f082f271708080b09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6067 : Checked
    (route true [13, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x17082f0b1f170b0b093f270b170a1717080b1f170b271f0908170a1f271708080b090d0c1f0a170b,
    0x011f0f0b1709170b1f0f081f0b270b17]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6130 : Checked
    (route true [9, 4, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0137372f2f090908]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6701 : Checked
    (route true [1, 6, 4, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0e0d0c2f17082f0a170e080b2f0f081f0f0a0f0f080f0a171f09170f080a0d270f08080c2f0e0b0a,
    0x0f080a1f0e1717090f0f090a0f1709270a08171f090e1f170a171f09270a090f1f093f0a080f1f09,
    0x012f1f0a1f081f1f090f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6721 : Checked
    (route true [13, 4, 12, 10, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a0c0b091f1f0a1727092f2f08271f0a0c0b090d0837172f090b171f2f080b2727170a0b09080a,
    0x01172709271f170a0b091f1f1f0a0b1f2709272f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
