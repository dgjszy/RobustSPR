import SPR.N8.Atlas445.Pos024

/-!
# Kernel checks of 840 closed cells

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
theorem tilePos0049 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0156 : Checked
    (route true [12, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0641 : Checked
    (route true [2, 12, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127170f080927170f080b170a2f082f1f090f080e0b]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0649 : Checked
    (route true [8, 3, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f170f08091f171708080b0e271f081f1708170a09270b2727092f0a1708271f2708080b0e0d0c0a,
    0x0f08080c1f171708080e1f17170f08080c271f1717080c080e0d090c371708270b271f0817081f0b,
    0x01171f082f171717]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0740 : Checked
    (route true [12, 11, 0, 1, 2, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0923 : Checked
    (route true [2, 8, 7, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1717091f1f090a080c371727080a0f0f09170f090a080f17091717090a1f1f091f27090a080c0d0b,
    0x010f0f0a0f27083f0a0c27170a1f170a0f1709270a080c0d0f1f080f2f080a0f0f090f0f090a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1063 : Checked
    (route true [10, 8, 0, 11, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170f0a2717090e0c0f17080f0f080a0f0f090f2f080a170f082f0a0e0c0d0f0f0a171f08270a0c0a,
    0x01170f0a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1799 : Checked
    (route true [12, 0, 3, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727083727171f2f0c080e172f08172708272f170b3f0c090a080c090e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2525 : Checked
    (route true [1, 7, 9, 13, 4, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f082f0e0d1f1f082f0a27091717081f0a2709171708170a0e0c1f1f081f1708170e0c27090d0b,
    0x011f27082f0a1f1f08270a3f0e0c]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2598 : Checked
    (route true [1, 7, 9, 13, 11, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a0f0f080f0f080a0e0c172f0b17170b0a2717170a0b1f1f0b0a1f1f091717090a0e0c0d0b,
    0x011f0f0f080f0e0c0f17080a0f0f081f0e0f0f080a1f0f17080b0f17080a2f170a0e0c0d17170a1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2686 : Checked
    (route true [8, 11, 13, 5, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f271f080b0a1f0e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2892 : Checked
    (route true [13, 5, 3, 8, 9, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f08170a2f272f092f092f0f08080e3f0f090a0c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3065 : Checked
    (route true [13, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090d0e1717080b0f17080f0f081f17170a080c0a1f17081f1f0a1f080a080f1708271f08080b090c,
    0x01170f0f0827080f0f080b0e371f2f1f0f17080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3346 : Checked
    (route true [5, 10, 4, 9, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3632 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173727082f0b0d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3931 : Checked
    (route true [11, 9, 7, 1, 10, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0937080d170a370d170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c0d2f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3956 : Checked
    (route true [2, 1, 7, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01170f2f0917080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4033 : Checked
    (route true [8, 7, 10, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4054 : Checked
    (route true [3, 4, 9, 1, 7, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f172f0d092f0827080f173f0d170a2f08092f080b0c0d170a170a2f0d1f3f081f0d170a170a0809,
    0x0117170f172f0d092f080f173f0d170a2f08090b2f08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4338 : Checked
    (route true [2, 13, 11, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c082f0f093f0a270f09270a170f091f0a1f27080e0c080d0b0f0f081f0a370f0f080f0a080b09,
    0x012717090f0f08170a0837170a1f2708270a080d0f0f08170a170f0a170f092f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4617 : Checked
    (route true [5, 1, 3, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f2f080a171708371708270b2f0d1f1f08090a0c0e2f270908]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4629 : Checked
    (route true [11, 0, 12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f082f2f17080a1f1f17090a17270a080b271f080d1f0f0f080a17270a271f08080b2717080d090a,
    0x0127]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4652 : Checked
    (route true [2, 7, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f1f090b1717091f2f080b092f270a1f1f09370a0b2f170a37170a0b09081737090c]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4903 : Checked
    (route true [11, 0, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090f0f0908170a0d090c0f1f0f08090f0f0f0f09170a0d090c0b1f0a09081727080a09172f090a,
    0x17090f0f0a170a27170a0b0c0f0f0f0f09092f0b0f0f0f270909170a0d0c0d0f0f0f1f09090f0f0f,
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5223 : Checked
    (route true [8, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5305 : Checked
    (route true [2, 0, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171708]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5408 : Checked
    (route true [9, 5, 4, 3, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f080a172709270a0c0d1f2708170b0b090d172f2f1f08272f0a090d0d0f2f1f0827370a090d0b08,
    0x011717170a270b0f172f091f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5482 : Checked
    (route true [2, 8, 6, 5, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708081f0f080d271709171f080a2f17091f1f080a08170f08270a17170a09082f2f0a17080d0c0b,
    0x010f0f080f0f081f0a0f0f080f0a080c1f1f090d170f0a27]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5566 : Checked
    (route true [12, 7, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f17080f0f080f0f080a170f0f080f0f080e0c0b083f090a3717090f171f08080f0f08090a0e0c,
    0x01170f0f080f0b081f090f0f0f08080f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos5684 : Checked
    (route true [1, 4, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c172f080f0f080a171f0809170f0817090c0a1f27091f1709091f08171709270f08090a080d0b,
    0x1f0f08081f17090a1f2f0a0f17080917170817090a1f270908171708172f080a1f370a093f0f0f08,
    0x012717082f09]) (n := 100)
  decide +kernel

/-- 78 leaves below the indicated path. -/
theorem tilePos5860 : Checked
    (route true [3, 13, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0f0f0f080a080f1f0a0f0f0f080a170f0a0a080d0c0b0f0f0a170f0a0f0f0a0b0c090e0a0d0c,
    0x0b0a0c0f0f0a0f0f0a0f0f080f0a080c170f0a0f0f08170a0f0f080f0a0f0f080a080c0d0f170a0f,
    0x090e0a0f0f080f0b0f0f080f0f0a0f0f08170f0a0a080c0f0f0a090f27080b0e0f0f0a170f0b0f0f,
    0x010f0f0f0a0a0f0f081709170b0f0f0a0f0f080f0f080a0f0f080f0f080a0b0f0f0f080a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5870 : Checked
    (route true [0, 3, 1, 9, 4, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x171f080b2f0a2f0e090e372f37081f0a092717080e0c2f2f370b093f0a2f17080e271708170e0c0d,
    0x01272708270b37271f080b082f1f080a2f1f0827]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5955 : Checked
    (route true [6, 4, 12, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f1f1708171f080b0a2f0e09]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6210 : Checked
    (route true [8, 3, 0, 11, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f271f0a1f0e270c09172709270c0a371f0a0d]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6216 : Checked
    (route true [2, 1, 3, 0, 4, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090a1f27091f1f090a081727090c2f2f09272f090a1727090c0e271f2f090927271708090e1f0c0d,
    0x010f17090f17]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6343 : Checked
    (route true [6, 12, 3, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f08270e082f270b0d2727083f080b092727173709270d0a2f082f0e372f0837081f17080e0b090c,
    0x01372f0b2f1f1f08271f080e0a1f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
