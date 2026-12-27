import SPR.N8.Atlas445.Pos123

/-!
# Kernel checks of 824 closed cells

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
theorem tilePos0136 : Checked
    (route true [9, 5, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0691 : Checked
    (route true [6, 11, 5, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x271f08082f1f170808092f2f09171f083f0b172708370b270e0d081f1f092f1f09371f090a08090b,
    0x011f2708]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0825 : Checked
    (route true [1, 7, 6, 12, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171f080f0f09090f0f090f0f09091717090c0d2f080b2f2f1f092f1717090a270c0d0f0827090b0a,
    0x011f1709]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0844 : Checked
    (route true [2, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f271f080b27170827090c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0860 : Checked
    (route true [5, 1, 9, 3, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x37270b270f08091f0e2f080e1f17092f08270a1f170817080b1f270b170f08170b09170e2f080e0c,
    0x011f17081f0b27081f0f0b0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0951 : Checked
    (route true [13, 11, 5, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01270f0b]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1008 : Checked
    (route true [8, 11, 6, 5, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090e0f0f09170f080f1708090b270f082f090a1727090f0a081f170f08090e0c0d1f1717090c0a0b,
    0x270f08091f0e170a1717092f0a1f081f27092f1f09092f080c170f0f080b0f0f090a170f09081717,
    0x0127]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1076 : Checked
    (route true [0, 9, 3, 8, 6, 4, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f1f08090c0f170817171f08080b1f270b091f2f0b2f090a1717082f3f080b2f171f080b090c0d,
    0x013f0f0f080b0f1f0809171f081f090a1717081f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1193 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos1637 : Checked
    (route true [7, 10, 13, 2, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d0f1708170a0f1f08170b171f0b0a0c170f0a1f0b37170b0f1f081f0b0e171f0b27090a0c0d09,
    0x1f170e1f0b0f1f09270f080e0a0c0f0f080f0f080a370b171708270b1f3f0b0e2f1f0b2f17080e0a,
    0x011f1f08170b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1815 : Checked
    (route true [12, 7, 4, 2, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2708171f081727080b0827093f170b0a0e0d0c0827170b0a170f172f080f0a0c080f0a0b0f270809,
    0x01270f090f2708170b27170b0f17270b080f0f0b0a0f1f08090e0f1708170b17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1853 : Checked
    (route true [1, 7, 10, 2, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2708170b1f0a2f170a270f091f0b27170a1f09370b0d0e271f0b0a0c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2133 : Checked
    (route true [1, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f090f0f080f0e08170f0e0f0f081f0e0c1f090f0f080f0e0f0f0827080f0f080e0c0d0f0f0e080a,
    0x011f1717080f0e08]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2732 : Checked
    (route true [6, 2, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a2717091f0a0c270908171f08170a17091f3f0b27091717080a1f27081f0a0c2f09080d0b,
    0x01171f080f09171f08170a1709081f170917091f17091f0a2709080d2f17090f092f0f17080f0908]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2843 : Checked
    (route true [4, 2, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2709271709092708]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2953 : Checked
    (route true [12, 3, 0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f08370a173f0e0b2f170a0f0f080f0f080a0b081f17080f0f0817090b1f170f080b080a0c0e,
    0x010f0f080f0f080a0f0f080f0b170f08081f0f0a0f0f08080a0c0f0f080f0b0f0f0808170f0a1f08]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3373 : Checked
    (route true [0, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f372f082f0d270a092f0a]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos3854 : Checked
    (route true [3, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f37090f3f090c0f2f170a0f0a090f2f170a0f0a090c08370f2f092f0b080b1f0a09270a090c0d,
    0x0f27092f0b2f080f2f170a0f0a090f2f170a0f0a090c082f0f27092f0b080b270a092f0a090f1709,
    0x011f2717080f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3978 : Checked
    (route true [10, 8, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f090a270d1f0f090f090f0f0a1f092717090e1717090d0c0f0f0a1f092f0d080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4028 : Checked
    (route true [8, 7, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4052 : Checked
    (route true [8, 9, 0, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4251 : Checked
    (route true [13, 5, 1, 3, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b271f08090a2f2f09270b271727081f080d273f0a09372f090b2f2727080a270b1f2f0d09080a0c,
    0x013f3f2f082f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4560 : Checked
    (route true [1, 2, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f0827080e270a271f0837082f0a0c2f2727082f091f0a0e0b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4744 : Checked
    (route true [10, 8, 9, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27081717080a1f27090e2727081f17080a1727090e08172709271f080a2f1f080e372f0a270e080d,
    0x012f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4920 : Checked
    (route true [13, 4, 3, 5, 8, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270a373f0a0b092f1f0a372f0a0b0827170a271708270a0b1f27081f170a0b092f2f17080b080a,
    0x011f170a2f270a1f0e0c2f1f08271f08370e272f0a0d0c0b1f1f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4977 : Checked
    (route true [8, 7, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f082f1f080b0c27083f2f1f080b27080a2708]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5005 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f080b0f3f2f08170a0937080f172f0d092f080b0c0d170a093f080d170a173f2f08090d,
    0x01170f170f3f2f08170a0937080f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5207 : Checked
    (route true [2, 1, 7, 11, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5372 : Checked
    (route true [6, 5, 4, 0, 3, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1708372f0809171708271f090b0a2f0e]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5687 : Checked
    (route true [12, 3, 1, 11, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0f080a17170a17090f0f0a0f090a0c0f170b1f0f090a08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5768 : Checked
    (route true [10, 0, 11, 9, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a170f08170a0e171f08270a2727090e0c0d0a0f0f0a1f0f090a0f0f0f080a0f0f08270a0a0d09,
    0x011f1717090a0f0f08170a1f2f090c0f0f090f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5977 : Checked
    (route true [7, 2, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x08270a27371f0b2f0a090c0d2f1f0a370f1f081f091f0b0e272f27170b2f09080e0d0c370a092f0b,
    0x012f37170a09371f270a083727080a0c272f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6088 : Checked
    (route true [11, 5, 0, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f0a0c091727080b1f171708091f171f08090b0a170f0f08091f27080b1f0f08271f0827080b0a0e,
    0x01170f0a1717080f0f08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6191 : Checked
    (route true [13, 3, 9, 0, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f082717091f0b0c]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos6849 : Checked
    (route true [3, 8, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x270b0e271717081708170b0917170b1717081f170a0b0917270f080b080a272f1f0f080a090e0c0d,
    0x08170f080b090a0f0f0a270b0e0c1f170f081708170b0917170b170f0a0f17082f080b090a17170a,
    0x010f0f080f0b17173f0b090a1f170f080a0e1f0f08170b0f0f080f0f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6882 : Checked
    (route true [0, 2, 11, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a090c0f0f08170b0f0f0f0a090a0f0f080f0f080a0e17170f080f0e09270f0f0a170e090a0c0d0b,
    0x010f0f091f0a1f080f0f091f0a1f0f081f0a0c0d0f17090f0f080f0f080a09170f080f0f080f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
