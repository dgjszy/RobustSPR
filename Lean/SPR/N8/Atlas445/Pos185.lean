import SPR.N8.Atlas445.Pos179

/-!
# Kernel checks of 787 closed cells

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
theorem tilePos0065 : Checked
    (route true [8, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0203 : Checked
    (route true [7, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0536 : Checked
    (route true [1, 7, 6, 12, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f08170f080b0f092f0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0674 : Checked
    (route true [12, 0, 10, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013737082f1f270b081f090b372727080b2f1f1f0827091f0a0b082f171f080b090c]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos0762 : Checked
    (route true [12, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0c170a1f170f080f0a270b0c0b0e1f2f0b0f0a370f08170a0b090d0c370a2f0f080b0f0f08091f08,
    0x170b1f0f080f0f080b0f0f08090f1f0b0a0c0e370817171709170a0c0f0a1f0b271f1f0f080b0f08,
    0x011f170b171f0b170b2f0a17]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0767 : Checked
    (route true [12, 0, 4, 9, 8, 5, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x3f0e0d0c081717081f27081f270b080c0a2f1727170b080a0b1f171f0808170f080a0f17080b090e,
    0x011f1f2f170a080c370b0f17080a1f091f0b2f170b17170b2f17092f17090b2f170a3f0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1040 : Checked
    (route true [10, 1, 2, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1263 : Checked
    (route true [5, 7, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0827092f1f082709271f0817090a1f17090e0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1290 : Checked
    (route true [11, 12, 7, 2, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f093f0c2f0d0e08171f0809272f2f0b080a2f2f3f1f0c2f0b2f091f27080d08173f080a0e27090b,
    0x01172f17090e371f2708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1390 : Checked
    (route true [1, 12, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08270e1f09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1590 : Checked
    (route true [5, 0, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0827083f1f1f082f27080b090a2f27080e2f2727082f272f080b0a091f0e0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1725 : Checked
    (route true [11, 5, 6, 3, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080e1f0b1f1708170f08170c2f0b0e0d270f0f08081727083f27080d0f1f0d0f08080e170f080b09,
    0x0117170f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1792 : Checked
    (route true [13, 12, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0b1f082f1f3f0b090c2f3f080b1f0f08170b0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1798 : Checked
    (route true [5, 0, 3, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x092f0b172f080f0b271f081f1f082f0c0e0d080a092f171f082f0e2f2709271f081f0e080a090c0e,
    0x01272f2f2f172f080a0c090e37370e1f27093f2727080e082f1f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1987 : Checked
    (route true [1, 9, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f091f09272f171f2f08080e0d0f0b27093727092f090f27080b0c0d08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2293 : Checked
    (route true [7, 8, 2, 10, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127170917270837090f1f081f091f17090e0d0c1f0b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2560 : Checked
    (route true [10, 8, 0, 9, 13, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f1708170a0e0c1f0f17080b17092f170a0a171f081f0a0e171f0837091f17090a2727080e0c0d,
    0x01170f0f080b0f0f080a0f1708170a0e0f270817090f2708]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2565 : Checked
    (route true [11, 10, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08170a172f080f1708170a0b08170f0a09270f1f080b17090a1717081f091f0a0e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2696 : Checked
    (route true [8, 13, 11, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f17080a0d1f0e1f1708170e0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3016 : Checked
    (route true [3, 8, 2, 4, 0, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080927171f08090a0c2f1f082f082f170827080a1f2f370a091f2f270a090a0c0e2f1f17080a0d,
    0x012717082717080a2f1f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3060 : Checked
    (route true [13, 0, 5, 10, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08271f0a2f080a2f1f2708270b0937270a373f0a0b3f370a080a0c]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos3143 : Checked
    (route true [2, 4, 7, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717091717090a0c272f081f27080a0e081f370a1f370a080d0b0f1708270a1f170927170a080b09,
    0x27081717080a171f082f0a27170a0e083f1f1f080a0d171f081717080a37270a0e171f08171f080a,
    0x0117]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3343 : Checked
    (route true [0, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3824 : Checked
    (route true [12, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4345 : Checked
    (route true [8, 9, 13, 4, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27092f0b170e0c1f1708370a1f17080c170e080d2f1727081f0e08172f0a2f1f091f0b270e080d0b,
    0x012f2709270b1f1708370a0c271f081717080a270e082f27091f0b2717080e17]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4526 : Checked
    (route true [1, 11, 9, 0, 12, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f1f0a2f0b37370a0e2737092727080a1f2f090e08271f08270a1f1f08270a08271f0827080e0d0b,
    0x011727092717080a271f0a0d270c271f0a082f270a0e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4740 : Checked
    (route true [12, 3, 1, 9, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17081f0a171f082f0a0e0f1f08270a271709170f090a0c170f090f17080a171708270a0c0e08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4805 : Checked
    (route true [0, 2, 11, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0c0e0d2f1f27080a1f370a370f0f080a1f1f08171708270b0a0d0c0e0b271f0a1f270a0b09,
    0x01170f0a1717080f0f080a0e371f1f080a27270a2f1f0817]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos4893 : Checked
    (route true [0, 9, 4, 5, 3, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0808170a090d0d0f0f0f0f0f090f0f09081717080f0f09080b170a0d0d090c0b2f0a270a090809,
    0x0a0d090f0f0f0f0f090f0f09080f0f090f0f09080f0f090f0f09080c0b170a0d0d090c0f0f0f1f1f,
    0x01272f0a272709270a0f0f0f0f1f17080f0f091f0f08080c0f0f090b0d17]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4969 : Checked
    (route true [13, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a2f0b2f1708170b0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5202 : Checked
    (route true [11, 3, 9, 1, 7, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b0d0f08170a090d2f08170a0f3f092f082f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5508 : Checked
    (route true [12, 3, 7, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090908171f083f090e1f27080f0f08090c1f2f0817092f1f081709082717080e170f081f090c0a,
    0x0127170917090f17081f17092717090f1f080a0d0b17]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos6481 : Checked
    (route true [11, 1, 12, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f081f0a0e0f1f081f0a090b0d080f0f091f17090b1727080f0f09090f1708170a170f0a090b080a,
    0x0f170809171709170f09090b0f1709170f09090f0f091f0a170f0a090b1f170a3f170a091f0f0a17,
    0x011f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6700 : Checked
    (route true [9, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f17082f27171f37090a0e1f27171737090b0c27080a1f0e0e1f0d090c0a]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6789 : Checked
    (route true [7, 11, 13, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0c0f0f08170a17170a0f0f090f1f080a080c090d0b1f1708272708090f2f09170a170f0a090b0a,
    0x090f0f090c090f0f0a0f17090f0f0a0c090d0f0f0f0a090f0f0a0f0f090f0f080a0c090f0f0a0f17,
    0x010f0f080f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6877 : Checked
    (route true [5, 10, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170b09172708171709090f0f0a0f0f080f0f080a092f0f17090b17170a372717080b0e090d080a0c,
    0x0f17091717090917170a0f0f0a0917170a0f0f080f0f080b0e1f0f09270f090b090d080a3f0f2708,
    0x011f0f1f08092f0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
