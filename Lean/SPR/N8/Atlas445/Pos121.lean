import SPR.N8.Atlas445.Pos115

/-!
# Kernel checks of 793 closed cells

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
theorem tilePos0087 : Checked
    (route true [9, 4, 5, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos0582 : Checked
    (route true [0, 11, 13, 3, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e0f080f17092f0a0c0e0b0d270f0e2717092f0f0e0c0b170f080f0e17170e0f0f080f0e0c0b0d0a,
    0x0f080c1f170b0f080f0f090c0e0b1f1709270a0f17090c170f08170c0e2f0f081f1f0e27080c270f,
    0x01170f09270c17080f0f090e2f0f081f170e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0636 : Checked
    (route true [0, 13, 3, 9, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e170f080b2f17090f0f080e170f08170f0f08090e0b0c0d0f170b1f1f0f080b37270f080b0d0c0a,
    0x012f1709170f080b170f091f0e170f08170f0f08090e0b0c1717]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0643 : Checked
    (route true [0, 13, 3, 9, 12, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e370f0f0e090b0c170f09170f080b270f080f0e170f08270f080e0b0c0d2f0f081f170f080b0c0a,
    0x0117170b1f08170f080f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0904 : Checked
    (route true [8, 3, 9, 11, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f0a1f27082727080a091f270f080b1f1f090a080c171f092f0a2f272f09090c0d2f2f0b1f0a08,
    0x010f0f091f2f090a0f0f092f0a08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0912 : Checked
    (route true [9, 1, 7, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1709090d1f1709171709171f0809081f17090c1f27081f2708091f1f091717090908171f090c0d0b,
    0x011717080f1708091f1f091f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0963 : Checked
    (route true [13, 11, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f2f0f0b0c0f0a0f0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0965 : Checked
    (route true [11, 5, 10, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a0c273f0b1f0a1f1f091f0a0c081727092f08270c27080d0b2f17092f0f0927080b09372f0b0a0e,
    0x011f0f092f0f090b1f0d0f0a1f2f081f0a2f0d272709270a171f092f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1254 : Checked
    (route true [5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f1f081f1708090a1727090c2f0e]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1468 : Checked
    (route true [6, 5, 0, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727091f092f0b170e17081f1f09170e17082f09170e1f2f0d170e0b17080a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1516 : Checked
    (route true [10, 13, 11, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270a1f092f1f1708082f090e171708270a2f27080e0d080c0f1f08092f271f2708270a0c0817090a,
    0x01272f272f0808083f2f0a0f1f08]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos2059 : Checked
    (route true [8, 0, 10, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f08080b0a1f1f082709170f080a0e171f08170f0f08083f090b170f081f090a2717081f0a0e0c0d,
    0x170f081f090e0f1f082f091f17080a1f0f080e0c0f2f0817090f2f0f0e080f1708090b1717082f1f,
    0x010f1f1f0e0b37090f27081f090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2489 : Checked
    (route true [6, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117171708092f08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2497 : Checked
    (route true [4, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f092f171f0817080b1f1f0917080a2f0c270e09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2651 : Checked
    (route true [6, 11, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011727370a2f0d09171f1f08091f080a170e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2750 : Checked
    (route true [11, 2, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0a0e09371f0a3f2f0e2f0a090d0b172709270e1f27091f0a271708270a0e1f2f09270a0d0b08,
    0x012f17081f27092f0a092717081f0a2717080e2f1f091f0a2f2f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3153 : Checked
    (route true [12, 2, 10, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f1f08082f0a3f37083f0a1f1f08090c371f09270a08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3342 : Checked
    (route true [8, 7, 3, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3502 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3612 : Checked
    (route true [12, 1, 7, 6, 11, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3775 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4138 : Checked
    (route true [12, 9, 13, 11, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b2f1f082f1f080a0c2717080e081f2f270e080b27171f080a1f1f0a1f2708271f080a0c082f0b09,
    0x01271f27080a2f1f091f0b2717080e0c1f1f0a27]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4305 : Checked
    (route true [0, 1, 10, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a271f09092727090c2f2f080e0a3727271f080a0927270a1f1708370a091717090c0a1f270a0e0d,
    0x011f1f08271f09091717080e1717083f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4431 : Checked
    (route true [4, 12, 8, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f270a091717091f2f090b1717092f17090b09080a3f37170b091f270a170827270a1f08090a0e,
    0x0127171f09090f17090b273f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4722 : Checked
    (route true [5, 10, 8, 9, 11, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f2f0a2727082f091f270827090a0c2f2f081f27080a271f081f2708091f1f08171f08090a0c0e08,
    0x0117170a2f2f0a1f2f080a0c1f0f0a270b1f2f08270b1f1f081f090a0c0e]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4758 : Checked
    (route true [11, 0, 12, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0e080d0b0f0f080f0a0f0f081f0a0b090f0f08170a170f0f08080f0f080a0b0f0f08370a090a,
    0x0f08170a17270e0f0f080a080f0f0a0f0f08170a081f0f090f0f080a0f1708170a170f0f080b0f0f,
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4832 : Checked
    (route true [0, 12, 3, 2, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f270a0b2f0d1f1f0f080b0a27170f080b2717080a091f1708270a272f092717080a1727090e090c,
    0x0137]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4936 : Checked
    (route true [10, 8, 9, 13, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f08170b1f170917170a0f0f0a091f27090d0c271708171f0a1f2708090c0b1f270a080a0e0d0c,
    0x0f0f080f17090a3f17082f0b0f0f080f0f0a170f080b0c170f0a091f170a080a0e371f270a1f080a,
    0x011f1f1f090a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5476 : Checked
    (route true [3, 6, 9, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f2f0827091f0b0c081f09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5517 : Checked
    (route true [4, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1717170f08090d0b1f17091717090f0f0817091f0f080a0d0b2f0f080809]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5804 : Checked
    (route true [7, 5, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f09170f0f080a0f090a0f170817091f0b1717093f091717091f17090b1f0f0909080a0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6173 : Checked
    (route true [9, 0, 12, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a081f1f170a090e3f2f1f0a0b1f2727090b171f1f080b0a091727092f17082f0a0b0837270a0e0c,
    0x0117270927170a0b171717080b0f170b0a09171f0f080b172f09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6182 : Checked
    (route true [10, 8, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f17081f0a2f08270f082f0a0c1f2f270a0927080d270e2f271f0a091f0e0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6328 : Checked
    (route true [3, 0, 2, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f170b2f2f09270b0e2f270927270b370a0e0d2f3f270b2f0a0e09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6732 : Checked
    (route true [3, 1, 0, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b1f17081f0f080a270b0e2f1f09270927170a0f1f08090a2f0b2f3f08170f0827090a370b0e0d0c,
    0x01271f170b0a172708170f090a1f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6958 : Checked
    (route true [11, 9, 5, 10, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f1717090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
