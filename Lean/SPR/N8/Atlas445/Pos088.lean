import SPR.N8.Atlas445.Pos082

/-!
# Kernel checks of 779 closed cells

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

/-- 14 leaves below the indicated path. -/
theorem tilePos0297 : Checked
    (route true [2, 4, 12, 7, 11, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f2f0e17092f1f1f0f0808092f1f1708080d171f270b081709090b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0317 : Checked
    (route true [0, 4, 2, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f091f17090f090b1717090e2f08170f091f170917090b1717090e27080d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0365 : Checked
    (route true [4, 9, 13, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f2f1f27092f0a17170908170c1f0e090b]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0565 : Checked
    (route true [8, 11, 13, 5, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f1f271717080c0e0a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0588 : Checked
    (route true [11, 13, 10, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f17081f17090917270f080b171f17080b090d0a17170f080f0e0b0f270f080b1f0e0d171f090a08,
    0x173f090b171708172f082f0e0b091f170827171708170e090b272f080f17081f09170f080e0b090d,
    0x011f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1038 : Checked
    (route true [5, 11, 7, 3, 1, 2, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f080b0a090c172f0a1f0b0d0f080b0917271f270c0c0f1f0f080b1f370b0c2f170b0d0f08090b0a,
    0x01170f170a2f1f0f080b0c171f091f0b0d0f080b370f170a270f270b0a1f170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1189 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1386 : Checked
    (route true [1, 5, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0b172f080c2709]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1610 : Checked
    (route true [9, 4, 5, 0, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2717081f0a0c0d0837172f0837371f0f080c0e08090b2f2f1708170e093f372f0f08082f0e090b0e,
    0x011f3f091f1f081f0a2f1709270a090d171f081f170e0c272709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1644 : Checked
    (route true [4, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b172f0917080e27271f08090d0b2f1f171f090e0b0a270c170f0f08270d0b27091f0f090a170c09,
    0x011f27092f0f081f]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos1745 : Checked
    (route true [4, 13, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0d3727172f082f0c090e0b0f1708170a17090f170e081f1717080f0c0817090f0f0e0f09080b090a,
    0x170c0f0f0e170c0d0f0808271709170f080f0c0f08080b091f0f08170f08170c0e27170a271f0a0e,
    0x011f172f091f0c0937170c2f09170f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1752 : Checked
    (route true [3, 2, 11, 6, 0, 5, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x01170f091f0f1f080c270b083f091f1709170927170a270b370f27080a1727080c0e27170909080d]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos2071 : Checked
    (route true [5, 8, 10, 13, 11, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0e0f0f080f0e090d0f0f09080b0f0f0917090f080e170f090f0f09170e0b0f080f0f090e0c0a,
    0x17090f081f0f080f080b0917170b0e0c0f0f090f0e170f09270e0d0f080f0f080f0e1f0f0e09170f,
    0x01170f0b170e170f08170e0f0f0e080f0f080f0e170f08080b0917170f0b090f080e270f081f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2320 : Checked
    (route true [12, 4, 8, 10, 6, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f27270808170b09271f1f08170b0c170f08170a081727080b172f0a1f0f080f0f080b1f0e090e0a,
    0x0127]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2329 : Checked
    (route true [2, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0b1f1708081f0f17081f081f08171f0817080a1727080f0b2f081f08090f0b0d3f1f0a1f09080c,
    0x01170f17081f081708271727080f0b0f17080a092f081708090d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2656 : Checked
    (route true [0, 2, 13, 4, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27090a2f270a0c272f0a2f0c0d0b2727080e171f081f0a2f270a3f2f0a2f0e0c0b2f2f082f090d09,
    0x0137270a1f27091f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2667 : Checked
    (route true [6, 9, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f27081f081f1f090f0f08080b270e09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3037 : Checked
    (route true [3, 8, 9, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08171f2708080b090c0e27371727082f0b0c091f1f2f082f0b0927271f2f080a1f3f080b090c0e0d,
    0x011f170f0f08170b0c09170f0f08170b091f1f080f17080f0f08270e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3316 : Checked
    (route true [8, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3412 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3472 : Checked
    (route true [2, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d1717092f0d27080b17370d1717092f0d27080b0c27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3860 : Checked
    (route true [8, 1, 9, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4057 : Checked
    (route true [10, 11, 9, 1, 7, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17172f0d0d170a092f08170a270d0f170f2f0908170d0f0a09170a08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4254 : Checked
    (route true [12, 8, 3, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f09271f0f082f090d0e1f0b272f091f1f092f1f2727090a090d082f0b1f2f0937082f0b2f0e0e0c,
    0x0117172f080d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5241 : Checked
    (route true [11, 9, 10, 1, 9, 0, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0d0f0a090f0f1f0f0a0d0f0a090c0f0f1f0f0a0d09170a0f0f1f0f0a0d0f0a090c0b081f0a09,
    0x010f0f0f270d0f0a090f0f270d0f0a090c0f0f1f0d090f0f270d090c0b0f0f1f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5281 : Checked
    (route true [10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x092f082f080f173f3f0c0d170a2f08092f080b0c0d170a370d17370d0a090f1f2f081f0a09270a08,
    0x0117170f173f0d170a092f0827080f17172f0d0d170a2f08092f080b0f173f0d170a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5733 : Checked
    (route true [1, 0, 2, 4, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f091717090a1f17091717090a0e0f0f0927090f1f081f090a170f082709170f081f090a0e0d0b,
    0x01170f090f0f090a0f170817091f17090a0d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5897 : Checked
    (route true [8, 2, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01172717081f0a092f0b2717081f080c171708170c0d270b1f0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6024 : Checked
    (route true [8, 9, 5, 4, 3, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6127 : Checked
    (route true [1, 0, 2, 4, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0f080a2f0b2f2709270b0c0e1f1f0a2f0b2f27090c270b1f1f081f17080a2f0b2f270a270b0c0e0d,
    0x010f27083f0a1f1f090c270b170f0817]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6200 : Checked
    (route true [2, 10, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f27270909270d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6408 : Checked
    (route true [10, 1, 7, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172708171f082f0a092f0c3f1f270909270c0a1737090f27090a1f0c0d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6423 : Checked
    (route true [0, 2, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0e1f2709170a172f092f0a0e0d371f0b1f1f0b172f09270a0c271708170a1727091f0a0c0d0e0b,
    0x01170f08170a0f270927]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6642 : Checked
    (route true [0, 1, 9, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c2f08270f081f0b1f1f1f090a272f172f0a0c090e2f082f0d272f2f0809270d2f080b0c0e0a2f0d,
    0x012727273f092f0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6731 : Checked
    (route true [11, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2708090d090b0c2727081727081f0a2727270d170e0d0b2f1f082f0a172f2f27080a0d0b090c080a,
    0x01270f272708091f37092f0b080c0f17170809172f081f2f08270a091f0f270f1f08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6847 : Checked
    (route true [5, 10, 1, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a171f17080b092f1f081f170f08090b081717091717090927170f0809080a171f091f17080a0e0c,
    0x170f0f080b090f0f09370f0f08090b08171709271708091f0f0f090b080a1f1f09170f080a0e371f,
    0x01171f17080b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
