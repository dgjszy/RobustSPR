import SPR.N8.Atlas445.Pos147

/-!
# Kernel checks of 782 closed cells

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
theorem tilePos0379 : Checked
    (route true [0, 10, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f0f090b2f0c3f0e170f080f0e0a171f0f080b170a1f0c270e0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0660 : Checked
    (route true [4, 7, 10, 7, 2, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f080f0f080a0f0b170f080f0b090f1f081f0d1f080f0b170f080f0b09270f0b2f0c170f08090a0d,
    0x010f1f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0744 : Checked
    (route true [12, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1035 : Checked
    (route true [9, 5, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b271f090a0d0c17080b1f17091f172f0a0a2f270f0b0b0f0827270f080b092717090d0c0f080b09,
    0x01272f0c270f0f0f0f09090b0a0f0f09171f1f090b0a0d1f0f0f0909273f170b17080b0a2f0f2f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1051 : Checked
    (route true [1, 3, 9, 5, 11, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x091f171f09090a272f17090b080c1f0f080f2f0a0a1f27091f2f2f0a0b0a270f0f0a0b080c0d1708,
    0x010f1727090a0f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1097 : Checked
    (route true [12, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1639 : Checked
    (route true [1, 13, 9, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x171f081f0b090e2717081f0b271708082f27171f080b270e090e0a0c080d171f371f3f080e0c080b,
    0x1f080f0f08171708270f0f081f0b0a0e0c08272f3f1f090e0c270b17170827270a27080a27270817,
    0x010f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1972 : Checked
    (route true [1, 9, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f3f082f1f2708080d373f0a091f0b1f1f081f2708091727080b0c2f2737081f37090c0e270b0d08,
    0x011f2f0d3709170b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2120 : Checked
    (route true [10, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f080e0c0f0f0e0f080f0f080e0f1f0b270e0f170b0a0f080f0f090e0c0d0f0f080f0e091708,
    0x010f0f080f09170e2f0f0e270a0f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2277 : Checked
    (route true [1, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17090f0f0827171708080a170b270f08092f1f090f1708270f090a08270b17170a090d0a080c270b,
    0x012f1727092f1f1f080a170b080a271f2f2f271708090a0e170b0a0f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2393 : Checked
    (route true [4, 10, 0, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f0827091f2709170a2f0f0f08090f0f090e170f090a0f080b0d170f08090f0f0808]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2537 : Checked
    (route true [8, 7, 9, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f09372f090e3f1f092717090a1f2f080e0c171f082f0a1f1f090e1f1f091f27080a270e0c0d0b,
    0x01171f08270a171f080e1f27082f0a1f0e0c1f1f08370a270e0d271f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2642 : Checked
    (route true [7, 2, 13, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a17091f170a17090f1f081f09270e0c0d0f27082f0e27090b170f0909]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2736 : Checked
    (route true [13, 0, 3, 5, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a1f170a3f270a0b08271f0a09371f2f0b0817090a271f1709082f0c171f08092f271f090e0a0c,
    0x011f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3258 : Checked
    (route true [0, 12, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08170a17090b2f2f0f080f090b0a270f080917170a170937170908271f0f0817090b0a37090c,
    0x01170f082f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3369 : Checked
    (route true [13, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3397 : Checked
    (route true [4, 5, 9, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c0d170a093f0f0a080f173727083727080b2f083727083727080b2f080c0d170a093f2f0a080b,
    0x010f173f3f0b2f083f3f0b2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3544 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3646 : Checked
    (route true [0, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f2f08090f2f2f08090c2f0a2f2f082f2f082f0a0c0b091f27090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3703 : Checked
    (route true [8, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4351 : Checked
    (route true [9, 13, 4, 12, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0f0f08270a08272709270b3f1f0a3f0e080d27271f09080b1f0f0f08081717080a171f080b09,
    0x0127]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4495 : Checked
    (route true [0, 1, 3, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a1717081f17080a170f0a090a1f2f1f090a1f17083f0a2f270a090a0c271f08171f090a0e0d,
    0x011727081f091f1f0a1f090a2f2708171f08093f0e37270a171f08091f1f080e0a0c0f1f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4544 : Checked
    (route true [5, 3, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f17080d1f1f08270a0b3f170a1f0b090e0c2f1f080a2f17091f0a2f1f081f0837091f1f080a0c08,
    0x012f1f080f17080b17092f170a27370a171f0a08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4714 : Checked
    (route true [0, 5, 10, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a270e2f2f0a092f1f1f080b272f08090a1f1f1708091f3f090a0c173709172f090a2f27080c0e,
    0x0127]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4765 : Checked
    (route true [13, 9, 4, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f082f091f27080a3f170a0b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4835 : Checked
    (route true [5, 3, 9, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f090a171f270a090c2f0d2f170808]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5272 : Checked
    (route true [8, 7, 10, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos5796 : Checked
    (route true [0, 5, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0b090f0f08270a170f090f0f0a08170f0a0f0f08170a080d0b0f0f0a0f0f08170a08090a0c,
    0x0d170f0a0f1f080f0f080a081727080f0f080a0f0f08170a1f0f0a0e080d0b0f0f08170a0f0f080f,
    0x0f0f08170a0b0f0f0a090f0f080f0f080a0f0f08090a0f0f090f0f0a080f0f080f0a0f0f08170a08,
    0x01170f0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5868 : Checked
    (route true [11, 5, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080b1f2708272f080c2f0a2f1f27080c0b1f2f09270e271f082f2708270a0c0b08092f1f270b090a,
    0x012f1f08170e2727]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5967 : Checked
    (route true [4, 5, 0, 6, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f271f17080b0a]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos6118 : Checked
    (route true [1, 7, 2, 10, 11, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0f17080b0e0f0f080f0f08091f0b0f0f082709270f0b0b0a0f17081f0b0f0f08171f080b0a0e0c0d,
    0x09170b1f0f090f17080b0a0f0f08170b1f0f0f080b0a0e0c0f0f080f090f0f080a270b0f0f08170a,
    0x010f0f081f0a1f0b1f1709270b0e1717]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6144 : Checked
    (route true [3, 2, 7, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6177 : Checked
    (route true [5, 10, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x091f1f270909081f0e0c1f1f09170a1f0e172f09270a170e0c0a2f271f0a270c092f270c0a2f0e08,
    0x013f1f0a2f170f0a0b09171f091f17081f0a0b08270f080e1f170a37270a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6267 : Checked
    (route true [2, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f091f17081717170a0b1717170a0b09171f09273f271708090c0b08271727090b0d2f0a0c0b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6607 : Checked
    (route true [5, 0, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f0a1f2f271f0a0a090c170e]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6676 : Checked
    (route true [1, 10, 5, 7, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a2737091717090a0c37170a090b08170f092f170a0b0f1f08170a0f1708170a0f1f08090b080a0c,
    0x010f1f08270f0a0b0f170b0a171f09171f0809172708270a0f0f0a090b172708270a170f0a091f17]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6737 : Checked
    (route true [5, 7, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a091f0b0c0b0f170b170a1f0f0f090b0f0f091717090b081f0f27080b0a0c272f2f170b0a0c0b09,
    0x010f1f09270a17171f08090f1f090a0c37271717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
