import SPR.N8.Atlas445.Pos001

/-!
# Kernel checks of 729 closed cells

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
theorem tilePos0177 : Checked
    (route true [7, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0431 : Checked
    (route true [6, 3, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0a270e1f170b2f27080c1f1f083f0c0d1f272f080b0a270e1f17092f0d2708170f090a170e0809,
    0x012f271727080b091f271708]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0624 : Checked
    (route true [2, 1, 3, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170917272f270b1f090c081f090b0d0f170b270f09170b0b17081f0f0e270f0e370b0f080b0d080c,
    0x010f0f081f0b0f170f090b081f1f0f0e080f091727171f080a0817090b270f0f080b1717080e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0813 : Checked
    (route true [8, 9, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171f09090a1f2f09270f082f1f2709090b091f171709090a0c2f1f2f09091f172709090c0d17080b,
    0x01271f1f09090f171f090b1f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1365 : Checked
    (route true [5, 8, 0, 3, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f09080b0a1f2f082f1f2709080b1f27082f1f1709080b0a0c1f1f091f0e170f081f090a3f0c0e,
    0x01272f082f27092709082f271f092709080b1f1f1f080827092f271f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1433 : Checked
    (route true [11, 12, 8, 0, 2, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x27170e2717090c271f09270e0d1f0f0909080b0a2f1f090f170827090b271f09371f1709080b0a0e,
    0x010f0f091f17092f0c0f27080908272f0e27090b170f092717092f0c0f1f0809080f0f09]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1698 : Checked
    (route true [0, 2, 11, 6, 12, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x011f1f092f0a27170e0d27170e1708271f0e0d0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1875 : Checked
    (route true [0, 9, 5, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f170809]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2066 : Checked
    (route true [4, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127270f08270a0d1f0f081f0b170e0b0f0f080f092f0a170e17081f0f081f090f080f0e0b09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2185 : Checked
    (route true [5, 8, 9, 10, 11, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b170f27080b1f090a0f2f081709170f17081f0e080f1708090b370f091f2f170e080b0a0c0e08,
    0x012f0f1f0817090e3f170b170f17080b0f0f0b0a0f1708090c170f0f080e0f09172f270f0a0c0f09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2535 : Checked
    (route true [10, 8, 0, 9, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0827091f2f080a2727080e1f27091f1f080a270e0c171f082f0a272f090c2f0e0d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2588 : Checked
    (route true [5, 3, 0, 13, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e1f17081f2f090b171f17080b082717080e0a27372f0a2f0e09270e1f1f1f1f080b09270e0a0c,
    0x012f1f082f27092f0e093f2f0a370e08271f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2596 : Checked
    (route true [5, 0, 9, 13, 11, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170f080a371708270f080a0e2f1f17080b271708082f170a1f080a271f082708172f090a0e0c0b,
    0x01170f081f0e170f080a1f171f08091f0f080a1f170a0e0c1f0f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2753 : Checked
    (route true [10, 0, 11, 9, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f371f0a092f0c172f090e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2858 : Checked
    (route true [4, 5, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3150 : Checked
    (route true [9, 4, 7, 12, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170927171f080a0827371f1709080a0d1f17092f171708370e0a080b270f0f2708080a09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3275 : Checked
    (route true [13, 4, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3355 : Checked
    (route true [11, 9, 1, 7, 3, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08172f0d0b0c0d170a093f080d170a3f2f0b2f080d170f173f0d2f08170a092f080d170a370d0b,
    0x01170f17172f0d2f082f08172f0d0b172f0d2f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3395 : Checked
    (route true [0, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3492 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3774 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4514 : Checked
    (route true [8, 3, 7, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08171f0909080a0c172f091f2f081f1f09091f2f091f1f0a09080a0f2f09171f081f1f0a090a0c0d,
    0x011f37091f2f08171709091f27092f2f0909080a1737091f17170909171f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4555 : Checked
    (route true [11, 0, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270937092f1f08082717080d2f2f0b2f082f0d271f08090a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4953 : Checked
    (route true [11, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a1f0f0a080e0c1717270a172708170f090a090c0e172f0f09270a27080c2f171708092f0a0e0a,
    0x010f0f0f0a2f1f0f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5029 : Checked
    (route true [12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a093f270a080d170a,
    0x01170f170f173f3f0c2f080d170a093f080f173f2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5212 : Checked
    (route true [2, 1, 7, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5310 : Checked
    (route true [0, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f3f2f0b0f0f1f0d090c082f37080b270a092f0a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5697 : Checked
    (route true [0, 1, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f091f170908171f08092717090e0f0f08370a0f1708091f17090e0a0f170817092717090a0c0d0b,
    0x011f17092f27080a1717081f091f17090a0d2717092f09170f090c1f2f0837090a17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5807 : Checked
    (route true [1, 6, 2, 4, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0d080f0f080f0f090a170f092f0f090a0d1f0f093f0f090a0f1f080f09171f080f090a0d080b,
    0x010f0f080f0f080a0f0f090f0f090a0d0f0f0a2709370f091f0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6222 : Checked
    (route true [4, 5, 9, 1, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b1f27090a091f2f09271f0a0b27270b171f0b0a090e2717082f0a2f08272f092f170808370e0b0e,
    0x011727091f27090b1f1f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6535 : Checked
    (route true [4, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117170a17271f0a0b271f0a0a3f170a1f170f0a092f270a0817170a0d2727170a090a0b0e09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6606 : Checked
    (route true [8, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f1f270a090a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6657 : Checked
    (route true [11, 7, 10, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f0f080b0f0f080a1717080f1708170a0b0f1f0b0a271708170a0e0d]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6794 : Checked
    (route true [11, 5, 2, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x270f170a0b080c0d0b091727090a272f2f27080b2f0a0b371f0f081f370b0c270a0b092f1f080a08,
    0x011f1f270a370a0b3f1f2f092f0a0f0f08370a0f0f09270a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6905 : Checked
    (route true [6, 9, 12, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a1f0f080e170f080f17090a0c0d090b1f0f081f1f0f080a0b082f0f082f1f2f0a0b09270f08080c,
    0x010f1f091727091f170a0a0917170a270f0f080a17170a0c0f0f081f0f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6909 : Checked
    (route true [8, 0, 2, 4, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a270b27170827170f08090a0e2f170b271f2709090a1f0f081f0b172f093f081f0f080c0a0e0d0b,
    0x01172709272f080a1717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
