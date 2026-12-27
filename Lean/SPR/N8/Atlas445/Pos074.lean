import SPR.N8.Atlas445.Pos068

/-!
# Kernel checks of 808 closed cells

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

/-- 26 leaves below the indicated path. -/
theorem tilePos0327 : Checked
    (route true [6, 12, 7, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0c2f270d0a170e081727080937171708270c271f090d170e2f09080b2f17081f2f090b270e270c0c,
    0x012f17091f0e1f17082f0927]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0344 : Checked
    (route true [8, 11, 13, 5, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f082f270c2f0b2f170c0d0e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0528 : Checked
    (route true [12, 9, 1, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127270827171f080f0e17170a170e0a0827090b172f17270a082f090b0c0f1f17170b0b0f080b08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0725 : Checked
    (route true [7, 8, 10, 11, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0a0f0f0817091717090e270f09270b0f0f082f090e0d0c2f0b171f081717082f0b0c2f1f0a0b0a,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0970 : Checked
    (route true [2, 5, 7, 4, 3, 7, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01270f1f0f0f0f0f0f27270d0f080d0f0f0f3f0d0f0a0f0b0c0b0a090f080d090c0d0b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1179 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1261 : Checked
    (route true [4, 12, 0, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f17081f09272f17090b1f08270d171708090b0a2f082717081f171708091f1f090a0b1f0e27080e,
    0x012f17083709270d2f1708271f091717090e0c2f0d27081f2f08092f17080d0b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1264 : Checked
    (route true [6, 4, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f09271709372f09080b271f08271709271f09080b0a2f0e]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos1670 : Checked
    (route true [6, 12, 10, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e17090b0a2f0f08170e0f08170f09370e370f0e170f0e090d0f0f09080b1f0f091f0e17080a0c,
    0x0f0e090d0f0f0908170f090f0f090e0f0f0e091f170b0f0f090e0f1f0e090d0f0f0e080b171f0e0f,
    0x010f0f080f0e17270809270f080f0e0f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1774 : Checked
    (route true [4, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f081f1f081f1f08081f1f080e0a1f0c09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2005 : Checked
    (route true [12, 2, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170b1f1727081f170a0c08270b27170b271f091727080f1f080a0c2f0b080d270f0b2f0a090e2f0b,
    0x012f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2305 : Checked
    (route true [7, 8, 2, 6, 10, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f083f09170b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2688 : Checked
    (route true [0, 3, 1, 13, 4, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e173f2f271f08080a091717080e0c271f2708270e1f27080b093f0e2f271f0827080a1f0e0c0d,
    0x0127172708081f1f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2936 : Checked
    (route true [0, 9, 11, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a2f1f0a0e0d3f2f0a170f082f0a27171f0809272f090a0e1f170a1f0f081f0f080a0e0d0c0b,
    0x01271708270a2f1f0a2f37092717080a0c0e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3180 : Checked
    (route true [12, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3372 : Checked
    (route true [2, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x09091f1f0908271f172f0d090937080c272717370d09091f270908272717370d09093f080c0b0e0d,
    0x011727271f17370d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3908 : Checked
    (route true [2, 7, 1, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4235 : Checked
    (route true [12, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727170b0a37170b2f091f170a3709270b0a0c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4283 : Checked
    (route true [5, 8, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1708091717270827370a0b09271f1f0a2f1f091f2727080a0d0b09080a270f171f0a090a0c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4461 : Checked
    (route true [8, 7, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f090a081f1f170a090c171f170a09170c0d0b2f0f1709370a171f081f0a0c27170a170c0d0b0a,
    0x01172f093717170a09172f09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4685 : Checked
    (route true [2, 5, 0, 1, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f1f081f1f080a2f270a0e371f1f080a1727090e080d0b2f2f081f27080a092717081f1708090c,
    0x0137270a2f270a08170f082f0a0e171f081717080a171f080f17080a1f27090e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4766 : Checked
    (route true [11, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01370f0a1f1f0a1f2708171f080a0837170a0b1727080f0a090e1f0f0a0a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4919 : Checked
    (route true [6, 4, 3, 5, 8, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a2708171f1708090a1f0e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4964 : Checked
    (route true [3, 2, 8, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0b2f0827081f08371f0b27083f1f08092f082f1f0b27083f1f080927080a2f1709080c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5062 : Checked
    (route true [8, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5071 : Checked
    (route true [9, 1, 7, 11, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080d170a0937080d170a3727080d0c170f172f0d092f080f172f0d092f080c2f080d170a2f0d0b,
    0x01170f173f3f0c370b0d2708170a0937080d170a3727080d170f173f370b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5231 : Checked
    (route true [2, 1, 9, 1, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5544 : Checked
    (route true [11, 5, 3, 7, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08270a0b080f0f08090f17080f2f081f0a081f090a0f17080f0f08170a080f0f08091f17080a0e,
    0x01170f09170f0a0f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5654 : Checked
    (route true [7, 5, 10, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080e0b080f170a091f0f09270f0a170a08270f091f2f170a0e0f0f17080e0a080b17170a090a0c,
    0x010f0f080f0b0f09170f0f0a080f090a0f2f0a0f0f081f170a0a0f0f]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos5731 : Checked
    (route true [7, 8, 2, 11, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c0f0f080f0917270817090a0f0f080f091f0b2727080e2f170a0f0f0809170f090e0a0c0d0b,
    0x0f090a0f0f080f0f0809170f080e0f0f081f090a0c0d0f0f0817170a0a0f0f0817091f17080f0f08,
    0x01170f090f0f080a0f0f0817090f0f090a0c0f0f080f091f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos5751 : Checked
    (route true [7, 11, 2, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f0a092f0f080e0c0d270f082f09270f0a1f0f081f0a0c0d2f0e0a0f0f0a17091f170a0a090b,
    0x080a271f08170a09170f082f0a170f080f0f08090f0f080e0c0f0f080f09170f080a0f0f090e2717,
    0x013f37091f17]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6253 : Checked
    (route true [11, 13, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012717172f0b17170b090e0c1f0a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6415 : Checked
    (route true [3, 7, 2, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f081717080a0c0e09271f0b370a2f17080e1f1f08270b370a1f2f09171f080a1f2f090c0e090d,
    0x011f0f081f0a271f0a0c372f0a0e172708170a271709270a0c2727091717080a]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6706 : Checked
    (route true [9, 7, 13, 4, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f080a09271f0a1f17170909170f1708090a0f170927171708090b1f2f08271709090a08090c0d0b,
    0x270a0c09170f0a0f0f0a09271f0a170f090f0f080a170f27080b1f0f090a08090c1f170a2f1f0a0f,
    0x011f171709172f08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6802 : Checked
    (route true [7, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x171f09171f08270a08171f090c0d0b272f090f1708171f080a17170a1f370a0817270a0c0d0b0a09,
    0x08171f0809171f092f370b080d0b171f092f370a171f08171f080a0d0b0a272709171f08171f0809,
    0x01171f090f17]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos6964 : Checked
    (route true [12, 1, 3, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0a0f1708170a0c1f0f0f0f090a0c0b0f0f0a0f0f090f0f080a0c1727170f090a0c0b09080a0c,
    0x080a090f0f2f080c0f170f0f090a0c09080f17080b0f0f080f0a0f27080b0f0f080f0a1727090b09,
    0x010f0f170a0f090a0f0f080f0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
