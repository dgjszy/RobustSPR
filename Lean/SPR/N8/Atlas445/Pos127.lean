import SPR.N8.Atlas445.Pos121

/-!
# Kernel checks of 762 closed cells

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
theorem tilePos0111 : Checked
    (route true [9, 4, 5, 1, 0, 9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0345 : Checked
    (route true [6, 12, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f1f2f08270c0827271f09080d2f0e1717170b0b170c1f0f08170c0d170e080a0917173f0b090c,
    0x012737270c091f0e1f2f270c081f0e170f081f0d170e270c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0471 : Checked
    (route true [1, 2, 3, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f372f0c2709170b08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0487 : Checked
    (route true [4, 9, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2708272708091f2f082f2f092f2f090a1f0c083f1727082f0b1f0c08090b37271f170808270e0b0e,
    0x0127]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0653 : Checked
    (route true [12, 9, 4, 8, 10, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08091f081f17081f0b0f1f0b172f08090a170f08170f0f080b0c270f080a08271717081708090e0b,
    0x012f1f1f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0808 : Checked
    (route true [0, 1, 9, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0884 : Checked
    (route true [7, 12, 8, 3, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x271708271708090c371f1708090e1f170827091f17080a1f1708270a1f0e0e1f17082709270e0c0a,
    0x01271717080b1f370b0a17270b1f17080a09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1044 : Checked
    (route true [6, 5, 4, 9, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f27090c0d0b0a3f2f2f090b1f2f1727091f090b0f08370c0b0a0937170f090b1f09172f0b0a08,
    0x01170f09271f090b271f091727080f0f090a37170a081727090c171709171709092f170f090b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1156 : Checked
    (route true [8, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1754 : Checked
    (route true [9, 11, 6, 0, 5, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x01371f17093f270e0d0817172f0808090f17082f093f090b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1757 : Checked
    (route true [4, 6, 0, 12, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08170f0927270917170909080d172f081f1f091f1f090e1f0f09092f1f09370c1f1709090d080b0a,
    0x012f1f27091717090908170f090f2708270e170f0909]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1841 : Checked
    (route true [12, 8, 7, 10, 2, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f37170a09171f080b0e3f270b0a1f27091f0b1f2f092f081f273f08090b0e272f2f2f08090e0a0c,
    0x011f1708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1847 : Checked
    (route true [11, 12, 0, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f170a091f1f1f1f0808093f2f0a370b372f0a080a0e]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2547 : Checked
    (route true [6, 9, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f092f0c1f091f0e0f08]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2613 : Checked
    (route true [3, 1, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f0f0f08080f090e272727082709082f09270f0f0e0827090a170f080f0f080a2f0e2f090e0c0d,
    0x01270f0f080f0e082f0917170f0e081f09173f080f090a270f0f08080f090e0c272f170a0827]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2889 : Checked
    (route true [2, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f0f0b1f27090f0a0f09171f1f0917090c0f0a0f090b0e1708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3360 : Checked
    (route true [5, 10, 4, 9, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3694 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f17370d2f08170a0937080b0c0d170a093f0f0a080d170a0f3f092f082f0d0d,
    0x01170f170f17370d170a2f080937080f17370d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3955 : Checked
    (route true [8, 9, 0, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3997 : Checked
    (route true [10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d27080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a093f080d170a3f270d2f080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4000 : Checked
    (route true [8, 7, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4232 : Checked
    (route true [8, 5, 7, 5, 9, 11, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117272f08092f2f08081f1f2708090a172f091f0a0c2f1f170808170b0b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4454 : Checked
    (route true [2, 3, 8, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270a092f27170a090c172709270f080a2f0f08270a0c0e2f171f08270a1727090e091727080c0d,
    0x012f170a171f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4761 : Checked
    (route true [1, 6, 9, 4, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a1f0f092f0a08171f08170a2f2f0a171f080a080d1f170b170a0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4815 : Checked
    (route true [5, 3, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0b2f3f27090a1f1f2f080a2f0b1f3737090a0d082f1f0927371f090a080927372709080b0e0c,
    0x011f1f3f08171f08090e270b272f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4850 : Checked
    (route true [5, 3, 2, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270e0b1f1717080b0a270f17080b0f1f080a09271f0827082717080a2f2727080b2f27080a090c08,
    0x0f090f0f090a1f170917090f17080f090a08171f0927270909371f0a1f2f081f0a09080c3f171708,
    0x011f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4981 : Checked
    (route true [0, 6, 7, 5, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a0f09170f090a272f17090b2f092f1f0a1f090a0d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5192 : Checked
    (route true [2, 1, 7, 11, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5382 : Checked
    (route true [11, 0, 8, 10, 9, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27270827090a173f0a0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5527 : Checked
    (route true [1, 0, 2, 13, 11, 5, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717091709]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5724 : Checked
    (route true [7, 8, 10, 9, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0e370f0f08091727080b3f170f080b1f1f09080f0f0a17170908090a1717081f17090a0e0d0c,
    0x091f27080f17080b0f0f08090a0f0f081717090a0e0d0f0f082709170f081708170f08090a27170f,
    0x010f0f080f0f080f090a1f170f080a0e0f17080f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5791 : Checked
    (route true [2, 4, 0, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0f0f080a080f0f08170a0f0f080f0a1f0f090f0f080a0e080d0b0f0f081f0a0f0f08170a0b09,
    0x010f0f0a0f0f08170a080f0f08170a170f0a1f0f0a0e080d0f0f0a1f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6504 : Checked
    (route true [2, 4, 6, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a1f270a0c0b1f1708272f0a0b0e090d1f0f081f170a0b272f0a0e172f092f3f0a0b171f0a0e0d08,
    0x013f1f270a0b1f2f09170f08170f080a0b1f17081f1f0a0b0e09172f0a170e271f0a171708171f08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6746 : Checked
    (route true [8, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f271f0b0a27272708082f3f370b092f1f170a171f082f1f0b0c0b09080a0c1f1f0c1f0e0d09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6800 : Checked
    (route true [9, 3, 8, 0, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x081727090b171f090c0e3f270a0f17091727090b080f1f090c3f2f27080b171f0908172f090c0e0d,
    0x010f0f090f2f080a170f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6819 : Checked
    (route true [12, 9, 8, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0c0f0f080f0f080a0a0b082f270a0f0f0a171f081f27080a090b0f170a1f17082717080a0b080c,
    0x0127370a1f37170a0b1f0f170a0b0a092f270a170f080f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
