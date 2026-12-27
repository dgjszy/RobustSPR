import SPR.N8.Atlas445.Pos025

/-!
# Kernel checks of 823 closed cells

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
theorem tilePos0131 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0163 : Checked
    (route true [12, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0784 : Checked
    (route true [5, 8, 11, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x270f080b08270f080e1f2f0927272f080b092f3f090a1f3f0b270a08270e0c271f17090c1f0e0a0b,
    0x011737092f0a3f270a0c1717090a1f0e1f1f0927170827090b2f1f090a2f]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos1086 : Checked
    (route true [0, 6, 7, 11, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x091f0f080a0f0f08170f0a0f1f081f0a080c0f1708092f170827080a0b0d0c1f0f08090b0f270b0a,
    0x0f17080f0a0f0f080f09270a170f0f080f1708080c27091f17080a0b0f0f0f080f0f08080c0f0f08,
    0x011f1f2f1f08170a0b2f090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1157 : Checked
    (route true [8, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1212 : Checked
    (route true [11, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f0f09090f0f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c0d08090a0d0809]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1384 : Checked
    (route true [7, 3, 2, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f092f0b271f0b27090c2717092f0b2f1f0927090c0d3709]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1806 : Checked
    (route true [13, 12, 0, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081717080f1708170a1f0b090a17172f08083f2f170a2f1f0a370c08090a0c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2559 : Checked
    (route true [12, 3, 8, 0, 9, 13, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e0f1f080f27081f0f09370e0b08270f090917170f0f080b0837090a2f270937091f1f080a0e0c,
    0x011f170f0a0f0908170f0f080b0a0f172708082709170f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2779 : Checked
    (route true [6, 12, 10, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f083f270a1f170a0e0b080f171708090c1f1f0a1f17081717081f0a2f1f080e0b092f0f080c0a,
    0x011f1f270909271f0a171f08270a1f27090e090b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2781 : Checked
    (route true [4, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082f3f0909]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2905 : Checked
    (route true [11, 0, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137170a170f08270a0b0f17080f0a1708271f090d092f2f0b1f090a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3349 : Checked
    (route true [5, 10, 11, 9, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3603 : Checked
    (route true [2, 6, 5, 7, 1, 6, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x012717370d1f081f172f0d091f080c092f082f1f172f0d091f0827172f0d091f080c092f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4045 : Checked
    (route true [8, 7, 10, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4053 : Checked
    (route true [2, 1, 7, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01170f27090d1f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4285 : Checked
    (route true [5, 0, 3, 1, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708370a0b091f2f090c2717082f1f1f0808270e0b171f08270a09171f090c0a2f1f083f0a2f0c0e,
    0x012727083f082f27092f3709080b2f270917]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4458 : Checked
    (route true [5, 3, 9, 1, 7, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a091727091727090a2727092727090a09081f2f080f1f09270a0917170a1f2f09171f090a09080c,
    0x010f1f09270a27173f2f080d0b1f271f08270c0b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4516 : Checked
    (route true [5, 3, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f0a1717080b090e1f27090c370f09270b0a2f270a2f082f0d2f1f08091f1f090c3f17090a08,
    0x01271f091f0b172f091f17080a1f0c2f27083f0a0b1f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4531 : Checked
    (route true [5, 3, 13, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272727092708090e271f090a270c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4664 : Checked
    (route true [7, 5, 10, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17092f1f0a091f1f0a17170937270a0b09080f17090c27171f090917270937270a0908172f080c0a,
    0x010f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4698 : Checked
    (route true [12, 3, 1, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f0f080f0b0c0a0f17080f090f2f080a0f0f081f0a0f2f080b0f0f08090f17081f0b17090a0c08,
    0x01270f0f0a0f090c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4851 : Checked
    (route true [12, 3, 2, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f09270a17170a2f270909080c0f0f0f080b1709271f080a1f2709170f080a1f1f083f0a090c08,
    0x01170f0f080b0f17080a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4984 : Checked
    (route true [8, 7, 6, 7, 5, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f08090e0c2727091f082f270927082f2f091f080a0c0b2717082f3f371f0927080c27080e0b0a,
    0x01170f082f2f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5226 : Checked
    (route true [8, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f1f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5401 : Checked
    (route true [12, 3, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5545 : Checked
    (route true [12, 3, 7, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f17080a0b082f0f09092f171708080f0f08090e0f0f0a0f09271f170a0b0f09082f1f080e0a0c,
    0x011f170f17080b0827091f1727080827090a1f1f0a0f0f080f0a170f1708]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5586 : Checked
    (route true [4, 7, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17091f1709170f090f0f080a172f08370a0e0b08171f0f090809270f091717081f0908170f08090a,
    0x01172f08]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos5689 : Checked
    (route true [3, 8, 11, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0f0f0a080a271708171708170f082f0e0a0917170a1f170a2f170e0f0f080a0b090a0c0e0d,
    0x0a1717090a1f1f0f0f080f080a0e270f0f080f0f080a0f0f09080e0a0c37170f080f080a170f091f,
    0x010f0f080f0f090a170f080f17090a1f0f0f08170e0a17170f0a090a0c0e0f0f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5710 : Checked
    (route true [7, 1, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a0e0c1f0f0f080a0f0f080f0f080a0e0f0f080f090f0f0a0f090a170f09170f090a0e0c0d0b,
    0x0f090a0c0f0f090f17080a0f0f0a170917170817090a0c0d170f0f080a0f0f091f0f090a0f0f090f,
    0x010f0f08170a270f0917]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5962 : Checked
    (route true [5, 6, 2, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x081f1f083727082f0c0e092f1f37271f08080e090b272717081f17080b0e0a2f172f0b270a090c08,
    0x011f2f081f27092f0b0e172f080a370b2f270b0c2f1f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6007 : Checked
    (route true [8, 2, 5, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f1f17080c1f0a092f0b270e1f0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6168 : Checked
    (route true [0, 5, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b083f0e1f1f0a2f1f08271f082f0a0b0937270a081f0e0c272f0b1f082f272709092f080c370e0a,
    0x012f1f170a0b2f0e272f27090b171f0b0a091f170a2f17081f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6260 : Checked
    (route true [0, 6, 4, 13, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f081f3f0b270a0c270f081f0f08270b270a0c0b0f0f0b0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6346 : Checked
    (route true [6, 12, 10, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17270a2f171f17080b0a1f370a0e091f3f090d1f2f091f0e1f0d080a270f1f2f0a09170e270d0a0c,
    0x0137]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6471 : Checked
    (route true [9, 4, 1, 12, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b1f1f0a0f0f083f0a17170a0c0e0f0f09370a0f0f081f0a0f0f081f0a0c0e09372709270b0b0d08,
    0x01171f09272709092f0b171f090f0f082f0a0e271f091717080f0f080a0e09173709]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
