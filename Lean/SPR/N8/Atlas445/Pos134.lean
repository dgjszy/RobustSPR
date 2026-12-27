import SPR.N8.Atlas445.Pos128

/-!
# Kernel checks of 723 closed cells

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

/-- 7 leaves below the indicated path. -/
theorem tilePos0397 : Checked
    (route true [2, 4, 12, 8, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717082f1f270b090b1727090e]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0639 : Checked
    (route true [6, 10, 9, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01171f09170a1f17080f0a091f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0810 : Checked
    (route true [11, 5, 3, 7, 1, 9, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171f1717270d0d090d1f0f0f0f091f0d0d090f0b0b0f170f3f0d090d271f171f0d090d0b0a0f0809,
    0x01271f27090b171f090a0f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1369 : Checked
    (route true [0, 10, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0827090b0a3f27090c2f2f080e171f08171f082f090b3727090a370c2f0e0d1f2f081f0e2f0909,
    0x012727091f17091f1f082f09080b1f1f081f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1382 : Checked
    (route true [5, 8, 0, 3, 2, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170e0f09080b27272f080817090a170f081f09270e0e272f081f37082f090b1717081f090a3f0e0c,
    0x01171717080817092717]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1408 : Checked
    (route true [8, 0, 2, 10, 11, 13, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080b0a1f1f082f171708090b0c272f091f0c0e2f171f08091f2708371f1f09080b0a3f0c2f0e0d,
    0x01371f1f09081727082f2709090b3f37091f1f091f2f081f2f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1993 : Checked
    (route true [3, 0, 12, 4, 8, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2114 : Checked
    (route true [7, 4, 1, 3, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b172727271f0b0a0c082709270f091709171f0f0f081f0b0c2f090837090f2f0817090b0a0d0e,
    0x0117271f171f080e272f0f0f08170b0a0e0d0c081709]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2151 : Checked
    (route true [6, 9, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f082f2f0f1f080c0a371f08272f0827080c082f1717082f170f08080c080b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2333 : Checked
    (route true [3, 7, 1, 10, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2369 : Checked
    (route true [7, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a37271f08090c2f0f17090a0e2f2709082717080d0b172f0817091f2f2f08090d3f0f082f0d0a09,
    0x011717093717090a2f1f17090a082f1f080d1f1717080a1f0f080a0e2f1f17081709]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2427 : Checked
    (route true [4, 12, 3, 13, 8, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a271f081f1f080a1f1f080c272f0a081f270a0d0b1f0e092f2f271f08270a2f0d3f0c0b1f0e090a,
    0x01271f1f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2819 : Checked
    (route true [6, 5, 10, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272709092f1f172708090b0a27372f0a0b270e2f270f08170e0b0a08372f080c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2877 : Checked
    (route true [5, 3, 8, 9, 4, 0, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0927170a2f080c1f170a2f082f1f081f082f17080a0c0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2994 : Checked
    (route true [13, 2, 4, 7, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f090a0c081f270a271717080a080d3f172f081727082f271709080a0c08171f08272f08080d0b,
    0x01172f0817091f1f0a2f092f1f2708081f27]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3282 : Checked
    (route true [13, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27092f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3429 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a09372f0a080f173f370b2f083f370b2f080c0d170a09372f0a080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3574 : Checked
    (route true [0, 5, 3, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0927271f091f080d371f08090a1f2709372717081708090a0c]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3672 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4129 : Checked
    (route true [8, 2, 13, 4, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a270c0d172709081f0f080e2f270a2f0b1f1708270a3f0c1f0e082727082f0a270e37270a080d0b,
    0x01171f091717080a1727090c3f27]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4621 : Checked
    (route true [11, 0, 12, 8, 3, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708271f08083f0d271f27080a09171f08171708090b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4733 : Checked
    (route true [5, 10, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a171709172f080b0f17080f0f08090a0c172f08172f080b0f0f0827090a1f3f09171f090a0c0e08,
    0x010f17082f0a1f17091727080a0c170f090f1f080a171709171f080a0c0e0f2708270b1f0f0f080b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4784 : Checked
    (route true [11, 0, 12, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f091f0f1708271f0f0f08170b0a0c0e0d0f270809080f1f080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4898 : Checked
    (route true [2, 4, 0, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f0b2708]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4922 : Checked
    (route true [10, 5, 8, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270e270f080a2f271f0a0b1f1f081f170a0b092f272f090b081f1f092f0a271708080a27170a0e0c,
    0x0127270f080b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4951 : Checked
    (route true [10, 1, 13, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08090a080c2727081f080f0f0a171709080f0f080f0f080a172708091f0f09270a1f08080c0d0a,
    0x010f0f0f080a0f0f0f090a17170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5009 : Checked
    (route true [8, 7, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5507 : Checked
    (route true [13, 9, 11, 5, 3, 7, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f090e0f27082709171f080e0c0f17081709170f080e171f081f0e0c0a0d0b271f0a27090908,
    0x2f1f093717090f17080a2f1f090c0d0f1f0827092717090c0f170827090a0f370f0a080f1708090f,
    0x011f1709271f091f090b170f0909]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos5639 : Checked
    (route true [7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080a170f0f080a0f0f08170f080a0c0e17170a0f0f0a0f0f080f09170f0f080b0a0c0e090d0b,
    0x0e1f0f0a170f1f080c0f17080a0e090d0f0f080f0f081717080c0e0f1f080f0f080f0f080a0e0917,
    0x010f0f0a0f0f08170a0e0f0f0a0f0f080a09170f080f0f080a1f0f0a1f0f0a0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5883 : Checked
    (route true [2, 4, 12, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f2f082f0b2f0a0e3f0b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5895 : Checked
    (route true [5, 7, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f08270a270b270e2f27082f0b272f080a170e0c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6049 : Checked
    (route true [2, 4, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f2708272f0b271708170b2f08090e2f270b0b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6396 : Checked
    (route true [4, 12, 7, 10, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f172f092f080927370b271708272f090b092717082f1f17080a09080a171f0f080a0e]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6594 : Checked
    (route true [1, 7, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09080a0c2f0f1f090817172f090927273f0b09080a2f17172f09090a0c0d1f2f0827172708090c0b,
    0x01172708270b271f1f0909272f08272f0a09080a2f1f0b17272f080927172709]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6751 : Checked
    (route true [11, 12, 2, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f08170f17080f0f08090b0f17080a0c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6840 : Checked
    (route true [4, 5, 3, 0, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080e0b081f27170a0b171f080f1708270a0b093f170f083f0a0b080a1f1f0b27081f371f0a090a0e,
    0x011f0f08270b0f0f081f0a371f0e0b091f170a1717080f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
