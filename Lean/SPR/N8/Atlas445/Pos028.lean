import SPR.N8.Atlas445.Pos022

/-!
# Kernel checks of 757 closed cells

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
theorem tilePos0040 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0142 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0311 : Checked
    (route true [6, 1, 7, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0394 : Checked
    (route true [4, 12, 1, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x172f080b0c171f0b0a0e0827090b271f082f17270908170e171f08090b0e1f27082f27270e080b0a,
    0x0137272f081f0a082709372f2f17091f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0511 : Checked
    (route true [5, 10, 7, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b3f27082f0d0a3f1f0a1f0b1f0f080a09080e1f0b3f2f3709370a1f0c372f09270a09082f0b0c,
    0x011f27082f092f0a1f091f0a1f271f2709270a0908372f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0730 : Checked
    (route true [3, 8, 6, 5, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f0f0b17172708270908170b0c170f0b0a08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0768 : Checked
    (route true [7, 4, 9, 8, 5, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717270a0a2f0b2727171f0f0808270f08090d0d1f0f081717081f0f08090c0a270b0d170b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0776 : Checked
    (route true [2, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0137271f1f17090c0b17081f1f090d2f0a0e]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1623 : Checked
    (route true [6, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f1727082f0c1f272f0a0908270e1f2f091f1f1f081717080c09082f0e0b09]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos2157 : Checked
    (route true [13, 2, 11, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080a0c0f0f08170a0f0f08270f0f080b0e1f0f0f080b0a0c0d081f271f27171f081f080a0c08090b,
    0x0a270b0c170f0f080a0f0f080f0f080e171f0b0a0c0d170f0b170f0a0a090f0f0a170f0f080b170f,
    0x01171708170f]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2408 : Checked
    (route true [12, 10, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170f080a2717080b080f0f080917170a0f0f080f0e080f090a270f0f08081f09170f080a0e0c08,
    0x17081f0f090a0e0c0f1717080f0f080b080f09170f0f08080f090a1717080f0f080a1f090e1f0f09,
    0x01170f0f090a0f17080f0f080f090a0f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2514 : Checked
    (route true [7, 2, 13, 11, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372709271f092f2709270e0d0b171f081727080b09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2638 : Checked
    (route true [1, 0, 2, 13, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081727080b2709]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2777 : Checked
    (route true [8, 9, 11, 13, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f082f0a2f270a2717080a0e2f372f17080a0e1f1708270a171708370b2f170b0a1f1f0a0c0e0d0b,
    0x012f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3099 : Checked
    (route true [13, 9, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a270d27270908170d0a0b0917171f090a0f270a0f1709171709171f0909172709080b2f0d0a090c,
    0x01171f272f090a170d0a171f09271717090a1f270a081f0d0a2f2f1f1709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3177 : Checked
    (route true [4, 5, 10, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1737170f3709170a0d0b09170c2f08270a270809]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3495 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x173f3f0b2f083f3f0b2f080c0d170a09372f0a080f173f370b3f370b0c2f080d170a09372f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3504 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17373f0b373f0b0c2f080d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a09372f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3557 : Checked
    (route true [8, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4005 : Checked
    (route true [8, 7, 10, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4303 : Checked
    (route true [0, 8, 3, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17082f272f0808091717081f171f0808090b17171708090c2f1f271f080a270e09270c0d1f1f080e,
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4313 : Checked
    (route true [12, 7, 3, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a1f0f090a0e1717080f092f0b0f0f080f0f080b0f0f08090a170f0827090f0f0817090a0e0c,
    0x010f170a0f0f0a0a170f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4329 : Checked
    (route true [1, 10, 9, 13, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1708170a0f1708170a271709171f080a0c08271f0a171f080a37270a1f27083f0a1f0e0c080d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4649 : Checked
    (route true [10, 1, 11, 9, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e1f27091717090a2f270a0e081f27092727080a1f2f090e171f091f1f080a270c1f1f080e080d,
    0x011717091717080a2f2f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4680 : Checked
    (route true [4, 5, 0, 8, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f1f0809]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4939 : Checked
    (route true [13, 4, 2, 5, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27270a0b2f08270d3f3f2f0a0c1f08270d0a2f0d1f1f0a2f09270d2f17090a1f0d091f1f091f0a08,
    0x011f1f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5230 : Checked
    (route true [2, 1, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5321 : Checked
    (route true [10, 9, 1, 7, 3, 11, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f172f0d0b0d2f08170a092f080d170a3f0d170f173f172f0d0b27080d170a092f080d170a3f0d0c,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5366 : Checked
    (route true [11, 7, 10, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f17080b1f17080927170a0a272709370a0e271f091f1f0a0a2f1708270a0e0d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5398 : Checked
    (route true [9, 4, 5, 5, 3, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b27080a0c2f1f0827080b2f2f27082f27082f1f080a0c2f080e2f27080b090d173f2f092f080d08,
    0x01173f2f0b2f08372f0b2708372f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5533 : Checked
    (route true [7, 10, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17091f09171f081f27082717091717080a0d0b1f0f090908171f082f090e1f1f080f1708090c0a0d,
    0x1f27080f1708090a173f080f2f080917172708080f1f08090b1717083f090e1717080f1708090c1f,
    0x01172f080f1f0809]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5706 : Checked
    (route true [3, 9, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08090c27171708090e0d08171f081f091f2f0827090f0f08170b2f092f1f090c1f1f090e0d0809,
    0x1f081f1f08091f0f0f09080f17090b1737090e1f0f1708090c171708371f09092f0f0f08090b2717,
    0x011f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5800 : Checked
    (route true [3, 6, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f081717090f0f081709170f09170f17080e0f0f0809080d2f0b0c080f170f090809]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6214 : Checked
    (route true [0, 11, 2, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f270c1f2f09270d2f37092f0d0c0b2f3f0c2f27092f0d2f370b1f0a0c0b092f1f080a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6217 : Checked
    (route true [9, 1, 3, 0, 4, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0a09081727090c272f091f082f2f093708091f27090c0e172f0837270a091f3f092f080e2f0c0d,
    0x011f27092727090937270a172708]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6479 : Checked
    (route true [8, 5, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01371f1f1f0a0b1f1f1f0a0b0a092f370a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
