import SPR.N8.Atlas445.Pos023

/-!
# Kernel checks of 824 closed cells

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
theorem tilePos0048 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0147 : Checked
    (route true [8, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0389 : Checked
    (route true [13, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0580 : Checked
    (route true [6, 3, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f080a170f081f1f1f08080b1f17080a2f0e0d171f0f08170c0b270a17080809271f17091708090c,
    0x012f2717080b2f170f080b2f0c1f0e0d3f172f08270e0b1f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0606 : Checked
    (route true [5, 2, 8, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f080e0a090b0c2f1717080f08092f1f270f0808271709171f0a080a090b1f1717170b090b0c0e,
    0x0b0e27370b171f0f080e08271f080a09271f1f0f0f08080c080b2f1f17091f0f080809271f2f0817,
    0x01272f2f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0773 : Checked
    (route true [7, 4, 9, 8, 12, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117170f080a2f0b2717091f171f08170b0c0a0d170b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0797 : Checked
    (route true [5, 9, 10, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171709272f0b0b3f093f1f090c1f082f0d270a1727170809170a2f0c0e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0991 : Checked
    (route true [2, 0, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f170a1f271709170a0c0b1f1f0f080b09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1730 : Checked
    (route true [0, 2, 11, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x170a0f0f090e1f0f081f0a1f1f090e0d271709170a170f09170a0e170f081f0a170f08170a0e0d0b,
    0x01271709]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2171 : Checked
    (route true [5, 10, 9, 8, 11, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f09080b170f091f0f080f090b0a271f090f08370f09170f080e37080b1f170f0e0b0f080a0c0e,
    0x0f0b0f091f1f0f080b170f090a0f0f0b0f0a090c170f0e0f0f08090f08170f08170f080e1f170b09,
    0x0117]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2440 : Checked
    (route true [13, 12, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f090d2f1f0a37082f0c2727081f0a2f2f09080b27270a0d09171f090c1f17092f0b1f08370c0a,
    0x01271f0a2f17082f0a0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2637 : Checked
    (route true [6, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f1f09092f0e171f08272f0908170e1f1f170908090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2662 : Checked
    (route true [6, 2, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f0f08092f0e0f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2980 : Checked
    (route true [2, 4, 6, 12, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f1f08270a092f170a1727090e0f0f080f0a2f170a0e090d0b1f2f09170f08270e1f0f080a0b08,
    0x01172f090f1708170a090f1f092f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3212 : Checked
    (route true [0, 4, 5, 3, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2709370b2f1708370b0a3f3f0a09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3264 : Checked
    (route true [1, 6, 4, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d090927080c1f17270d092f080b2f1f172f0d09092f0c1f2f1708090f0b0b2f080a0e0d2f08,
    0x0117272f27172f0d09093708171f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3505 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17373f0b373f0b0c2f080d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a09372f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3634 : Checked
    (route true [11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x083f2f08370b2f080c0d170a093f080d170a3f2f080d170f173f0d170a2f08092f080d170a370d0b,
    0x01170f173f2f08370b2f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3828 : Checked
    (route true [9, 4, 7, 5, 5, 3, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273f092f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4017 : Checked
    (route true [8, 7, 10, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4399 : Checked
    (route true [1, 7, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27170a1f1709090d171709171f08090a172f0827090f1f081f090a2717091f0b1f1709370b0a0d0b,
    0x011717081f09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4507 : Checked
    (route true [12, 1, 3, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a0a271f09170927170a0f0f08090a0c170f0817170a0a1f0f081f0917170a170f08090a0c0e,
    0x01170f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4520 : Checked
    (route true [5, 10, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2708172709171f091f0f083f0a0b2717080d090e1f27080c2f1f1708090a2f1f091f17090a08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4742 : Checked
    (route true [5, 3, 8, 9, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f090a2f17082717080a0c271708370a370c0e1f1f1f08091f171708090a1f1f0a0c271f0a0e08,
    0x012717081f1f08091717]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5126 : Checked
    (route true [4, 2, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727172f0d172f0d0a092f080d092f270808271f081727172f0d172f0d0a092f080d09272708080b,
    0x013f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5196 : Checked
    (route true [8, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5242 : Checked
    (route true [8, 9, 0, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5374 : Checked
    (route true [12, 4, 0, 3, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080f0f0809371f0b0b0f0f081f0a0f0f08170a17090b0a171f080f1708091f0e2f1f17090b0a0e,
    0x010f17080f0f0817]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5392 : Checked
    (route true [6, 5, 4, 10, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b170e1f081f1f0a1f27270a0d0b1f270a0809271f2709093f1f0a2f270a090b172f0f0809080a,
    0x01172f092f1708172709]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos5550 : Checked
    (route true [7, 13, 9, 4, 5, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0e170f090a0c0f17080f0f080e0f17083f0e0a1f0f090f17080e170f0e27090a0c0d0b09,
    0x0f08170e0a0c0d0b0f0f080f090f0f080a1f0f090f0f080a1f0f090f0f080a0c0d0f0f090f0f090a,
    0x010f0f082f0c2717080a0f0f080f0f080a1f1f170a090c1717080f0f080f0e0a3f170e0f]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos5607 : Checked
    (route true [9, 1, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f1708080f091f0f080f0908170f2f080f0f080b0f17081f090c081f090f0f080f0e0f09080d0b,
    0x0f080e0b081f091f1717082709083f090c1717090f09170f09170e0f090a270f0817090c0f08080d,
    0x010f0f27080817091f0f081709080f170f0b270f0a0a0f0f080f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5809 : Checked
    (route true [10, 8, 6, 2, 4, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f17080a0f0f090f0f090a0d0f17090f17090a0f0f080f0f0809170f080c0f0f080f0f08090a0d08,
    0x010f0f09]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos5854 : Checked
    (route true [9, 5, 10, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f081727080a2717090f0f080f0f080a1f0e0a0d0c080f0f080f0f0a0a090b0f0f0a1f09090c,
    0x0a170f0a090c0d17170a1f2709271f090a0c0f0f081f0a09080f0f0a1717080f0f080f090a0c0f17,
    0x01170f0f080a17091717081f17080a0f0f0a090f17080f0f090a2f17091f170a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6215 : Checked
    (route true [7, 11, 2, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f1f1f0a091f0d0b2f370c172f08370a3f1f0a2f1f170a09080c271f2f08090d0b091f27090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6333 : Checked
    (route true [12, 10, 0, 9, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f080c0e2f1f091f0b171f081f0b3f270b0a0c3f1f0b2f1f0b0a272f1f080927271f08090a0c0e09,
    0x011f1f0a2f0b1f270a0c271f270a092f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6763 : Checked
    (route true [2, 3, 0, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01170f09170a27081f27170809171f0f080b2f0a27080d0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
