import SPR.N8.Atlas445.Pos049

/-!
# Kernel checks of 852 closed cells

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
theorem tilePos0128 : Checked
    (route true [7, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 84 leaves below the indicated path. -/
theorem tilePos0266 : Checked
    (route true [4, 5, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d09080a,
    0x0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f,
    0x090a0c0d080a0c0d09080f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c0d080f0f0f0f1708090f,
    0x0f0f17090f0f0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09,
    0x010f0f0f0f0f090f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0279 : Checked
    (route true [8, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0290 : Checked
    (route true [5, 9, 8, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0c1f1f080f1f0f080b1f0d0c0a08090f1f1f08170809270d0e0b1717271f08170e0f0c0b09170e0c,
    0x01271f0c172f0b093f0a170f08170c170a080f17090e1f27081f2f0c271f081f1708170e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0331 : Checked
    (route true [4, 13, 5, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090e170f080f0e1f0a08270c2727081f1f09170f08170e081f0c172708171f09170d081f0c0a090b,
    0x01272f080f2f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0342 : Checked
    (route true [2, 1, 11, 13, 5, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x37172709271f080b271f1717080b090d0e2717081f0b172717080b1f08170f271f080b090d0e0c08,
    0x01272f3f2f1f090c08272f171f090c080d0e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0398 : Checked
    (route true [6, 9, 4, 12, 8, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f2f1708090b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0437 : Checked
    (route true [1, 7, 13, 10, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0b370f0e3f0f0e2f090b0c172f0827270b0b2717091f2f0b27090b0c0d0f170b2f1717080b0c0a,
    0x010f1f08171f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1424 : Checked
    (route true [2, 12, 8, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08170a1f0e0d090f0f080f0e080b1f170f08090f080e1727090f081f1f0f0909270c0f080b1f0e0c,
    0x011f0f080f0a170e170f080f0e090f0f09081f0f08170a0f0e170f08170c1f0e0d170f080f0e170f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1449 : Checked
    (route true [4, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0b17170817081f0e172f08170e171708170e0a272f091f0e0d270c0f1709270d170c170e080b09,
    0x01271f170817]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1593 : Checked
    (route true [5, 7, 10, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f09171f082f09272f1f09080b0a2f370b0e2f3f0b371f2708090a370e0c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1659 : Checked
    (route true [5, 8, 10, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727270b27090e27270b1f0a3f1f092f3f1709080b2f2f1709080a1f27081727082f090b0c0e08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2016 : Checked
    (route true [4, 5, 0, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17090f0f0817090f080f0e09170f090f0e0f0f090f0e0b2f0f0a0f0f090b09170f090e0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2041 : Checked
    (route true [4, 5, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f090f09170f090f0e17092f082f0c270f090a0b2f0e1708]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2174 : Checked
    (route true [1, 11, 12, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0f08080f0917080f0f0f170808170a0c1f080b0f0f0b0a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2292 : Checked
    (route true [12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f09172f0b0c080f0f082f0b090a0f17081f090b0f0f081f090f17082f090a0f170827090b0e0c,
    0x010f0f270a082f09170b0f0f082709270b0e0f17081f1f092f09080f0f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2382 : Checked
    (route true [2, 1, 11, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271737080d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2467 : Checked
    (route true [2, 0, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f09170f090f0e0b17170f080b09170f090c0f08270e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2694 : Checked
    (route true [3, 1, 13, 11, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717170808080f1f080f0f08170b0f1f080e0c2f1f08271f082f08271f080e0c080d]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2912 : Checked
    (route true [4, 7, 12, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0817090f27080a0c0e080d0b0f170827170a0809271f1f080817172f08080f17080a0b170f08090a,
    0x17080e0f17080a080f0f0a370f0a170f0a270a0e080f2708270a3f170a0f0f080a0f1708170a0f17,
    0x011f0f0a0f0f080f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3160 : Checked
    (route true [13, 12, 3, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f2708271708080a090e1f1f0a171f091717090a0b1717082f0a2f0f0f08091f1f090a0b090a0c,
    0x011f171f0f0817080a0e170f0a270f0f080b170f0f080b0a27170a080e0a171f092f1f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3193 : Checked
    (route true [9, 8, 0, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x272f0b0d373f0b0a37270a08271708370a090d0c2f2f3f0a2f093727370d370827270a090d0c0d0b,
    0x010f0f0a2f1f082f17080a2f1708090d0f0f08270a0f0f08092f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3405 : Checked
    (route true [2, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d1717092f0d27080b17370d1717092f0d27080b0c27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3653 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos4316 : Checked
    (route true [7, 10, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a1f1f080f0f080a0b0f0f081f0a092f1f090f0f08170a0b170f0a090a2727091717090a0e0c0d,
    0x0a170f092f17080a0e0c171f080f0f080a0f0f08090f0f0a17090a2f0f081f09170f090a0e170f08,
    0x01170f0a0f0f090a170f090f0f080a0e0f0f080f0f080a0f0f080917170a1f09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4323 : Checked
    (route true [10, 9, 13, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f082f0a3f0e1f2f081717080a171f090c2f0e08171f091f17080a1f0e1f1f082f0a1f0e080d09,
    0x012f270a370c1f0e27270a2f0c08172f093f08270e0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5086 : Checked
    (route true [8, 7, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5506 : Checked
    (route true [6, 9, 11, 5, 3, 7, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117270827170908170f0809]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5644 : Checked
    (route true [13, 5, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0f08090f0f090a171709270f090f0f08170a0b170f0a080e2f0f0f091f0a0e27080a0c]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5719 : Checked
    (route true [10, 7, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f27090f0f08370a0b170f080f0f080a09271f090e0f0f080f0f080a1f170a09170f090e0a0c0d,
    0x0f080f0f0809170f080e0a0c170f08170f0a0b0f0f0a092f17090e0f0f080f0a0f0f08091f0f080e,
    0x010f0f0a17090f0f090e1f0f0817090a0f0f08170a0f0f0a090f0f090e17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5819 : Checked
    (route true [2, 8, 6, 11, 2, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0a1717080f0f08270a0c08170f0a0f0f090f17080a0c0f0f08170a3f170a272708090c080d0b,
    0x01271f0c0f0f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5937 : Checked
    (route true [11, 5, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f0e0c2f370b0d082f2f2f1f0b08090b372f092f08271f2708090b0a272f2708271f080a170e090e,
    0x012f1f0b270e271709270b1f170b270a0d091f1f0b2f1708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6019 : Checked
    (route true [13, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0f0b0c0a092727270d2737092f2f0a2f2f27080d1f0b1f17080d080c093727090a1f0b0e0d0c0f0b,
    0x012f2f0f090917370f0b0a1f272f09090f1f0f09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6491 : Checked
    (route true [11, 13, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012727081f0b2f1f272f080a1f2717080a080e171f080b09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6554 : Checked
    (route true [5, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x082f0b270c09080917172f090927271f0a2f2f0e0b09080a171f370a091f080e171f270a2f0e090c,
    0x011f1727092f1727]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6739 : Checked
    (route true [3, 1, 0, 9, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f1f09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6743 : Checked
    (route true [8, 0, 9, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f27090a2f0b2f2f0f1f09080a173f090b1f1f2f27170b0b090a0d0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
