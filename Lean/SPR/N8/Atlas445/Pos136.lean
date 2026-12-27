import SPR.N8.Atlas445.Pos130

/-!
# Kernel checks of 789 closed cells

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
theorem tilePos0009 : Checked
    (route true [7, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0145 : Checked
    (route true [9, 5, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0328 : Checked
    (route true [4, 13, 12, 7, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271709270c2f1f1f0a081f093f0e1f2f0b170e0a1f0c08171f080917270f09170c0827090b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0989 : Checked
    (route true [11, 12, 3, 0, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080b170a]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1220 : Checked
    (route true [2, 11, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f0f0909080a0f0f0f0f0909080f0f0f0f0909080a0c0d08090a0c0d08090d08090909080d,
    0x0a0d0c08090a0f0f0f0f0f090f0f0f0f0909080f0f0f0f0909080a0c0d08090f0f0f0f0f0f0f0909,
    0x08081f092f2f0b081717090f0f0f0f0f0f0f0f0f0f0f09090f0f0f0f090f0f0f090f0f0f0f090908,
    0x0117271f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1283 : Checked
    (route true [3, 13, 2, 11, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f27080c2f0b2f1f2f082f0d0c093f3f3f2708270d0e0c08]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos1499 : Checked
    (route true [8, 7, 10, 9, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0f080f0e3f170e0d272708090f0f08080b1f0f081f0f0e0b0f080a1717092f0a0f080e0c0d,
    0x0a0f0f080f091f0a0e0c270f08170f0e0b0f170b0a1708171f0f080b1f0a0f080e0f0f080f09270e,
    0x01270f0e170f080a0f080f0f080f090e1f0f0e0f0f080f0e0f0f08090b170817270f080b0f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1621 : Checked
    (route true [5, 8, 7, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082717090b09271f080e2717081f2f0b091f17080e0a27271f27080b09370e2f2f1f080b2f0e0a0c,
    0x01271f08171f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1695 : Checked
    (route true [13, 3, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f2708270d090c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1869 : Checked
    (route true [4, 10, 7, 5, 2, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27092f0a372f1f17082f0908171f0f08080a0d1f0b2f1f081f080f1f1f0a08270c2f08170b0d090e,
    0x011f1f08]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2063 : Checked
    (route true [2, 13, 11, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09270e0c0f0f0f080b17091717080a1f17080e0f0f081f09170f080a0f0f080e0c0d080f3f08090b,
    0x01170f090f09271f1f080b1f0e1709083f1709270f17080b2709170f080e170f082f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2126 : Checked
    (route true [10, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090e170f0f0817270b0b083709270f1f080b27090a170f0f08082f091f17080a0e0c0d0f2f080908,
    0x0f08170e082f092f1f0f0f0a0b080f170809170f0f08081f090e0c270f2f08370a081f0f0f080827,
    0x010f17081f0b0f09170f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2280 : Checked
    (route true [7, 1, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f0827093f1f091f27080e0d270b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2443 : Checked
    (route true [10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2709271f17080a2f0e272f0a090a2f2f2f090a08172f0a0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2831 : Checked
    (route true [13, 0, 5, 3, 8, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08080f27080917270827270a2f1f09370c0e080f2708090a271f3f090e171f08370f1f08090e0a0c,
    0x011f1f2f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2836 : Checked
    (route true [9, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0827091727082709171f080b1f1f090c2f171f082f0b09171f080c0e080d171f082f270927090809,
    0x011f170937270927091f27090c2f0f0f08091717090b1737090c0e081727]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2859 : Checked
    (route true [3, 1, 11, 5, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b09370c1f37090e1f2f271f08270e0a092f0c2f27080e082f1f1f081f1f08082f0c092f1f080e0d,
    0x01171f0817270827]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3210 : Checked
    (route true [12, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3370 : Checked
    (route true [0, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170817272f08271f080b270a092f0a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3407 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3471 : Checked
    (route true [0, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f082f0a270a09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3613 : Checked
    (route true [8, 7, 6, 11, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f1f083f27080a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3681 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4314 : Checked
    (route true [5, 0, 10, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a0e2f2f091f1f081717080a0b1717080f0f080a0937271f0a0b2f1709090a1717092f0a0e0c,
    0x01272f082f1f0a0b171f08090f0f081f0a1f090a271f091f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4543 : Checked
    (route true [13, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f171f080a0a270d09371f270b1717082f171708090a2f3f080b090e2f1f080d0b2f0c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5243 : Checked
    (route true [2, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2709080b1f170f08170f2f090d27081f08090e2f271f08171f172f0d092f080d09272709080e0b0c,
    0x012f170f27090d1f081f0809371f17172f0d0d092f08091f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5299 : Checked
    (route true [12, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a270f090f0f0f080a0a082709]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5449 : Checked
    (route true [1, 7, 5, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f090b0a2f1f09371f090a080d0c0b371f0a371f08270f081f27091f080b0f27092f080a0c0b0a,
    0x011f373f0a0c2f17082f17080a0f1f080f0a27271f08271f08090d1f1f081717]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5634 : Checked
    (route true [7, 5, 3, 1, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0917170f170f0a080c0e270f0f080b0a080b37370a090f0f08170a0f0f0f0808170a0b3f090a0c,
    0x011717170a080f0927170b0a170f090f170f0a0e0f0f080a0817]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5716 : Checked
    (route true [12, 10, 0, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x272f080e0f0f0817090f0f080e0a0f0f08170a370f0a091717090e0f0f080f0f0809170f080e0a0c,
    0x010f0f08170a0f0f0809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6209 : Checked
    (route true [9, 12, 1, 3, 0, 11, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09081f2f1f0a09271f0a1f2f0b1f27090a09080c1727093f0b171f09081f0e2f270f082f0a090c0e,
    0x012f1f0a171f09270b0927270b1f1f0b0a1f1f09270a27170a0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6242 : Checked
    (route true [2, 7, 3, 1, 4, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f27090c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6309 : Checked
    (route true [5, 10, 7, 9, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f0a170e2f2708371717080a0c2f2f2708090e09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6609 : Checked
    (route true [5, 7, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f270b090827270827080d2f17081f27080b170e2f270a271f0a0b091f1f0a27370b09080a1f0e0c,
    0x01271f082f08372f0b2f270a080a2717080e2f17082f0b2f2708270b091f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6624 : Checked
    (route true [5, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127370a27270a271f0a372f270a0a2f080e0b0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6828 : Checked
    (route true [10, 9, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0a0f0f08170a0917270f08170a0b2f080e371717091f08270a0b1f17270f08092f0a0b0e0d0c,
    0x011f2708]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
