import SPR.N8.Atlas445.Pos172

/-!
# Kernel checks of 701 closed cells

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
theorem tilePos0205 : Checked
    (route true [7, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0374 : Checked
    (route true [12, 0, 3, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f08080b0c0f0f09170f08170e17080b171f090c0e0f170b0f170f080b0c0f170f080b1f0c0e0a,
    0x0117170e0f0827170f08090b170f090f082f0f08270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0515 : Checked
    (route true [2, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0562 : Checked
    (route true [6, 5, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0927170b0f0e0b1f0f08170f082f0c0b1f0e0d080a092717082f0f082f0d2f1f092f08170c0a090c,
    0x1f08080a3f2709170f081f0c170e170f08270c170e0d08171f081f0e27270c1f0e0d2717090b170f,
    0x01372f1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0611 : Checked
    (route true [2, 7, 1, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f27170f080e0b2f0e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0642 : Checked
    (route true [6, 3, 9, 12, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f0b272f0b0c1f270b271717080b0c27170f080c1f0a0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0675 : Checked
    (route true [3, 7, 10, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0687 : Checked
    (route true [4, 5, 2, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01372f091f2708271f0908172f0809170f082f090e0b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1273 : Checked
    (route true [11, 12, 7, 9, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708371f1f080837090a0f1f0817090b171f08171f0827090a1f0e171f081f090b0e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1327 : Checked
    (route true [7, 8, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f27090c2f09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1342 : Checked
    (route true [7, 1, 11, 13, 5, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f1f090c1f0b271f09170b2f1f1f090a0c0e272f2709082f0b372f09271f080c0e0d]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1738 : Checked
    (route true [2, 4, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f080e091f0f08170c1f0e170f08170a270c1f17080e090d0b170f080f0e0f0f090f0c170e0b08,
    0x012f0f080f0e1f0f08170e092f170e170f08170c1f0e090d270f08170c170f080e0f0f080f0a170c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1797 : Checked
    (route true [4, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271f0e08091f0c1f2709370b1f2f091727080e0d1f0c1f272f1f0b0b091f0c2f2f37080b0e080a09,
    0x01271f08272f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1933 : Checked
    (route true [12, 7, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272709271f2f080827170b090a371f1f09080c370b372709270c370b0e]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2519 : Checked
    (route true [11, 9, 0, 12, 10, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c171f091f27090a171f080e1f2f080c0d27171709092f1717090a1f0e1f0c0d080b091727090e,
    0x2f1f080b1717091f17090a27171f080a270e2f0c0d1f270a081f1709272f0f09080a1f1f090e1f27,
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2683 : Checked
    (route true [6, 5, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f0c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3052 : Checked
    (route true [8, 4, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f270927080a172f0a0c1f370a0e2727082f082f270b1f0c0e0b2f372f0b2f1f080e0a0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3221 : Checked
    (route true [8, 5, 7, 4, 5, 5, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f082f0b09372709080c2727092f080b271f0837091f37090a3f08171f2708090c2f2f092f080b0a,
    0x012f27092f0b2f27092f080a3f082f2f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3380 : Checked
    (route true [10, 5, 9, 7, 1, 4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b2f083f27083f27080b2f080c0d170a090f3709080f173f3f0b3f3f0b0c2f080d170a3708090c,
    0x010f173727083727]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3616 : Checked
    (route true [0, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f08270a09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3733 : Checked
    (route true [2, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f1f2f09270b27082f08090b271f17370d092f08091f2709082f1f3709270b27082f08090b0c0d,
    0x01171f1f172f0d092708092f2f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3926 : Checked
    (route true [10, 11, 9, 7, 1, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d27080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a093f080d170a3f270d2f080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3933 : Checked
    (route true [8, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4378 : Checked
    (route true [2, 13, 11, 5, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270c081f270a2f081f0e0d0b271f0a272f0908271f0a2f3f0a370e082f1f1f080a27370a080d0b09,
    0x01271f082f081f0e2f1f1f080a172f09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4386 : Checked
    (route true [12, 4, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b1f1f092f081f1f091f1708080927370a2f27080817170a1f1f0908090b0a271708272f090a0e,
    0x011f0f081f17081f0809270f0f08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4946 : Checked
    (route true [5, 3, 1, 6, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c2f170827171708090a1717171708090a37270a1f1f0a0927170a080a2f1f082f1f0a0a0e0c08,
    0x011717081f270a0a0f170f090a0f0f0a271f0a08172f08090a1f2708171f090a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5385 : Checked
    (route true [3, 1, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a172f1f082f090d2f1f0a2f0b0a1f271f082708271708090d2717082f0a2f270a0b0a0e0d0c,
    0x011f271f082f1f080a0d272f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5519 : Checked
    (route true [0, 2, 13, 11, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f170f090d0b0f0e]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5540 : Checked
    (route true [10, 0, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727091f0e270a270f0817091f0e1f0a17171f090b27091f0e270a17080c0d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5824 : Checked
    (route true [13, 4, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080a0f1f090b171709270f0f082f0a170f0a1f170a090d0e0b0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5901 : Checked
    (route true [5, 7, 1, 9, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f270809271f0e173709080a270b1f0e27372708092f0b170e0c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6181 : Checked
    (route true [12, 9, 3, 8, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2717081f170a0b081f0f08270a0e2717170a0b1f1f17080b17270b0a092f1f1f0a0b08172f090e0c,
    0x012f170f0a0b172f0b17170b0a09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6357 : Checked
    (route true [8, 2, 4, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f0a1f3f1f2717080b0a090b172f0a0d2f0c270e]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6443 : Checked
    (route true [4, 13, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f0a27170f0909170f0817090b1717083f0f0a091f1f0827090b0d170f080f0a1f0f080b080e0a,
    0x1f170b0b170f080f0f080a270b1f170a0f0f081f0a1f0f080f0f080a0c0e17170f082f0a0e0b0d08,
    0x012f2f0827170a27170a0c09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6613 : Checked
    (route true [11, 12, 7, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f2f0a170b2f2f0a2f0b08272708270b271709271f0a0b080a27370a2f080e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6734 : Checked
    (route true [11, 10, 1, 0, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f0b1f0a1f270b1f0f090a172f0b0f0f080a0e0d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6735 : Checked
    (route true [3, 8, 0, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f17080a2f0b0e17272f0a09170b1f1f2f0909370b0a3f17081f0b2f1f081f0b2f1708080a0e0d0c,
    0x0137172f080a1f0b171f09171f090a1f0b1f1708]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
