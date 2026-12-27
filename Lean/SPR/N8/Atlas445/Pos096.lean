import SPR.N8.Atlas445.Pos090

/-!
# Kernel checks of 747 closed cells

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
theorem tilePos0022 : Checked
    (route true [2, 4, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0057 : Checked
    (route true [8, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0316 : Checked
    (route true [13, 8, 7, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17270b1f0e0a080b0f1f090c372f2f27170808091f17080c0b0a1f1f1f1708170e170a09170c0b0d,
    0x01172717081f0a092f2708170e2f2f0b2727080e3f170e0d271727080b0a092727170c0b1f0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0430 : Checked
    (route true [2, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0b27091708270f080e2f1f270f080b0e270a27170f080b170a09171f092709170a1f0e27080e0b,
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0750 : Checked
    (route true [7, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0862 : Checked
    (route true [5, 8, 9, 3, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f2f09091f1f170809272f080b080c1f1f0b170827170a1f17080b2f080927371708090c270e0e,
    0x011f1f08172f092f270b090e1f1f090a2f27091f0a0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1381 : Checked
    (route true [1, 0, 3, 2, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1505 : Checked
    (route true [5, 0, 8, 3, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0927171f080f09080a1f1727081709080b2f1f1709082f272f08080b371f091f2f0827090b0a0e0c,
    0x01171f081f0a1f0b1f3f082f091f27081f090a0e1f1f2f08082f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1509 : Checked
    (route true [1, 0, 10, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f081f09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1811 : Checked
    (route true [3, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f08]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2022 : Checked
    (route true [4, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c270f080e0d081717170808090f0f2708081f091f090b0a2f1709171f082f081f0e171f08090a0e,
    0x010f0f17081f09081f091f17090f0f081f091f17080a2f0c170f080e170f081f092f1f080a27]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2189 : Checked
    (route true [1, 4, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f09080d1f09170f0908170f08170e0f091f080a2f0f0f09081f0f08170f080b0d1f0917170e080b,
    0x011717083f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2250 : Checked
    (route true [0, 2, 10, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e17080f0f09170a0f0e0c0d170f08090b27170f09270c0f090b0a2717092f0a0c170f090e0d1708,
    0x01170f09171f09270c1f0a27090b2f0e17170917091f0f0f0809170e1f2f0b17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2347 : Checked
    (route true [2, 6, 5, 4, 0, 8, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08082f0b2f1f27080837090a2727080e272f08270e0d0c270b081717081f1f08171f08080c1f0b09,
    0x01272708172f08270927170827080d0c170b1f2f082f0d372727]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2721 : Checked
    (route true [12, 1, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f091f0f09080f2f080f0f080f0e08170f080a270f09170f0e080f0f080a0c2f09170f09270e080b,
    0x010f0f08170e170a1f0f080c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2760 : Checked
    (route true [10, 1, 11, 9, 13, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170827171708090e370c3f1f090a27271f08091f1f090a082727092727080a171f092f0a080d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2862 : Checked
    (route true [4, 12, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f2f2727080b170c0a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2926 : Checked
    (route true [8, 5, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271708270b3f080a1f2f271f080b091f27370b090a0c27370b2f081f272f1f080b090a272f0a0c0e,
    0x012f370a2f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3128 : Checked
    (route true [11, 0, 12, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a080b0917271f17080a090e271f0a1717080a1f170a1f0a091f0f080f0a081f1f0f08090e0a,
    0x01272727080a2f3717080a170f1f080a171f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3592 : Checked
    (route true [0, 4, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f09]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos3615 : Checked
    (route true [0, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f272f3708092f2f37081f0a090c271f080b09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3746 : Checked
    (route true [0, 3, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3762 : Checked
    (route true [0, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0a270a09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3794 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0d2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4001 : Checked
    (route true [0, 10, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f3708270d1f0a09270a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4212 : Checked
    (route true [2, 11, 13, 12, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a1f2f0809270b170f0a2f0b1f270a272f092f0b0c0d1f1f0a0b272f0a270b0908]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4274 : Checked
    (route true [0, 2, 4, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f080d1f1727090d0a0b1f1f0a1717092727090a0d1f1f273f0a0d1f2f09171f1f08090a0c0d0b09,
    0x01272f0a272f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4886 : Checked
    (route true [5, 2, 8, 10, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27091f1f0a09080c2f27082f1f080a1f0f0f080b1f0f17080b0a091f1f0a271f082717080a090c08,
    0x0117170a0f170a091f270a171f0a09082f170f0a0917]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5049 : Checked
    (route true [12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f27080d170a0937080f173f3f0c2f080d170a093f080b0c0d170a093f270a080d170a,
    0x01170f170f173f0d2f08170a0937080f173f3f0c2f080d170a09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5135 : Checked
    (route true [4, 3, 9, 1, 7, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f172f0d2f08090f172f0d2f08090c3f2f083f2f080c0b0d2f08170a093f080d170a3f2f0d2f080d,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5267 : Checked
    (route true [8, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5498 : Checked
    (route true [4, 5, 9, 3, 7, 1, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08080f091f0f090f0f080f0a081f0f090f0f08080c1f090f0f080f090e0d080b1f0f081f0b09,
    0x010f27081f0f090a2f1f08170f0f08081709270f081f0e0a0d080f0f0817091f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5542 : Checked
    (route true [2, 13, 4, 5, 3, 7, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f080f0f0a0b1f090f1708170a271708170e0f1708170a2f17080f0e0c0d0b370908]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5554 : Checked
    (route true [10, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0e2f080a171f090f27092f170a090b270f081f0a08171f1708090e1f171f08092f0e27080a0c0d,
    0x2f1f1f082708090f27090a0c0f17090f0f090f0f080a0b170f08170a0817171708090e1f0f0f0809,
    0x012f1717090b170f08080f2f090a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6512 : Checked
    (route true [11, 5, 3, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0c170b372f0b2f0b0e0d1f271f090e2f1f2f27090a0c1f271f0a0a373f0a2f0b0c0e0d1f0b0908,
    0x0117270927270909170b37271f1f080c0e172708]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6568 : Checked
    (route true [8, 0, 2, 4, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f370a271f172f080a092f271f0f080a090e2f0c0b1f3f270e0b0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6742 : Checked
    (route true [11, 10, 1, 0, 9, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f2f170f09080a271f0f091f0b0a2f1717092f080a0e0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
