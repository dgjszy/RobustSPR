import SPR.N8.Atlas445.Pos038

/-!
# Kernel checks of 795 closed cells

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

/-- 13 leaves below the indicated path. -/
theorem tilePos0284 : Checked
    (route true [5, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f0f080c170a0f0917270f080b170c1f0a3f092f0e0e1708]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0609 : Checked
    (route true [12, 9, 8, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x171f082f172708170a1f0b09081f3f08172f08171f0b080a0c09271f17081f27081f0f08080a090e,
    0x0137]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0626 : Checked
    (route true [5, 4, 2, 8, 3, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b271708271f0b0c171f0b270e27170f080c0809272f271f1f080c2f271f270a0c090a08090b0e,
    0x012f170f08170b0c170f08171f082f0f08083f0a0c09172f]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1127 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1135 : Checked
    (route true [7, 11, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1251 : Checked
    (route true [9, 3, 11, 13, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f092f091f1f09271f090b1f1f082f090a1f1727090b0c172f090e2f2f09170e0d1f27081f090908,
    0x0127270b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1258 : Checked
    (route true [11, 1, 3, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f081f0f0808]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1642 : Checked
    (route true [12, 4, 3, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e082f090f2f080b170f270e0f0c0f0f081f0c091f080f170e270a0f08170b1f0c1f090a0e1f0b08,
    0x012f17271f1f09082f0c17170827091f0c0d2f270c170b270c172708170b170c0d0a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1672 : Checked
    (route true [1, 4, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371709370a17270f0908170a0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1755 : Checked
    (route true [13, 0, 5, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090f1f08270a0b0a271f2709083f2f0909372f1f0a270c080f2f080937372f27092709080e0b0a0c,
    0x011737082709270b0f1f0827172708270a0e081f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1873 : Checked
    (route true [3, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1928 : Checked
    (route true [6, 11, 12, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f092727090a2f0e2f171f08091f2708272709082f0e0a0b]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos2500 : Checked
    (route true [3, 1, 7, 2, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270c1f0e1709081f2f080f09270f09270c0f09080a1717081f090e1717083f092f17090a270e0c0d,
    0x0f0f080f0f080817090a1f0f080f090e1f0f0f080827092f17080a170f080e0c1f170917091f0f09,
    0x01170f091f0f080f0e080f0f0809]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2504 : Checked
    (route true [10, 8, 7, 2, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0f082f0e091727090f080a1f0f080e372f0a0c1f1717082f0a091f0e270c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3418 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3808 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3884 : Checked
    (route true [3, 4, 9, 7, 1, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f170a2f08092f080f17370d170a2f080937080b0c0d170a090f3709080d170a0f3f092f082f0d0d,
    0x01170f170f3f170a2708092f080f172f0d170a2f080937080b0f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3970 : Checked
    (route true [3, 5, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a090f0f1f270f0a08090f1f2f0f0a08090c1f0f0a082f170a0b0f0a090c0f2f09270b081f0a09,
    0x01170f2f270f0a2f0b082f0f270f0a09080c0f2f09080f2f090b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4119 : Checked
    (route true [1, 9, 13, 11, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a1f17082f0a081f1f0a271f08080d27372f0e0c1f270a2f3f0a370e0c081f2f0a2f2f08080d0b,
    0x01272708271f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4294 : Checked
    (route true [9, 13, 12, 0, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a1f0e081f1f083f083f0e0d1727082f27093f0e08272709272f091f0e080d090b27171708090c,
    0x011f170837082f0c2f0e272708271f0908091f1f091f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4333 : Checked
    (route true [8, 2, 13, 4, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17090f17080a0c08171f08270a171708270a0c1f2f08370a171f080e1717081f0a1f0e0c080d0b,
    0x011f170a1717081f0a08371f0a1f1f08270a080d270f0a27170a0c2f17090f17080a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4346 : Checked
    (route true [6, 11, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081f081f17081f0b091f0e1f1717080b1f170f080b091f0e0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4350 : Checked
    (route true [2, 13, 4, 12, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27170a1f170a080d0f0f0a3f170a080f0f081f0a171f083f0a080d0b0f0f083f0a0f0f08270a0b09,
    0x012717091f170908]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4504 : Checked
    (route true [8, 0, 4, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1709370b171f09171f080f0f0a093f172709090e2f0f17090a0d0b0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4738 : Checked
    (route true [8, 2, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2708270a2f1f0a0e1f1f09370a2f1f0a0e08271f092f0a2f1f0a0e1f27092f0a271f080e080d0b,
    0x01371f0a271f0a082f1f0a0e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5237 : Checked
    (route true [2, 0, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5539 : Checked
    (route true [12, 3, 0, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080b171f090f0f08170a0f0f08170a17080c0b0d1f0f0809170f090e1708270f080f09170e0a0c,
    0x010f17090f091f0e270f080a17082f171709]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5588 : Checked
    (route true [1, 9, 11, 7, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f0817170a170908]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5723 : Checked
    (route true [12, 0, 8, 10, 9, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a27170f080a0e0f0f080f1708090f0f080f0f08090f0f080f0f08090b0a0f0f08171f080a0e0c,
    0x010f0f0817091f0f0f08080f0f08]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5840 : Checked
    (route true [13, 5, 4, 3, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f0f090a0f1709270f0f08091717090a0c0b0f0f080f0a2f1709270a0f0f080f090f0a0b0c090a,
    0x170f080f0f080f0f090a0e0c2f0b0f17080f0f0f080a0f0f080f0f080a080c170f090b09170f1709,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5867 : Checked
    (route true [4, 5, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01273f0b372708170e270c1f2f082f0e1f1708170e1f0c080b0927271f1f080b090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6094 : Checked
    (route true [5, 10, 8, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0b0e1f170f081f0b09170b2f270a270b1f0f083f0b080a1f0f08170b1f17081f170f080b090a0e0c,
    0x01371f08170f0817080a2f0b2f270a2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6107 : Checked
    (route true [3, 11, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6195 : Checked
    (route true [1, 5, 3, 9, 7, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f27092f27090b171709270b0a1f27091f1f09093f2727091f1f08090e0b1f1f092727080b0a080c,
    0x012f170b1f2f0b171f0809271f0b1f090b0e3f1f0b0a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6444 : Checked
    (route true [11, 13, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f082717080f0f081f0a091717080b0e17170f0a170b270f0a080e0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6449 : Checked
    (route true [5, 7, 9, 11, 6, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a1727090e09272f270a09270e1f1f082f0a2f171f08091f27090a0c271708370a1f1f0a0c0e090b,
    0x011f1f0a271f081f1708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6636 : Checked
    (route true [11, 1, 3, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f2f080d1f0b2f170a2f0b0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
