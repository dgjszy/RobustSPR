import SPR.N8.Atlas445.Pos138

/-!
# Kernel checks of 751 closed cells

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
theorem tilePos0007 : Checked
    (route true [12, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0160 : Checked
    (route true [9, 4, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0670 : Checked
    (route true [8, 12, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f271709082717090b0e1f2f0b270b1f1708172f0827090b0e0c0d371f0927272f270c080e0b0a08,
    0x013f0f2708170b17170827093f0b0e171f081f0b373727090b0e0c17170b170b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0885 : Checked
    (route true [1, 10, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01271f092f092f0a271709170a081f170a3709270f080e2717080a271f09170a080d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1768 : Checked
    (route true [4, 2, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f27082f3f0b2f270a0e091f3f270e090d271708270a271f0a0e083f0c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1831 : Checked
    (route true [9, 5, 6, 4, 8, 10, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2727080e1f171f080a0f0f08170f080e271f0e0d081f1f0f08080b09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1898 : Checked
    (route true [0, 8, 2, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080927271f08081f1f2f0808090a0b173f090c271f080e171f1f08091f1f1f08090a170c170e0d,
    0x011f17082f3708091f1708272708090a1f1f08272727]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2028 : Checked
    (route true [7, 8, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2289 : Checked
    (route true [1, 2, 10, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f0f080a170b0f17080f09170b2f17092f0b0e17270a1f091f0b171f082f090f27080b0e0d0c08,
    0x01170f170817090c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2849 : Checked
    (route true [5, 3, 11, 1, 9, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f09272f1f09083f090a172f08172708090c3f1f1f090a1f0c371f0f090a270c0908]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2921 : Checked
    (route true [13, 12, 3, 0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f0a2f08372f090a271708370a3f271f080a0b2f2f0a082f1f092f170a0b272f09080a0c]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos2965 : Checked
    (route true [4, 13, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0809270f080a0c080d17170b2f0f17080908171f080a0b09170f08170b1f0a1717080f0b090a,
    0x08170f08170b1f0f1708090a0e0c0d0b170f0a0f0f08170a081f0f0f080b0f17080a0f0f080f0a2f,
    0x01170f081f0a172709170f08171f0b090c270f0f080b0a0e1f17080f0f081f0a1f0f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2966 : Checked
    (route true [11, 13, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1709170f080f0f080a1f17080b170f08170b080e170f080f0b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3314 : Checked
    (route true [8, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3340 : Checked
    (route true [4, 9, 1, 7, 3, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f27080b0c0d170a093f080d170a172f09270d2f080d170f173f0d2f08170a092f080d170a3f0d0b,
    0x01170f170f3f092f083f27080b0f3f092f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3531 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4063 : Checked
    (route true [11, 9, 1, 7, 11, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d0927080f17370d170a092f080b0c0d2f08170a170a2f0d090f173708170a091f0a080b,
    0x0d170a092f08170a1f0d0f0f0f2f09080f0a09170a080f170f172f0d0927080f17370d170a092f08,
    0x010f1717270d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4112 : Checked
    (route true [5, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09082f17080d2f2f1f080b170e2f1717080b090a1f2f2f270827080b091f1f2f092708090a0c2f0e,
    0x011f2f092f1f08091f1f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4125 : Checked
    (route true [2, 13, 11, 5, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c1f1f080d2f0e271f0a08372f0a2f1f0a083f27080d0b1f1f081f0a2f0d3f082717081f080b09,
    0x012f270a17270927]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4249 : Checked
    (route true [11, 12, 10, 8, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f170a2f270b0b09081f170a170f0a091f2f08171727080b090d1f3f091f2709170f0a090b080a,
    0x013f2f0a171f08370b09271f0a171f09271f090b090d171f0937270a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4602 : Checked
    (route true [1, 0, 9, 11, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f083f0a271f081f1f080a1f370a0d0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4656 : Checked
    (route true [3, 8, 2, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171709270a172708370a0e08171f081f0a171708270a0e2f2709171f080a1f1f082f0a270c0e080d,
    0x0127170a2f1f090e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4674 : Checked
    (route true [5, 10, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a2f27091717092727080a080b090f2f090c0e172709171f08270a1f1f092f0a090f17090c0e0a,
    0x0127270a172708171f08370a0b171f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4728 : Checked
    (route true [1, 2, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170a1f270b270a0817271f0b080f17080a0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4734 : Checked
    (route true [12, 10, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0f0f08170a0c0e0f1f08270a1717090f17080a0c1717090f0f080a1717090f0f080a0c0e08,
    0x011f0f090f0f080a0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5022 : Checked
    (route true [8, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5163 : Checked
    (route true [8, 7, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5218 : Checked
    (route true [0, 11, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08092f0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5364 : Checked
    (route true [5, 4, 7, 10, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a171f0a09271f09082f17080d2717170a0b2f083f2f0a09271f090d0a1727092f0a0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5907 : Checked
    (route true [8, 10, 4, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6012 : Checked
    (route true [0, 10, 1, 2, 12, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1708270b271717080b0a0e271f083f1f0b092f0b2717082f0b0a2f2f27081f1f080a170e090e0d0c,
    0x011717081f0a270b2717270909170f080a171f080b1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6087 : Checked
    (route true [13, 4, 5, 0, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0d08271f1f370e08370b090b27170a2f170a091f170f080b081f1709270b1f170827270b0c080b0a,
    0x010f0f083f0b1f170a1f270b0c090f1f090f2f090c170f0f080b1f170f080b0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6272 : Checked
    (route true [7, 4, 5, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b0b370a272f172709082f0d0c2f171f091f0b0c1f2f0b171f170b080c0d0b271f2f170a0c0b0a09,
    0x012f2f27]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6381 : Checked
    (route true [0, 5, 10, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f27372f0a0b09171f2f09091f080a272f1f0a090c3f0e]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6712 : Checked
    (route true [7, 1, 13, 4, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a09080a0c0f27171717080a0c0a171f0837172f0a091f171709091727090f170a090b080a0c0d0b,
    0x0a17170a373f0a08171f0a370f170a09080d0c0a0f0f0f080a1f0f1f080927170f0909171f0a1717,
    0x01171f090f0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6908 : Checked
    (route true [10, 1, 0, 2, 4, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f090f0f090a1717091f0f080a0e2727091717090a272f091717090a0e0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
