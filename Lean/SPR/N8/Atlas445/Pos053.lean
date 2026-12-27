import SPR.N8.Atlas445.Pos047

/-!
# Kernel checks of 818 closed cells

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
theorem tilePos0198 : Checked
    (route true [9, 4, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos0210 : Checked
    (route true [9, 4, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f0f090f0f0f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0217 : Checked
    (route true [12, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0238 : Checked
    (route true [8, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0839 : Checked
    (route true [4, 3, 7, 9, 8, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1727080b1727090a3f27081f1708270c0b2f2f1f080b0a09372f0b1f1f090a270f09170a09080d,
    0x010f0f09170f090a0f270a270f090908]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0915 : Checked
    (route true [1, 9, 3, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x271f0a2f0f080917170a0f0f0a090e2f1f0a1f0f080a170f0a091f0f081f0f080a1f170a090e0d0c,
    0x011f170a17170a0f0f08090d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1296 : Checked
    (route true [5, 10, 8, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a371f0b1f081f3f0927080a270c0e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1343 : Checked
    (route true [8, 11, 13, 5, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127172f08171f080e09272708170e0d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1493 : Checked
    (route true [2, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e17080f0f0b17092f0a170f090e37170b170a0f08170f0f0e0b0f080e0d0c172708090b0f0f0b08,
    0x011f170e270e1f0f080f0e0f0f091f09170e0c170f08090d27170f08]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1855 : Checked
    (route true [3, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f37172f171f272f08080d090d270b0c08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1935 : Checked
    (route true [8, 9, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f1727082f0908091f171f08090c1f1f081f1f1f09082f272f08080d091f1f080c0d1f2f090e08,
    0x013f27091f1f080e271f2f08]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1979 : Checked
    (route true [3, 9, 11, 5, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f270837092f0b0e08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2055 : Checked
    (route true [11, 5, 8, 0, 3, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09170f0e0f090a080f170f0e081f090b170f0f08082f0917170e17090b271f081f1f1f08080b0a0e,
    0x010f2f0827170f0e081f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2074 : Checked
    (route true [6, 11, 12, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f09170f090b0f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2349 : Checked
    (route true [13, 5, 4, 0, 8, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08081f271f080d272f08273f08270d27090a270b080c0f0f0a090f0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2605 : Checked
    (route true [3, 8, 7, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e272737081f1f080b09271f08272f08271f0908090a2717080e0c2f271f080a3f27081f0e0c0d,
    0x012727083727091f080a1f271f08170e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2874 : Checked
    (route true [13, 12, 10, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c371f0a171f09081727082709371f270809081f17091f0f090a272f2f0a0e080d0b172f090c0a09,
    0x0127270b171f09271f1f0a090b270c0a2f1f1f080927171f08090b170f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2894 : Checked
    (route true [5, 10, 8, 9, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f3f090a0c27170a3708270f080a2f1f092717082f0a0b2f1708370a08272717080b3f080a0c0e,
    0x011f0f082f0a273f2f1f0a09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3280 : Checked
    (route true [8, 7, 5, 6, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f27092f082f27092f080b2f27092708372f092f080b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3431 : Checked
    (route true [8, 7, 5, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3462 : Checked
    (route true [10, 11, 9, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f080937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f170a270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f17370d17]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4224 : Checked
    (route true [0, 9, 13, 11, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c171f091f27080a171f09370a0e1f2f081f27080a0c0d0b271f091f17090a272f0b2f270a0a0b09,
    0x01171f091727080a1f2708370a0d271709171f080a1717090f0f090a270f082f0a0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5042 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f3f170a092f082f080f172f0d170a2f08092f080b0c0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f3f170a092f082f080f172f0d170a2f08092f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5072 : Checked
    (route true [8, 7, 11, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5262 : Checked
    (route true [3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d27080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a0937080d170a3f270d27080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5333 : Checked
    (route true [2, 1, 7, 4, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5470 : Checked
    (route true [10, 6, 9, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f0a09271f080d0a08271f0817080d0c0f0f17080a171f2f0a0a17271717080a0a270d080c09,
    0x011f1f1708171708080a2f0d3f171708270b37090f0f081f0b17170809080a1f2f1f0827]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5494 : Checked
    (route true [13, 12, 4, 9, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f080f0f090a0e0d0c0a0f2f0a0f2f080f0f0a0f090a0f170827172f0a171f08090e0a0d0c0b,
    0x01170f09170f090f0f080f0f080a0f0f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5576 : Checked
    (route true [11, 5, 3, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0e171f0e0f0f08170f080f0f080e0c080f0f0f08080b091f272f0f17080b0a090e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5836 : Checked
    (route true [1, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082717082f17080f0f0a0f0f08080f090d0b0c0a0f0f0a170f08170f090f0e0f080c0b1717080a08,
    0x0f0f0a080b1f0f08090c171f080f0f270a080f0f090f0f080f0f080a170f0e0b080d17090c0b0f0f,
    0x01170f08271708170f09]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5844 : Checked
    (route true [5, 9, 4, 10, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a3f1f0b17170a170e0a0d170f0f080a0f0f080f090a090c0b0f0f0a1f17091f17090a0b080e,
    0x0f080f0f080a0b091f1f170a0b08272f17081f1708090c171f09170f08090a0f0f08170f090a2717,
    0x012f2f09270f080a0f1f091717090a0b27170a0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6099 : Checked
    (route true [8, 9, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f082f0e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6120 : Checked
    (route true [9, 10, 11, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1708172708171f080f0f080e0c0f0b170f081f08170b271717080f0f080e1f0b090c0809]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6176 : Checked
    (route true [11, 9, 7, 12, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0b0a0f0f0b1717080a09171717080b17170b0a17170b170f0a0a09082717080f0f081f0a0b0e,
    0x0117270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6413 : Checked
    (route true [8, 9, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6602 : Checked
    (route true [7, 11, 2, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f080a0b1f2f08172f091f27081f0a08371f2f08090c1f17170a091f1f0a0c0d0b1f2f1f0a0b0a09,
    0x0117170a271f0a1f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6758 : Checked
    (route true [0, 4, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x271708272709092f081f1f0a1f17080f0f08270a0b1f170a0e091f1f1f0a090c0d2f273709090a0b,
    0x011727091f0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
