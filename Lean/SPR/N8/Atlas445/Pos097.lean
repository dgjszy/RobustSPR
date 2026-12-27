import SPR.N8.Atlas445.Pos091

/-!
# Kernel checks of 800 closed cells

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
theorem tilePos0023 : Checked
    (route true [9, 4, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0074 : Checked
    (route true [12, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0329 : Checked
    (route true [11, 13, 12, 7, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17090b1f1708170e2f090d0f0f081f0e1f090a0e0c080f1708090f2f1f0f0f080e0c27090817090b,
    0x1f1f08082f090e1f1f1f2f080e082f090d172727080e0a172f0f0b080f09170b2f0a1f2708171708,
    0x012f17090f170817]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0954 : Checked
    (route true [0, 8, 9, 3, 6, 4, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x27370b37090a1f1708370a1717081f0a090c1f1f08272f080b2f2f0b09271f081f090a3737090c0d,
    0x012737082f271f09080b2f370b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0969 : Checked
    (route true [0, 4, 3, 7, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0990 : Checked
    (route true [10, 0, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0a0f0f08090c1f0f080a0b372709170a1f2f27092f080c1f0f080f08092f0f080a0b0d0c,
    0x01271f081f0f080f0a0f0f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1519 : Checked
    (route true [1, 9, 3, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727170b08]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos1665 : Checked
    (route true [5, 6, 3, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e081f17082f0c172f170c0f0f09080e090b37170f090e170f090827170f0817090f080e0b0a0c,
    0x2717090a170f170f080e0c0f0a092f0f080b270f081f0e270f0f080e0927170e171f0e090d0f0f08,
    0x011f170f08170b1f0f081f0c0d0e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1680 : Checked
    (route true [13, 0, 8, 3, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f0f0b170a0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1868 : Checked
    (route true [3, 7, 5, 2, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2102 : Checked
    (route true [5, 0, 10, 1, 13, 11, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f17081f0a0f1f08170f08170e080b091f1f0f08270e090e37170f08271f0f08080b270e090c0a,
    0x010f1f171f3f0b0a08090f37370b090e172f1f1f0808270e090c1f1f]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos2392 : Checked
    (route true [3, 0, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09270b170c0f0f090a0f09170f090e0d0f0f08271f0a0d0f0e0f090b0f080f0f0f0f080808090c,
    0x0f092f1f0a0f0a0e0c0d0f0f0827270a0d0f0e0f090b17080f0f0f0f08080809170f090f0a0f0e17,
    0x01170f0e0f0a0f0e171f0a1f0b270f080a0f09170f090f0a0e17270a270b270f0a0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2471 : Checked
    (route true [1, 7, 13, 11, 9, 0, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08170a270e3f1f08270a1f0e2f0f0f08081f0c17092f0e170f080f0e0a0d0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2577 : Checked
    (route true [3, 0, 9, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27271f0a090e2f2f0a37082f1f0a27080a37370a0e0c1f1f0a2f082717082717080a271f080e0c0d,
    0x011f17081f17080a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2910 : Checked
    (route true [11, 7, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a27170a08170f0a171f081f0a082f170917170a080d0b2f1f0a09272f0b370a27090a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2941 : Checked
    (route true [2, 4, 13, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270f080f0a270b270f0b090e]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2982 : Checked
    (route true [3, 7, 9, 4, 6, 12, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c2f1708270a0e0f1f08170a0f0f081f090f0f090a0c0f0f0817090f0f080a1f27082f0a0c0e090d,
    0x2f090f0f080a170f08170a0e0f1708170a1f17090f17080a0e091f170f080b170f080a1f0f081f0a,
    0x010f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3446 : Checked
    (route true [5, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f092f082f0d0f3f092f082f0d0c173f1f08170a2f0d09173f1f08170a2f0d090c0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3609 : Checked
    (route true [0, 6, 11, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01373709]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3751 : Checked
    (route true [0, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3785 : Checked
    (route true [0, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0a270a09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3804 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0d2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3853 : Checked
    (route true [10, 7, 2, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0937271f1f09270f2f0917080909371709080d0f270917170f2f09092f0a0d27081f08090c0d0e0d,
    0x010f17091717]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4055 : Checked
    (route true [10, 4, 9, 1, 7, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17172f0d0d170a2708170a1f0d170f2f0908170d0f0a0f0a0809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4104 : Checked
    (route true [5, 0, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a271f092717080a0c172f090e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4327 : Checked
    (route true [1, 3, 9, 13, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717270a270f1f080a1f1f090e0c08272f0a2f370a1f1f081f27080a2727080e0c080d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4343 : Checked
    (route true [8, 2, 13, 4, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f08270a08170f0a270b170f081f0a271f0a0c08271f0a270b1717081f0a1f27090c270e080d0b,
    0x011f1f091f17080a2717080e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5142 : Checked
    (route true [4, 3, 9, 1, 7, 11, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f170f3f2f08090f3f2f08090c3f2f083f2f080c0b0d0f08170a092f080d170a3f270d2f080d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5183 : Checked
    (route true [11, 3, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08090d170a2f083f0d0c17172f0d2f08172f0d2f080c0d170a0f082f0d0b173f0d0a092f2f0808,
    0x011f170f3f173f2f0b0d0c170a0f08090d170a0f083f0d170f173f370b0d170a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5189 : Checked
    (route true [11, 10, 9, 1, 7, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f08090c0f3f170a2708090f3f170a2708090c0b0d0f08170a090d0f08170a3f2f082f0d2f080d,
    0x01170f170f0f0f09170a2f08090f0f0f0917]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5293 : Checked
    (route true [8, 7, 10, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5601 : Checked
    (route true [13, 12, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f0a0f0f080f0f080a0b090e1f1f170a090c370f0f090f0f080a0f0f09080f271708090c0e0a,
    0x010f0f090f17]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5609 : Checked
    (route true [11, 6, 5, 3, 8, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f0f080f0a090f0f080f17080e1f0f0f08170a0e090b170f08170e0f0f081f0a0f0f090e0b080a,
    0x010f27080f1f0e0f17081f170b0e081f0f0f08170f080e080b091f27]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6157 : Checked
    (route true [9, 0, 11, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0c0e0d3f1f1f092f0b37082f0a171f091f1f090b2f1f080a27270b080c2f1f170b092f0a0d0e0b,
    0x012f17081f0b1f080f1709171f090b27083f0a2f1f27091f0a090c0e27171f09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6573 : Checked
    (route true [6, 11, 5, 3, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1708271f08090f1f09083f0b373f09370b0f17092727080b080a]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos6678 : Checked
    (route true [12, 7, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08170b0f0f0a171f0a0f0f0a0a09171f080b0c2f0f0b1f2f1f0a080f0f08170a0a1727080b0c090b,
    0x0a0c0f0f080f0a0f1708170f090b0f0f080f0f0a0b0f0f0a0908170f0a2f171f080b0e0a0c091717,
    0x01170f0f080b0f0f080a1f27270f0a0b09170f0f0f080b09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6874 : Checked
    (route true [13, 5, 10, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01170f08170f0f080a0f0f08080a171f082f0b1f170f08171708170f0a0b0e090a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
