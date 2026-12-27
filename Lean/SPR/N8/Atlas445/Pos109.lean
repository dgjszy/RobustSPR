import SPR.N8.Atlas445.Pos103

/-!
# Kernel checks of 807 closed cells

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
theorem tilePos0061 : Checked
    (route true [9, 4, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0151 : Checked
    (route true [7, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0715 : Checked
    (route true [1, 10, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117170817092f0b372f0b0a3f17091727081f090b1f2f082709371f0b2f090b0d371f2f080b0a08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0856 : Checked
    (route true [3, 0, 4, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x092f27080b1f1f0a1708270f082f0a090e2f2f091727091f080e0d3f0c2f0f08170a1f0c270d0a09,
    0x0137372f0b092f271708090e172f080d1f37091f0d0a270c1f270827]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1036 : Checked
    (route true [0, 3, 1, 2, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1205 : Checked
    (route true [8, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos2188 : Checked
    (route true [11, 12, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170b081f270f090a2f0f1f08170b3f09080c0d0e170908171f270f1708270a0c17090e080f090a0b,
    0x080f0a17090f0f081f0a0f0f08090c0e0d080f17080937170f270817090e0817090a171f172f0f09,
    0x011f0f092f0f090f0f1708082f090e0f0f08170b0f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2230 : Checked
    (route true [4, 2, 6, 12, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371717080b0f0f080f17080b0f1708271f090b0e170f082f170a0b272f1f081f080b0e0809]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2298 : Checked
    (route true [9, 10, 4, 12, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f273f09080f17081f0909]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2311 : Checked
    (route true [2, 4, 10, 1, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f170f0e08170f0f08080b0f0927270817090d17270e170f2f09090d08]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos2379 : Checked
    (route true [10, 0, 9, 1, 4, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f090b090d1f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b0d081f0a091f0a090c,
    0x0f0f0f09090f0f0f09090c0d0f0f0f0f09090f0f0f09090c0d0b170a0908270a090d1f170f0f0f0f,
    0x010f2f081717090f170f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b0d170a090d0f0f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2539 : Checked
    (route true [2, 13, 11, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f081f170a0b2f1f0a1f2708270a0b0827270b09]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos2591 : Checked
    (route true [3, 1, 7, 13, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f2f080e170f17080b0f1f08091f27080e0a171709272f09082f0e171f080f1f0809270e0a0c0d,
    0x0817090f27080e0a171708271f0908171f080e0f1f081f09171f080e0a0c27272f08081f0f17080b,
    0x010f2f082709170f090e0f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2682 : Checked
    (route true [13, 11, 7, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0b0f1708170e0f17080a172f080f17080a271f0a0f1f080a171f081f0a0e0c0b0d170f0a09080a,
    0x0a080f1f0a09172f270e0827090b17370b270f090a17090f1708170a0f0f0a0f0f081f0e1f0f090a,
    0x010f1708272f1709]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2993 : Checked
    (route true [10, 6, 2, 4, 7, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f270808171f08090a0c27270a09082f1717080a27091f2f0a171f081f27080a0c17170809080d,
    0x01272f0a2f091f091f37082f1f2708080a1f2f083f09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3087 : Checked
    (route true [0, 2, 11, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0f080e1f0f080a37270a1f170a1f2f092f0f080a0c0e0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3750 : Checked
    (route true [8, 7, 3, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3945 : Checked
    (route true [8, 11, 3, 7, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4004 : Checked
    (route true [11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080937080d170a370d170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a0f2f090d0b,
    0x01170f17172f0d172f0d0c0d170a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4207 : Checked
    (route true [7, 9, 11, 13, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727092f270a0d2f1727080a0b271f2f0d1727092f1f080a0c0d171f1f080d0b09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4385 : Checked
    (route true [9, 13, 5, 4, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f08271f2f090a092f3f2708090b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4389 : Checked
    (route true [10, 2, 13, 5, 11, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01373f0a1f0f081f0f080a0c3f0e27270a081f1f08170f080a2f1f0a0809]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4911 : Checked
    (route true [9, 6, 4, 5, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f3f09270e0c0a1f0d373f1f092f080a2f1f2f17090a0c2f080b3f0d09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4916 : Checked
    (route true [3, 5, 7, 1, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f27081f2f080b0c080f1f0809172708270a17090a1f1f082f2f08080f0f08091f0e371f080a0e0c,
    0x011727081f0a171f08170a0e1f1f0a1f2708]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4918 : Checked
    (route true [12, 7, 1, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f170a0f0f080a0f0f080f17082f0a0817090f0f080f0f080b0a1f1f0f08081f09170f080a0e0c0b,
    0x010f0f080f0a0f0f080f0a0f0f080e1f090f0f080f0e0a0c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4985 : Checked
    (route true [13, 7, 5, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f17082f17090b0c1f2f17080b0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5107 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5250 : Checked
    (route true [3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d27080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a093f080d170a3f270d2f080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5379 : Checked
    (route true [3, 9, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09170f17080827091f0b2f27270808172f0809172f080b1f172708090e0d0c081717270817090809,
    0x012f3f0e2f17]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5402 : Checked
    (route true [2, 5, 4, 10, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1708270c2f27081f080927270827081f27081f0a0c3f2f0a2708090b0d2f270a2f270a2f090b08,
    0x011f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5419 : Checked
    (route true [11, 8, 10, 0, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f27081709271f090d0a]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5584 : Checked
    (route true [5, 8, 11, 9, 0, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080f0e081717091f0f0e1f0f0e090b0f0f0e080c0f0f08270f090b17081f1f090f080c0a0e0b,
    0x0e0f0f09170f080f0f081717080b090e0c1f1f0f080b17080a0f0f0817090f0f08170a0f0f0a090b,
    0x012f0f170809270f080a27371f08090f17090a0e17170f0f080b0f0f0808]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5762 : Checked
    (route true [12, 1, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f0a0f0f090f0f090a0b080e0c1f1f0a1f1f0a082f090f0f09270a0f0f092f0a082f1708090c0a,
    0x010f0f0a0f0f0f090a0f0f0a1f090b0e0f0f0a0f0f0a0b170f09170f090a0f370a0f0f0a090b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5984 : Checked
    (route true [12, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x091f27271f2f080c0e0827273f090e270b171f1f080e170b1f2f1f17080c0e370b0d080a0c08170b,
    0x01272737090c2727170b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6150 : Checked
    (route true [5, 7, 3, 1, 11, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f09271f0b1f0a09172f27080908172717080927080c1f27090a1f0e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6526 : Checked
    (route true [0, 11, 13, 1, 2, 5, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09272f2f17080a172f090c090e0b270d1f27081f0e27271f08370a092f3f2f0a2f0e090e0b2f0d0a,
    0x0117170a270e27271f1f080a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
