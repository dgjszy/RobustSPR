import SPR.N8.Atlas445.Pos139

/-!
# Kernel checks of 722 closed cells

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
theorem tilePos0016 : Checked
    (route true [12, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0161 : Checked
    (route true [2, 11, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0478 : Checked
    (route true [7, 1, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727081f093727090e370b37270a2f0b0a]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos1024 : Checked
    (route true [7, 3, 11, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x17090b0e0c0d37170a2f09090f0f08170a1f0f09270a17170b170a2f2717090b0e0d0c271708090a,
    0x0a170f080f0f08090e0c17170b1717080a0f0f08270a0e172f0b0f0f08091f1f081f090a1f170827,
    0x010f0f080f0f080a1f170a0e0f0f08170917270b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1415 : Checked
    (route true [12, 7, 1, 3, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f08080f17080b17090a0f0f08270b0f090e170f0817091f0f08170f080b1f090a27170b0e0c,
    0x010f1f081709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1842 : Checked
    (route true [3, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01273f091f172f080d2f2f2f272f0808091f0b0e080c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1941 : Checked
    (route true [1, 10, 2, 13, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137170b1f1f0b2f09372f0b270e0c08171f081f0b37270b2f370b0c080d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1964 : Checked
    (route true [12, 10, 7, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727093f093f372f0927270909082f0b0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2034 : Checked
    (route true [7, 8, 2, 13, 11, 12, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2096 : Checked
    (route true [0, 10, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0808090b171717090b0f080e1f1727090b17081f0f080e0c2717090f0e2f08270f080f0e0c0a0d,
    0x0f0f17080b09170f17090b0e1f0f1f090b270e0c0f1f092f0c1f0e0a1f17080f08171708270f0917,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2398 : Checked
    (route true [7, 3, 8, 4, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f27080a1f0927170937272f080817090a1f17092f17090a0c0d272f081f2f08090e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2924 : Checked
    (route true [6, 1, 5, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08082f3f080b3727270808171f08090a1f37093f1f1f08090b1f27093f37090b0a0c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2969 : Checked
    (route true [5, 3, 7, 9, 4, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f0a092f0c370e271f081f1f080a171f092f27080a0c2727081f1f080a271f080c0e09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3076 : Checked
    (route true [9, 1, 4, 13, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f2f0837080e270d0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3335 : Checked
    (route true [8, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f2f090a2708]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3348 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d170a093f080f3f2f08170a0937080b0c0d170a090f3709080d170a1f3f270d2f08090d,
    0x01170f170f173f0d170a093f080f172f0d170a093708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3540 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3638 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d2f08170a093f080f3f2f080937080b0c0d170a093f2f0a080d170a173f270d2f08090d,
    0x01170f170f172f0d2f08170a093f080f3f2f08093708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4216 : Checked
    (route true [2, 13, 11, 5, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09172f091f2f080a0b37270a2f270a1f27091f27080a0c0b091f1f08270a1f1f082f270a0b090d08,
    0x011f2f08270a27170a1f1f09171f090a0b091727082f2f270a0b2f0c090d1727]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4231 : Checked
    (route true [1, 5, 7, 5, 9, 11, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b2f082f27092f0b2f080a1f37092727090b2f270908172f2708093f080a0c27270a2f08170b0b,
    0x012f1f08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4364 : Checked
    (route true [7, 1, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271709371f2f082f0e170b0d2f090c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4366 : Checked
    (route true [12, 4, 0, 8, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09082727092f1717090a1f2f090c080d091f1f1f1f08080d1f173f1f09080d090b271f2708090e,
    0x011f27091f3709170e082727]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4566 : Checked
    (route true [12, 10, 1, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f270a0a172f09171f090a0c0e1f17083f0a271f091f1f090a0c2f1f08271f080a37270a0c0e08,
    0x01272708271f080a1f1f0827091f170827090a0c2f2f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4702 : Checked
    (route true [5, 3, 8, 2, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a371f0b2f0a1f1f092f0a0c0e37270b2f09170a1f1f08171f08091f1f080a2727082f0a0c0e08,
    0x0127170b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4729 : Checked
    (route true [3, 8, 2, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a27170b0f1f080a0e171f0b2f091f0a370f17080b0f17080a0f0f081727080b1f17090a0c0e080d,
    0x01371f0b0f17080a170f0b0f0a0f0f09170a0f0f090f0f080a0c0e080f17080f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4768 : Checked
    (route true [2, 4, 5, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170b170a2727092f0a1f2f082f2f0b08270a0b171f082f0b270a090e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5023 : Checked
    (route true [8, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5170 : Checked
    (route true [8, 7, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5245 : Checked
    (route true [2, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717172f0d0d2f0809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5457 : Checked
    (route true [7, 12, 4, 9, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a171f0817170a0f0f08090a1717082717270809171f091f0f0909080a0d0c0f1f0f090a090b,
    0x01170f09170f09171f082f0a0c0a0f0f0f0a0a090f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5991 : Checked
    (route true [3, 2, 4, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6051 : Checked
    (route true [8, 0, 9, 4, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x371f0b271f080c272f0b0a0e37270b2f1f0b0a3f270b2f270b0a271f083f0a0c0e0d2f2f0a270b0b,
    0x012f1f0b272f090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6371 : Checked
    (route true [9, 13, 4, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27090c2f17170a091f17080c0d2f0e2f270a1f0b0b09273f0b2f270a1f2f092f370a0d0b3f0e0908,
    0x01172f0927370d0b2f0e170f081f0a17]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6431 : Checked
    (route true [2, 4, 13, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1708272708371f0b092f0f0a2f090b27270837270b091f2f0927090b0d1f1f09170a2717080b080e,
    0x0127]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6460 : Checked
    (route true [7, 2, 4, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011717091f1f09091f1f092f0b0b2f2f1f0a091f27092f0b0b0d]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos6941 : Checked
    (route true [12, 9, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170f0f080a1f0f0f080a0c0e0d090b080f1f0a1717080f17090a090f1f0a1f1f08171f090a09080c,
    0x090b171f0a1727091f2f090a09171717080a170f0f080a170f0f080a0c1f0f0f080a170f0f080a0c,
    0x01171f0a3f0f17090a090f2f092f0f17090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
