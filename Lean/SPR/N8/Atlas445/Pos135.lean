import SPR.N8.Atlas445.Pos129

/-!
# Kernel checks of 748 closed cells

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
theorem tilePos0004 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0144 : Checked
    (route true [2, 5, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0616 : Checked
    (route true [4, 13, 3, 5, 9, 8, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1708271f2f080b171f090809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0802 : Checked
    (route true [11, 3, 9, 8, 11, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01270f0a2709]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos1089 : Checked
    (route true [8, 9, 7, 6, 7, 11, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b0f170f090b0a0f0f0a0f0f0a0a090f17080f0f0a0b0f170a09170f0f0a0b0f0f0a090a080c0d0b,
    0x0f170a0a0f0f08270f090a090f0f0f080b171708091f170a0f0f09090a080c0f0f080f0a1f172f08,
    0x010f1f0f0a1f170f0a0b083f0f0f080f09270a0b0d0c0f0f0a0f0f0b]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1324 : Checked
    (route true [1, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727171f082f0c0e08]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1428 : Checked
    (route true [3, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0d0817371f090809171708272709090e1727081f1f27090809271f080e0c0d08172f1f091f090809,
    0x012f17091f17091f090f1708170e2f090e271f2f093f09081f27090e0c2f370f0b1f27091f0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1577 : Checked
    (route true [11, 12, 0, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271708080e09370b2f170b27080a27271f08170e092f1f1f08080b2f1f081708272f0827080b0a0e,
    0x01372727]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1867 : Checked
    (route true [0, 5, 2, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2709271f080a270b2709271717080d1f09272f081f0908271f081f1f08080a1f27080b1f1708090c,
    0x012f2708]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1970 : Checked
    (route true [9, 11, 0, 12, 8, 2, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f0c1f2f08370e2f0c08272f082717080e0d2f27093f2f27090e083f272709080d092f2f2f09080b,
    0x011f2f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1978 : Checked
    (route true [2, 11, 5, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e082f272f080e272f082f2f090e080d271f27083f2709080e092f2f1f2f082f0c2f0b3f09080e0b,
    0x01271709270b1f1f082f0b1f2709171f080a2f0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2358 : Checked
    (route true [10, 4, 8, 12, 7, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f091f0a270f080f0a08272f0817092f0e1f0f082f0a1f0e170c0f09170e081f0f0827081f0e0a0d,
    0x01171708]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2549 : Checked
    (route true [1, 7, 13, 9, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0e0c0b271708170a170f080f0a170e0c0f0f080f0e2f092727080f090f0f080e2f1f080a0c0b0d,
    0x013727081f0a2727081f0a170f080f0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2729 : Checked
    (route true [5, 10, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a2f1f1708270a0e0c271f27081f0f08170e27270f08080d0b091727090f080a1f17081f0a0c0e,
    0x01271708270e1717081f1f0f08080b091f0f081f090f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2811 : Checked
    (route true [0, 11, 6, 5, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x2f080d0b270f081f0c270e271708170e0d3f1f0f080c17082f0f08170c0e1717081f0e27080d0b0a,
    0x011f2f0827081f0f080e1f27091f0e0d171f081f083f0f08170c0e271f0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2897 : Checked
    (route true [2, 4, 7, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f08170a17171f0f090e080f17080a0c171f1f2f2f0b0e0c083f0a0b17170809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3197 : Checked
    (route true [12, 3, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3315 : Checked
    (route true [12, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3673 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4279 : Checked
    (route true [8, 5, 7, 2, 11, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0817171f08092f0c0a1f2f090f173f091f1f08080d0a171f1f08092f173f09080a0c0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4297 : Checked
    (route true [9, 13, 5, 7, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090827270927170808271f1f08080b092f2f0b1f0e3f082f1f0a2f083f2f2708080b090d1f3f090c,
    0x011f27092f0b1f2f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4421 : Checked
    (route true [1, 5, 10, 7, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08270a0a1f170a170f09090f0f092f0a0f0f0a09081717090f0f0809170f0a170f0909080a0c,
    0x010f0f081f0b1709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4806 : Checked
    (route true [7, 2, 11, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717091717090a272f0a270b0b1f0f0a172f080b09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4941 : Checked
    (route true [9, 5, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a2f371f2709272f1f080a090e270d0a1717270a0a2f2f2717080a2f2f17080a0b1f0d0a090e0c,
    0x0117171f1f08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4961 : Checked
    (route true [10, 5, 7, 9, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08093f27081f08172f17270d172f0d0b17270d172f0d0b0c172f0d172f0d0b0a092f080d2f08090c,
    0x012f1f081f082f17172f0d172f0d0b17270d172f0d0b0a0d092f0827]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5012 : Checked
    (route true [3, 9, 1, 7, 3, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f17370d170a092f080f17370d170a2f08090c2f080d170a2f0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5036 : Checked
    (route true [8, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5174 : Checked
    (route true [11, 3, 9, 1, 7, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f09170a2f08090f0f0f09170a2f08090c37080b0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f3f170a092f080f0f0f09170a092f080c2f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5342 : Checked
    (route true [0, 10, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f0f270f0a0d0f2f0d0f0a0c082f0f2f0d080b170a091f0a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5888 : Checked
    (route true [7, 9, 11, 12, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f2f08172f0a092f0d170b08170b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5956 : Checked
    (route true [13, 4, 12, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x370e3f0b092f170e2f0b170f08170b370e0c1f17081f0b370e27370b270e0c0d080a17173f0e080b,
    0x01372f3f0e171f080f0b3f370c2f0e0d0809272f0b270b1f2709]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6036 : Checked
    (route true [0, 3, 1, 9, 11, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a17170b371727080b091f2f0b0a0e271f08370b370a1f1f0b1f17082f1f0b0b09273f0b0a0e0d0c,
    0x01171708270b1f0f080a1f17082f0b2717080a0d1f1708370b2f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6098 : Checked
    (route true [7, 10, 1, 9, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0137172708092f0f1708091727080e270f1709081f0b370f0f08090e0d0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6208 : Checked
    (route true [2, 12, 1, 3, 0, 11, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f271f08091f1f2708090c2f2f1f0c090e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6239 : Checked
    (route true [8, 10, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01371f0a3f0c1f0a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6869 : Checked
    (route true [12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f090f0f090b080a0f0f080f0f09090f27080b0f0f090f0f09090f1709270f1708090b080a0c09,
    0x010f0f0f080a1f0b170f0f080a2f0b0c0f0f081709170b0f0f08170b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
