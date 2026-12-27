import SPR.N8.Atlas445.Pos157

/-!
# Kernel checks of 786 closed cells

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
theorem tilePos0058 : Checked
    (route true [12, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0117 : Checked
    (route true [9, 11, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0390 : Checked
    (route true [1, 3, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f17081f170f0e0817091f0f09080c372f0e1f080a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0457 : Checked
    (route true [11, 12, 10, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127270b1f1f1f080c082f091f0a2f3f2f370b0c08171708093f0a0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0486 : Checked
    (route true [13, 2, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x271f0b17170b171f0b2f0c0e2f370b0d1f2f080a0837270b090b372f0937272f08081f2f08090b0c,
    0x01272f081f3f0b081f1f080a2f370b09]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0545 : Checked
    (route true [5, 11, 2, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f27170e0817090a2717081f1f0a0a0e082f090b0f1f0e170e170f0e270b17091f270a0e17080b08,
    0x01172f080f1f08270f0e170a0c1f09083717081f0e0e2f09271f1f1f27080c081f09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0881 : Checked
    (route true [12, 1, 3, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f0b171708091f17081f090c271f090e2f3f0b0a171708270a2f092f17090c2f17080e371f0c0a08,
    0x01170f08]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0933 : Checked
    (route true [0, 9, 8, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0d3f081f0f080a1f0e2f1f091f092f0e271708081f0a090b172709171f1f090b170a090f1f09080c,
    0x0127171709090f0f090a0f1f0f0809082f0e171f09270a270f081f0a0c172709170c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1280 : Checked
    (route true [10, 1, 9, 13, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27083f2f2f08080a2f0e1f27270809170e0c2f1f2f090a0d37172f091f0c0a1f0e270d08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1823 : Checked
    (route true [3, 7, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f080f09]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1946 : Checked
    (route true [6, 11, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137171f08093f171708090a1f0e272f2f09080b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2165 : Checked
    (route true [11, 3, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01270f0f0f08080a0f09170f0f091f0a0f091f0f080f0a0f0b0f090d0c0f08080f0b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3527 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a09372f0a080f173f370b3f370b0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3569 : Checked
    (route true [8, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3625 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17370d2f08170a093f080f172f0d2f080937080b0c0d170a093f2f0a080d170a173f270d2f08090d,
    0x01170f170f17370d2f08170a093f080f3f2f080937080b0f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3967 : Checked
    (route true [9, 8, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f09171f090f1709080b0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4043 : Checked
    (route true [4, 9, 1, 7, 10, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0d170a2f08092f080d170a370d170f17172f0d172f0d0c27080d170a0937080d170a3f0d0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4182 : Checked
    (route true [2, 4, 6, 5, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f08270a2717080b170e1f082f271f080d271f080b2f0e2727090809]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4263 : Checked
    (route true [4, 12, 8, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f090a17270a0c2f1727090a0d0b09080a17172f09092f171f091f2f0a0b092f1708082f0e0a0e,
    0x011f17273f0b0a091f2f08172f09370f1f090a0b091f3f0a2f17170a092f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4606 : Checked
    (route true [5, 3, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f0a1f0a1f2f270937092f1f08083f0d0e2727080a0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4710 : Checked
    (route true [0, 5, 3, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090809272f0b3f270b090a0c271f081f2f082f0e092f27081717082f0b090a271f08172f090a0c0e,
    0x011f270837091727080b1727082f092f0b0a271f08272f082727]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4782 : Checked
    (route true [3, 4, 0, 12, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f27171f090e171709090d08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4800 : Checked
    (route true [9, 11, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f081f1708080f0f080d0a171f2f080a09171708171708090b]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4879 : Checked
    (route true [9, 11, 0, 5, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717080f170809270d0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5227 : Checked
    (route true [13, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5371 : Checked
    (route true [1, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0f0f080f0f080a0f0f090f0f080a0e172f08170b1f2f080a1717081f0b1f27080a0e0d0c080b,
    0x010f0f081f0a170f090a270f0a1f170a17092f0f0a0a0c08271727081f0f0a0a0c17]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5464 : Checked
    (route true [5, 4, 10, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f1717090a1f1709082f0d0e1f170927270a17170a091f1709082f17080d0e0a2f2f0a08]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5562 : Checked
    (route true [12, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0808090c0b0f2708170f27080b0f090c090f0f0e080a1717170809170f0817091f0e0a17080e0c,
    0x0a090f0f091f3f0b0a0f080e0f0f081f080f0f080f0f0808171f080b09170f0917080f0f081f1f0f,
    0x010f0f080f0b0f0f0f08080f0f08]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos5673 : Checked
    (route true [1, 2, 11, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08080f0f08370a0f0f0a0f09170f0f080f090e0a0c0f0f0a0f0f080f091f2f0b0a0c1708080d0b,
    0x0f0a1727080a0c0f0f081f0a0f08080d0f0f0a0f0f090f0f08170a0a0c0f0f0a0f0f080f0f090a0c,
    0x010f0f080f0f080a1f1709080f0f0a0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5789 : Checked
    (route true [13, 9, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e170f17083f170b090e272f0f1f080b0f1708270909170f0f08090c0e0a0d172f081f1f09090b,
    0x010f1f080f0f0f08090f0f080f1f0809]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5989 : Checked
    (route true [2, 10, 11, 5, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x3f092f270e1f0b270d2f1f0e0c2f2f09272f080e272f09271f080e0c2f0b2f2f1f0e08270b0d0908,
    0x011f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6330 : Checked
    (route true [7, 2, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f2f0b1f1f091727080a091727091f1f092f0b090d3f2709272709270b0d0b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6543 : Checked
    (route true [4, 6, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f37272f17080a0b1f0d1708090a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6552 : Checked
    (route true [10, 7, 11, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f170a0f1f0a0f2f092f2f0a0827270a0c2f172f080a0f1f080c0d0a09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6584 : Checked
    (route true [10, 8, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08090a17270f0809171f0f08090a0e0c17171f090917172f08090a272f270a090e1f1f1f0a090c0d,
    0x0117171f09092f2f270a09082f171f090b0a17271708092f08271f0f08090a0e17172f090917172f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6764 : Checked
    (route true [9, 3, 0, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170a082f170f0a090e370f0f0a0b1f1f0927170a0b091f170827170a0b08271708270a2f080e0c0d,
    0x0a080f0f08170a0e0f0f0a0f0f081f0a091727090e2f170a080c170f08170a170f091f0a090f1709,
    0x010f0f091f0f080a0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
