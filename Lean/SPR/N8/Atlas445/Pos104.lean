import SPR.N8.Atlas445.Pos098

/-!
# Kernel checks of 728 closed cells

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
theorem tilePos0038 : Checked
    (route true [8, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0043 : Checked
    (route true [2, 5, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0508 : Checked
    (route true [2, 7, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f08270a1f1f081f0b1f17082f0b2f0e0e2727082f090d0c2f170b0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0520 : Checked
    (route true [0, 9, 10, 8, 6, 12, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f080b270c1f27080a1f270b270a090c2737081f3f080b1f170b0a2f170b09273f0b1f2708090c0d,
    0x012f2f370b081f371f0b080b3f270b0a270f0a270b0917170817]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0522 : Checked
    (route true [13, 12, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f0f0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1109 : Checked
    (route true [8, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1461 : Checked
    (route true [4, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127272708270e1f2f081f0f08270d080b270c09]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos1545 : Checked
    (route true [2, 13, 4, 5, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x08270b27170b1f0e0c2f0f0f0e08091f0f08170e271f0a170e0c1717082f0e090d0f0f082f0e080b,
    0x170e2f0f08170e0c170f0e0f0f080f0e0c091727091f0c1f0e1717082f0e090d0f0f080f0e081717,
    0x01170f08170a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1667 : Checked
    (route true [13, 3, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117270f092f0d17090c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1756 : Checked
    (route true [7, 5, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f0f090c0a2f270f09170b0a172f0827090c0e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1786 : Checked
    (route true [2, 6, 5, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f081f0c0937270b2f082f27092f080c0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1820 : Checked
    (route true [12, 6, 4, 8, 10, 0, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f082708171f08090d271f0e081f17081f17082f1f0f080a0e0c1f1708271f081717080a0c090b0a,
    0x011f1f08171f081f170e081717080b092f17082f1f0a0e2f270e0927]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2873 : Checked
    (route true [6, 12, 10, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a091f270a272f081f27080a27270a0e090b271f0a2f2f270a091f1f0a0e0b082f17081f080c0a,
    0x011f1f1717080a3f0e171f083f081f17080e0b092f0c1f27]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3025 : Checked
    (route true [12, 10, 8, 2, 4, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708370a0c0e2f1709171f080a171f081f09372f0a0a0c272f0a2f17090a2f2f081f1f080a0c0e08,
    0x012f1f0a1f0f09171f080a0c171f082f0a1f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3049 : Checked
    (route true [5, 10, 1, 4, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f083f3f090c0a2f2f27091f1f080c0a0e2f2717081f1708270c0e0a08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3122 : Checked
    (route true [6, 0, 5, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0f080a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3274 : Checked
    (route true [6, 4, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f172f0d091f0a0927080c0b171f172f0d09270a092f27172f0d09090b2f081f0c0a0e2f08090d,
    0x0127272f1f08092f082f0a27271f172f0d09092f082f2717370d09093708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3468 : Checked
    (route true [0, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f2f37082f0a1f0a09090e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3624 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d3f270d0b1717092f0d3f270d0b0c27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3686 : Checked
    (route true [8, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3771 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3826 : Checked
    (route true [0, 5, 5, 3, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727091f170827170827090a0c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4079 : Checked
    (route true [5, 7, 3, 1, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270e1f2f09082f270a3f0827170a27080b09172f090c27270927082f1708091f17080c0a172f090e,
    0x012f1f0a2f2f0d0b]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos4180 : Checked
    (route true [1, 7, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a08170c090a0d2f27090f171f0a2f1f080809271f372f1f1f080b08170c0d090a0f1f090c0d0b,
    0x09090f1f09271f0a0917170a1717093f0a09080f27090c0a17170f2f090a092727170a0f1f091727,
    0x011f2727]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4289 : Checked
    (route true [0, 10, 1, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272708171708091f17080e17170827090a2f1708271f09091f17080c2f3f090a1717090e0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4300 : Checked
    (route true [12, 10, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f270909171f090c1f0f080e0a271708372f08091717080c270e170f081f170809270c170e0a08,
    0x013f2f1f080b170f08370a091727090c0f17090e2f1f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4974 : Checked
    (route true [3, 5, 9, 7, 1, 7, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372717172f0d172f0d0a0d09270809271f082f17172f0d172f0d0a0d092f08090c2f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5167 : Checked
    (route true [11, 3, 9, 1, 7, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f17370d170a2f08090f17370d170a2f08090c37080b0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f172f0d170a092f080f172f0d170a2f08090c37]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5187 : Checked
    (route true [11, 3, 9, 1, 7, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f170f3f1708090f3f1f08090c3f2f083f2f080c0b0d0f08170a090d0f08170a3f270d2f080d]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5240 : Checked
    (route true [4, 9, 10, 1, 9, 0, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0d0f0a090f0f270f0a0f0a0d090c0f0f1f0f0a0d0f0a090f0f1f0f0a0d0f0a090c0b081f0a09,
    0x010f0f0f270d0f0a090f0f0f08270d0f0a090c0f270f0a0f0a090f270f0a0f0a090c0b0f0f27]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5254 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f0d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5641 : Checked
    (route true [13, 5, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f080a171f090f0f080f0f080a1717080b1f0f08170f080b080e171f0f091f0b170f08080e0a0c,
    0x010f0f080f0f0809]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5750 : Checked
    (route true [0, 11, 2, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c170f090f0f080a170f080e2f1f08170f080a370e0c0d3737091f0e0a2f2f0817092717090a090b,
    0x011f1f092f0c2f170909170f081f0a272709]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5939 : Checked
    (route true [2, 13, 4, 12, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x170a270e2f1f09270a09172f09270a2717081f0e0d081717082f092f0b1f1f0b172f09270a0c080b,
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6285 : Checked
    (route true [4, 12, 7, 3, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0c0b370e091727271f080b09081f271f080b2f270a3f2f0b1f0e0b091f1f1f2f090b09080a270e,
    0x012f1f0827270a2f2708]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6770 : Checked
    (route true [2, 3, 8, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1708080c0f1709270a0f0f0a0817170a0e17170a1f1f081f17080a091f170a08170f08270a0e0c0d,
    0x010f0f091f0a171f0908270f080f0f090a171f090e2f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
