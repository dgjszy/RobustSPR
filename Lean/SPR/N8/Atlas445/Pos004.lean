import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 824 closed cells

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
theorem tilePos0157 : Checked
    (route true [8, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0174 : Checked
    (route true [9, 5, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos0200 : Checked
    (route true [9, 11, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x0f0f0f090f0f090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f09090f0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0368 : Checked
    (route true [8, 7, 3, 11, 9, 13, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f270b090c271717080b170c0e2f2708270c1f0e0d372727080b2f1708170c0e3f1f0c1f0e0d0a,
    0x01272708270b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0426 : Checked
    (route true [7, 10, 13, 9, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0c1f2717080b1f0e0d1f270b270e0a371f2f080b27370b270e0c1f2f0b1f370b0c0d272f0b0a09,
    0x011f370b270e1f2f1f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0465 : Checked
    (route true [3, 11, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272f2f2f27090c0e2f0b270908]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0690 : Checked
    (route true [4, 5, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27170b171f083f0b1727083f0b2f0c0d08172f082f1f0b1f2f0b0a08091f27081f17170808090e0b,
    0x011f27082f1f08083f271f0808092f3f090e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1028 : Checked
    (route true [10, 11, 12, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f092f1f090c1f17090a170f09170a091f1f092f09370a08]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1069 : Checked
    (route true [7, 11, 12, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170a0b0f0f090f0f0f080a0b0d1f2f080f0f090f170a0c0b1717090f0f090f0f17080a0c0b0d0a09,
    0x090f0f090f0f090c0b0d171f080f0f090f0f0a0c0b1717091f17090f0f0f080a0c0b0d0a0f0f090f,
    0x010f0f09171f0a0b2f17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1547 : Checked
    (route true [11, 5, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270837091f0f08080b0a2717081717081708170f080b09270f090f0e0f0f08270d1f0e0b1f080a0e,
    0x013f271f0f08080f17080b091f17083f0a171f08090f0f08082f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1649 : Checked
    (route true [13, 3, 9, 8, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1966 : Checked
    (route true [1, 2, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f081f0a1f2f08170b270a171f08270b0c1f27082f0c0d2f0908]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2216 : Checked
    (route true [1, 4, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f0f080a0b0d1f0f081f170f08170a090b170f08170a1f170f08170e09170f0f08090a0b0d0e08,
    0x1717091f1f1f09080b2f1f0a271f091f17090a0b0d0e1f0f0a1717082f0a0b1717081f0a171f2f0b,
    0x011717091717090b1f170a271f0a0b0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2286 : Checked
    (route true [7, 8, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f083f09172f080e2f0b271f092f0b0c0f1709172f080f1708090a2f27090c2f0b2727092f0b0e0d,
    0x010f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2330 : Checked
    (route true [0, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f170f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2420 : Checked
    (route true [5, 3, 1, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a2f092708]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2540 : Checked
    (route true [0, 9, 13, 11, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172708370a1f3f08171f080a271f2708081f1f080a0e0c271f0a3f270a2f270a0e0c0d0b3f2f0a09,
    0x01171f081f0a1f2708270a171f081f0a0e0c171f08270a0d]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2822 : Checked
    (route true [13, 12, 10, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0e171f090a0f1f081f1f081708083f170f09080a092f1f1f2f091717080a090e0c]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3288 : Checked
    (route true [0, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f08270a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3449 : Checked
    (route true [11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a090f3f0908,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f080d170a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3452 : Checked
    (route true [12, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3717 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos3988 : Checked
    (route true [10, 9, 1, 4, 9, 10, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x0a0d090f0f170f0a0d090c270f0a080f0f170f0a0d090f0f170f0a0d090c270f0a080b0f0a090c08,
    0x0f0f170f0a0d090c270f0a080f0f170f0a0d090f0f170f0a0d090c270f0a080b0f0a090f0f0f170f,
    0x010f0f0f09270d0f0f091f0d0b0f0a090f0f0f09270d0f0f091f0d0b0f0a090c0f0f0f170f0a0d09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4264 : Checked
    (route true [6, 11, 12, 8, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273f1f0b092f17370b0a170827270a27271f080a0b171f0a08090a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4266 : Checked
    (route true [0, 2, 4, 5, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f370a091f0c172f2f27090e0d090d0f3f270c2f2f2f090e090d0b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4484 : Checked
    (route true [7, 4, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f171708090b2f171f08090a0f1709171f091f1709090b271f1f090b0a09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5114 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5244 : Checked
    (route true [0, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f2f27170a170a08090f2f2f170a170a08090c2f3f080f2f3708090c0b2f0a1f0a09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5327 : Checked
    (route true [4, 9, 1, 7, 10, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x17270d17370d27080b17270d0f172f0d0927080b0c0d170a2f0809170a2f0d0f3f170a091f0a080b,
    0x010f17171f0d0d092708170a170d0f27370b09170a080f17]) (n := 100)
  decide +kernel

/-- 63 leaves below the indicated path. -/
theorem tilePos5743 : Checked
    (route true [2, 4, 12, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f090a0d1727080f0f090a0f0f090f0f090a0e0f0f090f0f090a0f0f090f0f090a0e0d0b0908,
    0x0f090f0f090a0f0f090f0f090a0e0f17091717090a1717091f17090a0e0d0b0f0f090f17080a0f0f,
    0x080a172f080f0f090a0b0f1708270a0f0f090f0f090a0b090f0f090f17080a0f0f090f0f090a0d0f,
    0x01171f080f17]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6053 : Checked
    (route true [2, 11, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01371f1f270909170a09170b3f2f0908270b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6164 : Checked
    (route true [0, 12, 3, 1, 4, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f2717082f1f0a2f0e0b09370c370e271f170a091f08270e2f0c0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6252 : Checked
    (route true [13, 4, 13, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f0f0b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6472 : Checked
    (route true [11, 1, 12, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090b170f090f0f090b0f2f082f091717090b0d1f17090f27080a170f0a091f1f091f092f0b0b080a,
    0x012f1709172708091f1f091f0b170f0a09271f0b1f2708270b0e1f0f090f0f080a090d081f1f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6654 : Checked
    (route true [0, 10, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x091f1f170a0b09270e1f170f0a090a2f1708271f1708270a0b091f171f090b2f080a2f0f080e0d0c,
    0x01271727090b1717090a1727]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6673 : Checked
    (route true [12, 0, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270f0f08170a1f0b0c1f0f0f080a1717090f0f08170a093f0b1f0f091717080b17170b080a0c0e0b,
    0x0a17080f17090a0c0f0f080f0a2f0f090f0f08170a0b170f0f080b0817270f080b0f0f09080a0c0e,
    0x010f17090f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
