import SPR.N8.Atlas445.Pos156

/-!
# Kernel checks of 770 closed cells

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
theorem tilePos0037 : Checked
    (route true [7, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0116 : Checked
    (route true [2, 11, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0173 : Checked
    (route true [2, 5, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0291 : Checked
    (route true [4, 12, 9, 8, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01171f091f1717080b270d170c371f082f0e170c171f170b171709080b170c0a091717090e0b]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0321 : Checked
    (route true [12, 7, 11, 2, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f1f0a0c082f09271f0a170f17080b0c2f090a081f092f1f1708170f090a170e080f2708090e0b,
    0x1f0b1f0f17080b270f0e27170e0d0f0f080a17090c0817091f2708170f080c170e1f090e1f27171f,
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0832 : Checked
    (route true [11, 3, 7, 2, 7, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x270f08370b1f0f08270f080b0a172717172f0d0d090d37271717270d0d17270d0b0d090a0f08090d,
    0x011f0f3f090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0876 : Checked
    (route true [2, 8, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1727090c171f090d2717170a091f27091717090a08272f0b2f1f170a09080c271f3f0b081f0c0d0b,
    0x01171f092f0e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1677 : Checked
    (route true [1, 3, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1734 : Checked
    (route true [8, 9, 11, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x01171f081f0b372f0b0e171708270b2f17080e0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2528 : Checked
    (route true [6, 11, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f0f08092f0e170e370a1708]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3293 : Checked
    (route true [10, 5, 9, 12, 9, 7, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a093f080f170f172f0d092f080f172f0d092f080c172f0d172f0d0c2f080b0d170a3708090c,
    0x010f170f172f0d092f08172f0d27080b0f172f0d092f08172f0d2f080b0c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3496 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a09372f0a080f173f370b3f370b0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3519 : Checked
    (route true [8, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3892 : Checked
    (route true [2, 12, 9, 7, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4032 : Checked
    (route true [11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0d170a2f08092f080d170a370d170f17172f0d172f0d0c27080d170a0937080d170a3f0d0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4157 : Checked
    (route true [12, 0, 1, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0927270a171f0a093f37090d171f0a1f1f0908370e272f0a092f2f091f1708090d0b0a27370a0e0c,
    0x011f1709171f0a1717080927170f080a171708090b0a171708173f090a0e2f3f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4167 : Checked
    (route true [6, 12, 3, 1, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17081f0b1f081f1708270b091727090c272f091708270f082f0b091f0f080c0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4449 : Checked
    (route true [6, 5, 9, 3, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f081717090a27083f270f080a091f170a171709171f090a090f2709080c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4609 : Checked
    (route true [8, 6, 9, 4, 12, 3, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c083f1f1f080a1f270a080d272f0a3f1f0a1f1f081f0b1f1f080a0c082f170a271f0a080d0b,
    0x01273f0a371f0b0a1f171f08091f2f090a0c1f270a27170a0a27171708091f27]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4610 : Checked
    (route true [13, 9, 4, 12, 3, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f0a1f27080b]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4627 : Checked
    (route true [5, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f3709171708271f081f08090c2f0d3f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4978 : Checked
    (route true [12, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4997 : Checked
    (route true [2, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0927081f2f09270b0b2f08092f1f172f0d0927082f08092f1f2f0927082f0b2708090b0c0d,
    0x01172f1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5378 : Checked
    (route true [7, 10, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f080f0f080a0b0f0f08170a09171708270a171f08090a270f081f1f0909170e1717090a0e0d0c,
    0x012f0f0a17090f17080a1f0f0f080b1f09170f0a0a2f1709370a0e0f0f08170a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5407 : Checked
    (route true [2, 5, 4, 3, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717170b173f1f0c1717081f0c0b0d090d1f27272f270a090d0d17272f09270b0d0b08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5425 : Checked
    (route true [9, 12, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0827170a0a270b3f371f0a27090a2f0b1f1f081f170a37093f0b0a0e0d0c2f3f0e0908270b,
    0x011727370f0f080a1f0b0a0c1f091727]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5526 : Checked
    (route true [6, 11, 5, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f080f1708092f372709080f1f08090a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5561 : Checked
    (route true [11, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a090c0b170f17080f1f080b0c09170f08080a170f080f0f0809172f0f080b1f090a17080e,
    0x010f0f080f0f0b170f08170b08090f0f080f0f080f0f0a090c171717]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5949 : Checked
    (route true [11, 10, 8, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f0808092f1f082f080a370b2f1f170a270b090e27372f1f080809271f0827080a370b2717080e0d,
    0x01172f1f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6318 : Checked
    (route true [4, 13, 12, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f2f2f0a0b2f2f370a09370d0809173f270a273f0b2f0c08090a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6335 : Checked
    (route true [8, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f1727080b172f0b37271f0a2f0c0b080a2f270e0c09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6426 : Checked
    (route true [5, 0, 9, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f2f1f0a09271f0a0c0e271f0a2737092f170b0a0c2717082717080a37271f082f270a0a090c0e0b,
    0x013f2f0a27271f080927370b0a0c]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6456 : Checked
    (route true [11, 6, 12, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08170a2f270e1717090a0b08270f080f0f0a090f27091f0e0f0f08170a090b0f17091f0f0a0b080a,
    0x0a0f0f08170a090b1f170a1f0f090f0f080a0937170a0f2f090e27170a171708270a0e090b0d170f,
    0x010f0f0a170f0a090f27093f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6503 : Checked
    (route true [9, 11, 13, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f171f1f17082f0b0e0a09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6544 : Checked
    (route true [1, 11, 6, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f080a092f0e0c0b2f2f2f17080a0b0817270a2f1f2f0f080a0917270f080a0c0b270e2f080d0a,
    0x01270f081f17080b17082f1f170a09170e271f081f2f0a09270f1f090a08270f080e171f0a2f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6855 : Checked
    (route true [8, 9, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012f171f0f08092717080b0a27270f082f17080b0a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
