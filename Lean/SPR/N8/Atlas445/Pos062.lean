import SPR.N8.Atlas445.Pos056

/-!
# Kernel checks of 743 closed cells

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
theorem tilePos0254 : Checked
    (route true [8, 9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0382 : Checked
    (route true [5, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b2f08372f080b1f371f080b0c2f1f17080b270c0d3f1727080b1f0909272f0b0a2f2f0b1f0a080e,
    0x011f2f37]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0539 : Checked
    (route true [13, 12, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f170f080b0f0a1f091f0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0593 : Checked
    (route true [9, 7, 11, 13, 3, 12, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e080b091f1717081f0e0927171f080e0b0f17081709371f090e2727170917270827090c080b090d,
    0x01171708270e1727080b171f082f091f371f1709]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0654 : Checked
    (route true [11, 8, 10, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080e090b0f0f08170a1717081f0a09172708170f0b170a091f0f081f0b17080e0b0d1f1f17090b0a,
    0x01170f08270a17081f1f08170f081f0f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0985 : Checked
    (route true [3, 4, 5, 3, 0, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080a170e0e2f1f0b270e2f090d2f2f0b2f091f1f090e1f1f080d080c1f17081f08092f1f0827080a,
    0x011f1f0b1f170808171708270b1f17080a271f091717]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1015 : Checked
    (route true [1, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x013f2f0f080d271f0f080b2f08271f0f080b1f270b2f080f090d2f0a0c0b1f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1075 : Checked
    (route true [2, 3, 8, 6, 4, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f0827270b08]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1096 : Checked
    (route true [9, 5, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1402 : Checked
    (route true [9, 1, 10, 11, 13, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27171708081f090a2727080b1f37092f27080b0c1f1f090e1f1f082f09271f080e0d1f0f091f0d08,
    0x011f2708]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1945 : Checked
    (route true [8, 10, 9, 13, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270e272f091f0b2f0e171f08270b1f0e0c081f2709170b2f0e272f09273f090a2f2f080c2f0e080d,
    0x0137]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2123 : Checked
    (route true [6, 4, 5, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e080f0f08093f27080a1f172708170f0f0808270e0c080f1708091727082f170f080c082f090a0b,
    0x010f1f08170f080f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2907 : Checked
    (route true [1, 9, 4, 7, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f0a372f1709080b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2930 : Checked
    (route true [6, 8, 12, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08370b1f1f080e09172f0927271f09090b2727170a0b080a2f1f17082f27080a090c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3172 : Checked
    (route true [10, 2, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27081f081f0a171f2f172f0d1f172f0d090b270c090f2f090a0d2f0817080d090f2f1708090c0e0d,
    0x011f1f092f1f091f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3303 : Checked
    (route true [2, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d171709270d0b1f080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3538 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3754 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a093f270a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3758 : Checked
    (route true [8, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3825 : Checked
    (route true [12, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3874 : Checked
    (route true [5, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f0927080f2f090f37090c2f080b2f0d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4003 : Checked
    (route true [4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0937080d170a370d170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c0d2f08]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos4486 : Checked
    (route true [9, 1, 0, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a27170a0f0f0a09170f09270a0f0f0a09080c270f09170f080a170f08170a170f0a090c0e0d0b,
    0x170f0909272f090e0c0d0f0f0a0f0f0a0f0f08090c0f0f0a1f17090f0f08090c0e170f0f080b0f0f,
    0x011f27081f09171f081f0a171709]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4580 : Checked
    (route true [10, 1, 0, 9, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27082f0b3737090a0c0e3f1f1f080a2f27081f17090a0c2f1f082f2f0a0a1f27091f2f090a0c0e0d,
    0x01171f08171f080a3f1f0b271f090a0c371f0b2f270a0a27]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4631 : Checked
    (route true [7, 2, 4, 7, 12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f1f090a1f0c2f272f080a272717090a270f17090a0c171f17080a0d0b09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4632 : Checked
    (route true [9, 4, 7, 12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f081f2708090a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4726 : Checked
    (route true [7, 9, 4, 7, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a2f0b371727080a093f0b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4752 : Checked
    (route true [7, 9, 4, 7, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a1f27091717090a0b171f081f0a1f17091727080a0b09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4925 : Checked
    (route true [0, 3, 1, 9, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a170f081f1f0b0a170e0f080e1717170809170f08270b3f091f080a2f371f090a27080e0d0c,
    0x012f27082f08271f081708170f082f0b3709]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5059 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d092f082f080f172f0d170a2f08092f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5389 : Checked
    (route true [13, 5, 4, 3, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f0b271f1f080a09081f2f2f1f0a37090e0d3f2f0a0b1f1f08370a271f0a0b272708270b09080a,
    0x011f1f2f0a2f1f08090d3727090b2f1f1f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5446 : Checked
    (route true [2, 3, 8, 0, 5, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a371709170f090a1717091f0a0e271f0a2f270a0937270f081f0a0b270e0e0d0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6291 : Checked
    (route true [8, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f171f272f0a0a0917080b270c170e270d]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6747 : Checked
    (route true [4, 5, 2, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27080a37170a0e370f1f092f0a091f0f082f0a0e0c2f2727080a0d2f170a2f27170a090c0a0b0908,
    0x0117170a1f170a2f1f170a091727090a0b091f371727080a170d0b27170a270a0f170917]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos6804 : Checked
    (route true [9, 3, 1, 0, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0e0f0f090f0f090a0f0f090f0f090a0f2708270a0908170f08170f080a0f0f080f0f080a090e0c0d,
    0x0f0a0f0f0a09082f1f08170f080a371f0a080e0c0f0f091f0a1f0f0a0f0f0a09081f17092f1f090b,
    0x011f17090f0f090f0f090a081f0f080f0f080a0e0f0f09270a0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6837 : Checked
    (route true [10, 1, 7, 2, 4, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01270f0f0809270e1f27090a271f0a0c1f0f08271708091f0f080c37170f08090a37270a0e0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
