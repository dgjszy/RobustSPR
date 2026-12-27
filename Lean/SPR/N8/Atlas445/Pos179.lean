import SPR.N8.Atlas445.Pos173

/-!
# Kernel checks of 790 closed cells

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
theorem tilePos0222 : Checked
    (route true [12, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0459 : Checked
    (route true [2, 3, 4, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x172f081f0b27172709080e172f082f0c170f080e0c371727080c171f08170c0e0d081f2f2f0c0809,
    0x013f]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos0605 : Checked
    (route true [7, 9, 1, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081f093f2727081f0a1717080b08171708090c1f170f080817090f1f0817090b170f081f090c0e0d,
    0x0f08270b0827090c1f171f0a082709170f0817090c0e270f1f08270f0f0b081f090e170f170e0c0b,
    0x011f1f1f1f080e170f0f080c0b0817092717]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0620 : Checked
    (route true [3, 13, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117171f2f08080c1f0a17080f0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0656 : Checked
    (route true [3, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0745 : Checked
    (route true [8, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1247 : Checked
    (route true [5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372f092f2f08171708091f27081f090a0b2f1f080c270e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1362 : Checked
    (route true [7, 8, 3, 2, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f0b08271709270c0e272f0b2f090d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1372 : Checked
    (route true [6, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f370f090b2f0a170e0f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1432 : Checked
    (route true [4, 12, 8, 0, 2, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f1f082f091f272709080b0f17082709172f081f17092f0e080b0a170f081f090e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1739 : Checked
    (route true [9, 4, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b170c1f0e0d080f1708170c170f080e1717091f0c1717080e0d0f0f090f0e170f0e0f0e0d080b09,
    0x011f2708270e2f1f09270c1f1f080e1f1f091f0c3f0e0d170f0e0f0e170f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1773 : Checked
    (route true [8, 12, 7, 11, 2, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f0809270c1f1f080b2f1f0b0a371f08272f082f0c0b2717082727370b090b0a0e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1813 : Checked
    (route true [12, 0, 4, 2, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090f082f1f0917090b170f0b0f090a0e0d0c0f270f080f0a17090c0b370f0b0a1f0f080f0b0f0a09,
    0x011f0f0b1709270f0b0f0f0e1f0f090f090b17080f0f0b0f090a0e2f0f080f0927170817]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2068 : Checked
    (route true [1, 3, 13, 11, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09170f080e0a170f080f0e270927170f0808170f080e270f0f08080f091f0e0c0a0d1f0f080f0e08,
    0x010f1f0817092f0f0f08080f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2641 : Checked
    (route true [10, 8, 0, 2, 13, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09082709171f2f08081f090a2737092f0e0e171709272f0908171f080f1f08090a1f27080e0c0d,
    0x012f0f1f082f0a080f0f08090f270837090e0f37080f0f08090f2f081f090a2f2f090e0c1f27]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2861 : Checked
    (route true [8, 11, 5, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3320 : Checked
    (route true [3, 4, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d170a093f080f3f2f08170a0937080b0c0d170a090f3709080d170a1f3f270d2f08090d,
    0x01170f170f173f0d170a093f080f3f2f08170a093708]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3621 : Checked
    (route true [11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08172f0d0b0c0d170a093f080d170a3f2f0b2f080d170f173f0d170a2f08092f080d170a370d0b,
    0x01170f173f2f082f08172f0d0b172f0d2f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3652 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3877 : Checked
    (route true [11, 3, 5, 9, 12, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4,
      10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a2f080937080b0f172f0d170a2708092f080f17370d170a2f080937080b0c0d170a090f370908,
    0x010f170f172f0d170a2f08092f080f17370d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3935 : Checked
    (route true [8, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f1f090a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3966 : Checked
    (route true [7, 2, 8, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09090837170f09090c2f170a2f2727091737090a0d092f2f0a2f2f1f080a09080f0f2f09090c0d0b,
    0x010f1709170f09090f0f0917270a090d170f0a2f091f170a170f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4373 : Checked
    (route true [12, 0, 1, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082717090a0e171708370b0f1708093f270a1f0f091f1f0a080b0f170a090a2f27082717090a0e0c,
    0x010f17080f090f0f080f0f080a0f090a171f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4463 : Checked
    (route true [1, 3, 11, 0, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08090e0c1f1f090d0a37171f0a271709091717090d0f27090e171f0a171f0a091f0e0c1f0d0a08,
    0x01171f091f2f17080a0f170a0937271708090e17270a272f0f080a0b0f170a171f0a0b090f27]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4500 : Checked
    (route true [7, 12, 8, 3, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a090a1f2717080a0e1f0f08173f0a091f2f0937081f0f081f0f080a090a1f1f0f080a0e0c,
    0x01272f0f0f08090a2f1f0f080a1f2709080f0f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5553 : Checked
    (route true [11, 12, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b0f0f080f0f080a08272f1717080b090e0f0f090f0f08170a0b0f0f0a081f0f0f080f0a090e0a,
    0x010f0f08170a0f0f0f08]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5602 : Checked
    (route true [5, 10, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09090b173709170f0a0f17081f0a090b0d0f2f092f0a0817271708090c270f08170f08270a090a0e,
    0x010f0f090f1f090f0f080f0f081f0a0b170f080c090e1f17171709090e0a0f0f09170f082717]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5621 : Checked
    (route true [2, 5, 0, 10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0f080a0e0b0d273f090c2f27080f1f081f0a0f0f170808270a27093f0f090c0d0b3f0f090809,
    0x011f1f17083f090b1f081f3f091f0f1708090f0f090a17270927]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5886 : Checked
    (route true [2, 11, 12, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f27170809270b270b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5898 : Checked
    (route true [5, 0, 1, 9, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2727082f08170e270b0917171717080b0a0c170e]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5990 : Checked
    (route true [9, 10, 11, 5, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01173f09172f09270c272709372f0e0d2f172f09270e080c2f0b0908]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6230 : Checked
    (route true [8, 10, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x081f0a0e27271f0a090d172f082f0a1f0f082f0a0e172f090d0c3f270a171f082f0a1f27080d0c0a,
    0x010f17092f0a1f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6541 : Checked
    (route true [3, 9, 7, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27090a080c0f3f090f27090a2f171727090b09271f3709090a081717170a092f372f0a09080c0d09,
    0x012f270a171f090f17090a371f2f09091f0f1709090a080f17090f17090a171727080917]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6589 : Checked
    (route true [4, 5, 10, 1, 0, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f2f091f171f081f2f0a0b090a1f0f081f1f270a090a0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6692 : Checked
    (route true [8, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080a0f0b3f1f171f0a1727080b090a0c1f2727080a270b2f171f2f0a1f2f0a1f0b0b090a0c0d,
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6748 : Checked
    (route true [11, 5, 2, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117171f0909270a1f1f091f2f170a090f1f090a0c08]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos6813 : Checked
    (route true [1, 0, 11, 12, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09080e0c0d17170a0f170a171f0a0e0c0f17081f0a0f0f090f17080a0f170a171709080e0c0d0a0b,
    0x0f17080f0f080a0f17090f0f081f0a0e0c0f0f08170a0f0f081f0a0e0f0f090f0f090a1f170a0f0f,
    0x010f1f080f0f090c0f0f091f1f090c0d2f2f090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
