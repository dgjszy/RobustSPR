import SPR.N8.Atlas445.Pos017

/-!
# Kernel checks of 783 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0001 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0096 : Checked
    (route true [12, 1, 0, 2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0538 : Checked
    (route true [9, 8, 7, 6, 12, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e1f081f1f08270b3f2f170f080b08171717080b0e09172f0b1f17091708171f0a170e0a090c0b0d,
    0x170f08091f0c271f0b3f272f0a08270f0f08270e0b0a09171f0a1717170b0b090c0b2f0f081f0c1f,
    0x0117]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0962 : Checked
    (route true [12, 10, 8, 9, 6, 11, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f170b170a1f17093f09270f090a0c370f0f080b1f0a0f0f081f27080b1f1f08091f2f0b0a0c08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1338 : Checked
    (route true [6, 5, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1f0827081f0d1f0c09170c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1772 : Checked
    (route true [1, 12, 7, 11, 2, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270b370a1f3708172708091f27080c27272f1f090e0827271f09080c0b2f1f092f2f2f0b080b0a0e,
    0x012f2f1f0b08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1845 : Checked
    (route true [9, 6, 4, 12, 0, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f082f370e2f370e081f37080b09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1955 : Checked
    (route true [7, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f27090a2f270f0b2f090a3f2f090e371f0b2f092f0b2f27270908270e0e0d0c270b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2183 : Checked
    (route true [2, 10, 11, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f093f2f170b270f17080b0c0f0f081f0b0f0f080f170e0b0c0d0e081709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2336 : Checked
    (route true [12, 10, 7, 1, 10, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2507 : Checked
    (route true [7, 10, 1, 9, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e1f17092f170f09080a1717080e0c372f091f17091f1f082f09080a1f27090e2f171708090c0d,
    0x012f370927091f170f080f0e083f090a17170827]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2648 : Checked
    (route true [1, 7, 2, 13, 4, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c2f2f0a0d1f271f0808171f080a1f27082f0a0e172f082f09371f090a1f27080e0c3f3f0a0d0b,
    0x012f1709170f080a1f27080e171f091717080a1f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2787 : Checked
    (route true [13, 12, 3, 2, 8, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f1f080a272f170808171f08271f09080a092f1f1727081f27080a370c090e0c]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2891 : Checked
    (route true [6, 5, 3, 8, 9, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a093f1f0a172708090d0b0f0f081f0e170f0e271f0e0d0b08371f0a2f1f0827090b0f0f0e080a0c,
    0x012f1f082709271708082f0f0f08090a2f170a0f1f08092f17082f090d170f082f0a170f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3108 : Checked
    (route true [2, 1, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170937271f17080e0c27081717081f0a1f091f1f1f080b1f17080a1f1708090c2f27091f09080d0b,
    0x012f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3337 : Checked
    (route true [2, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x08272717370d092f08091f2709080c27273f092708091f27090827273f092708091f2709080c0b0d,
    0x0117272717370d092f08091f2709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3498 : Checked
    (route true [8, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3821 : Checked
    (route true [8, 7, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3919 : Checked
    (route true [8, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4016 : Checked
    (route true [11, 9, 1, 7, 10, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0d170a2f08092f080d170a370d170f17172f0d172f0d0c2f080d170a0937080d170a3f0d0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4072 : Checked
    (route true [13, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d0c0a2f2f1f092f090a170f091f370a17090a0f0f0917170917270f080a17270a090e0a0d0c0b,
    0x01170f09271f17080a0f170a0f0f0809171717090f0f0909]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4332 : Checked
    (route true [1, 2, 13, 4, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f091717081f0a081f0f0a1f0f090f17080a080f1708170a172f081f0a2f170a270e0c080d0b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4547 : Checked
    (route true [7, 12, 3, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b27270a2f0b171f08270a37370a080d1727082f0a0b1f2f081f0b090e0c171f17080f0a170b0c0a,
    0x01171f081f0a1f0b37170a27]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4687 : Checked
    (route true [12, 0, 1, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0f170a093f2f090c1727081717080a17170a171f08171f080a080b1f170a092f1f093f090c0a,
    0x013f27090f1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4912 : Checked
    (route true [2, 13, 4, 5, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0d27270b17080a0e0c0b2727090d370f0a271f081f0a271f09081f0f0a0f0a0b0c2717080d09,
    0x012f1f0a1717092f0a2f2f0a271f090a0e0c2f270a2f0f080f0a2f1f17090a1f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5206 : Checked
    (route true [0, 11, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5380 : Checked
    (route true [1, 10, 9, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f080a1f170f0a0f090a2f170927370a1f090a080c]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5681 : Checked
    (route true [1, 3, 7, 11, 6, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37090a1727080f170809170f17080827090b1f2f090e0f1f080f0f080a0f2708092f17090e0a0c0d,
    0x08080f0f081f0a0a172708370917170817090a0c1f0f0f080a2f091f17090e0f0f08170a0f0f080e,
    0x0117170f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5744 : Checked
    (route true [9, 4, 12, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f080a1f0f0f090a090f17090b0f17080f0f090a270f0f090a091f1f090b08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5940 : Checked
    (route true [3, 9, 13, 4, 12, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01172f0a37170b2f272f080c2f0b372f0e370b0d0809]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6319 : Checked
    (route true [11, 13, 12, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0c090b271f081f1f0a090d2f2f0f080a270d081f0f0a1f27270909272f09270a0b272f0b080e0a,
    0x011f17170a091f270a1f1f0a1717081f1708]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6522 : Checked
    (route true [9, 11, 12, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01270f1f080f0b0927171717090a09170f0f08090b08]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos6784 : Checked
    (route true [3, 1, 7, 11, 6, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f081f17080b0e0c0d0f0f08170a0f0f092f0a0c170f08170a170f09170f080a1f1f090e0c0d0a,
    0x170a081717090e0c170f080f0f080a0f0f08270a082f17090e0f0f090f0f090a0f0f0a2717090908,
    0x010f0f080f0f080a1f17080e17170a0f0f08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6898 : Checked
    (route true [1, 11, 6, 9, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x08092717081717092f08090a172f0a0e2f1f083f271f0a090a171f0a0e0c0d2f27270a0a270e080b,
    0x1f1708370a1f0e2f080a170f0f08090f0f08170f08090a17170a0e2f170827170f08090a0c1f1717,
    0x0117270a1f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6934 : Checked
    (route true [4, 5, 2, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f1709370a27171f08091717090a092727083f0a1f1f3f090b1f1f090a0908]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6955 : Checked
    (route true [11, 2, 5, 10, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f170f0a0f17090f0a0e0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
