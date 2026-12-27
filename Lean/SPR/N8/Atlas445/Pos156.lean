import SPR.N8.Atlas445.Pos150

/-!
# Kernel checks of 813 closed cells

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

/-- 8 leaves below the indicated path. -/
theorem tilePos0439 : Checked
    (route true [2, 11, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f081f0e1f270b17370b0f080e0b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0444 : Checked
    (route true [12, 10, 13, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f0b0e270a1f1f08270b090d270f0b2f0d1f0f09090b0c170f0b0a0f0f0f080f0b0c0f0b0f0a09,
    0x011f0f0b17090f0b271f0b2717082f17080b0c2717090a1717081717083f0b0c170a09272717]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0997 : Checked
    (route true [2, 8, 7, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f090f0f1f081f0a0c0b1727081f1f081f2f0b270a0c0b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1171 : Checked
    (route true [7, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1638 : Checked
    (route true [6, 9, 11, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08171f0f08082f1f271f0808090d1f0e1f2f2727080c080b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1990 : Checked
    (route true [3, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2051 : Checked
    (route true [3, 2, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e080b1f2f0e0a1f0f081f090e1717081f37081f090b271f080a2717080e0c0d081f1f27080809,
    0x270927170f0e082f09272f080a371f080e170f08170f0817090b1f17080a170f080e0c1f27081f0f,
    0x013f270b]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2200 : Checked
    (route true [6, 12, 10, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0f0e170f0e0b083f0f2708090f17081f0f0e092f0f0e0f0f080f0e090d0b170f080f0e080c0a,
    0x0b090f1708171709172f0908171709170f0e080b090c1f17080f0f08090f0f080f0f080f0f08090e,
    0x010f0f08171f0f0f080e080f0f170808]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2521 : Checked
    (route true [8, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f270a1f0e081f27091f0c1f0e372f08270c270e080b271f080c091727271f080b09170c0d0b370e,
    0x01271f17082f2f37080b0a270c09270d37271f27080a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2880 : Checked
    (route true [11, 0, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f17081f0f080b0e1f17082f0a1f17083f0a0b0c1717081f0a093f0827170b0f090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2895 : Checked
    (route true [12, 10, 8, 9, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270f0f0809170f080a0c0f0f0f08090f0f080a170f080f0f08170a0b0f0f0e082f0f0f08090a0c0e,
    0x010f0f080f0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2995 : Checked
    (route true [9, 4, 7, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172708171f082727090e081f27080d1727082f0b09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3032 : Checked
    (route true [12, 3, 8, 2, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08090a171f091717080f0f080a0b2f17081717080f0f080a0b081717081f173f080b090a0c0e,
    0x010f0f080f0f080a170f0f080f0f081f0a090e170f0f08090a0c0f0f080f0f08170a0917]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3240 : Checked
    (route true [11, 7, 12, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f080a0f1f0a0b0d0a170f17090a090f0f08270a1f0b170917170a0f170a0b0f0f09090a080e,
    0x01270f0f080a1f0b0f0f080f0f080a1f0f090b0a0f1f0a170b0f0f090f0f090b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3270 : Checked
    (route true [13, 5, 7, 1, 6, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3298 : Checked
    (route true [4, 9, 1, 7, 6, 11, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0c0d170a093f080d170a172f09270d2f080d170f17172f0d0d2f08170a092f080d170a3f0d0b,
    0x01170f170f172f0d092f083f27080b0f172f0d092f08172f0d27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3402 : Checked
    (route true [8, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3805 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3867 : Checked
    (route true [8, 9, 1, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4164 : Checked
    (route true [11, 12, 7, 8, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0927080d092f272f09170e0a1f370a081f2727080a17370a08272717080a0d090b0a27172f090a0e,
    0x01173f170f08092f0d0a1f2717080a271708082f0e272717080a2f2f09081f1f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4296 : Checked
    (route true [2, 13, 5, 7, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0a1f27093708370e0b3f270a2f1f0a1f1f09080b091f2f090c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4397 : Checked
    (route true [12, 3, 8, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270b1f170a09081f1f090c0a170f08170f08091f17080b1f27090c273f0b2f1f0a091f1f090c0a0e,
    0x0117170917170909370b1727090c171709170f09091f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4441 : Checked
    (route true [10, 1, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090a0f17090e1f170a1f170a09370e0c1f1f090d1717092f0a0a2f1f082f0a1f0d2f17080a08,
    0x01170f09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4509 : Checked
    (route true [13, 5, 8, 3, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a272f091f2f0a0b09080a170f17081f0b09172f081f1f0a0917170a1f2f081f2f080a09080a0c,
    0x010f1f0f0f08090a1f270a27370a091f2708171f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4773 : Checked
    (route true [11, 5, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a272708171f080a080b2f1f0a1f2f08171f080a08090e171f08170a171f080f0a0b2f0f0b090a,
    0x0117170a1f170a0b2f1f0a1717082f0a08171708]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4847 : Checked
    (route true [2, 1, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709080f0f08170a2717091f170a170f09090e0c170f0a17092f37081717080a1f1708090c080d0b,
    0x0127171f08170927370f090c080d0f17082f0a170f0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5099 : Checked
    (route true [0, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a270a09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5349 : Checked
    (route true [8, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f082708]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5353 : Checked
    (route true [10, 1, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a27091f17081f090a3727092f17080a0e0d1f1f0a1f09270f0a0a1f17092f0a0e271f0a0d080c,
    0x01271f082f0a1f1f08170a2f0d082f1f0a1f090f17081f0a0a2f2f0b271f080a0e17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5384 : Checked
    (route true [11, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f1f080f0b0f090f0f080f0a2f170b0b0f0f0a090a0c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5727 : Checked
    (route true [9, 4, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170809081f1f090f0f08171f0809080b170f08170f090a1717080f0f090a08171f083f1709080b09,
    0x010f0f08170f0809170f081717090a0f17090c0d170f0817]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5801 : Checked
    (route true [1, 10, 6, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080a0f0f08170f090a08170f170a0a0f0f0f090a0f0f080f09170f0a0f090a0c080d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6032 : Checked
    (route true [10, 7, 1, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a0c2f272708082f1f0b0b1f1f080a271708271f08092717080a0e2f1f08271f08091f17080a0c0d,
    0x01272708172f080b2f171f080b0e2727080a1f1708171708092f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6441 : Checked
    (route true [2, 11, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f08270a2f0f0a091f0f0a1f0b370f1708170a0e090d0b1717090f0f080a271f0b170f080a0b08,
    0x01170f08170a0f0f0a091f0f0a170f0a0e0f0f0b0f0f080a090d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6454 : Checked
    (route true [2, 4, 6, 12, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f171f0909170f0a271f082f0e091f170a1f170a1f1f080e090d0b273f1f0a0b08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6498 : Checked
    (route true [12, 7, 2, 11, 6, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1708170f080a1f3709370f17080b0a0b0c1f170a1f17081f17080a0b271708271717080a0b0c0e09,
    0x0117170a2f2f17080a0b2f17080e3f170a2f0f0f080a0b1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6694 : Checked
    (route true [1, 6, 4, 2, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c2f17080d2f0e27170a1f0f083f1f0a090c27270a0d1f0e0a2f270a1f170a0a172f090d1f0e080b,
    0x01271f0a2f0a170f0a08170e1f1708370a1f1f0a0817170a1f270a172f090a09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
