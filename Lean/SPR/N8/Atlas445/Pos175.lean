import SPR.N8.Atlas445.Pos169

/-!
# Kernel checks of 806 closed cells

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
theorem tilePos0033 : Checked
    (route true [12, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0115 : Checked
    (route true [7, 9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0421 : Checked
    (route true [6, 9, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011737092f1708271f2f080b270e093f1f0c080b1f0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0682 : Checked
    (route true [7, 8, 2, 3, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0863 : Checked
    (route true [6, 12, 8, 9, 3, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f09370a2f27090b1f170a271f0a09170e0837270b17081f2709370b1f170808092f0e0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0975 : Checked
    (route true [8, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f2f270a0b0f0f170a0b092f0f2f0f080c090a171709272f27170a090c1f080b370a0d37080c0b,
    0x011f1f09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1357 : Checked
    (route true [10, 9, 11, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080b0a370c1f0e171f09270a1f081f0c1f0e0d1f1f08170c17091f0e2f1f08170e0d0927170908,
    0x012f1f171708090b1f082f2f0f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1548 : Checked
    (route true [6, 4, 12, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f08170f0e0f080f0f080f080b090f0f091709170f090f0e0b0f080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1570 : Checked
    (route true [7, 2, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f172f0817090c0d2f0b1709]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1679 : Checked
    (route true [12, 6, 0, 8, 3, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27271f0e080f2708090d082f17090b1f1f0f0e1f170e0d080f170809171f172f080c0f09080b0a0c,
    0x01171f0f171f080e0c081709170b27271709170f080e0f2f0809]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1765 : Checked
    (route true [10, 1, 11, 12, 6, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0827372f09082f1727081f090d2f171f081f170f08170a0e092717082f0b1f2f09080d0e080c0a,
    0x0117173f0c0d371f17171708080c1f0b271f1f0808271f1f170808172f081f0f08170c080a090c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1880 : Checked
    (route true [12, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1951 : Checked
    (route true [3, 13, 4, 12, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f1f09170b0a1f1f090908]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos2198 : Checked
    (route true [9, 6, 5, 10, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170908170f080e1f0f080f0e080d2f27270908170f0e081f1f090f0f080e0f0f080f0e080d0b090c,
    0x0f0f08170c0e080f0f17080e1f0f0f080e080b091f1717081f0e090f27080f0f080e170f0e081717,
    0x010f0f080f0f080e170f0f080e0b0f17083f0f17080c0e170f080f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2228 : Checked
    (route true [8, 11, 9, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f0c0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2857 : Checked
    (route true [9, 11, 7, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f081717090a1f2f0a0e08271f092f1f3f090e1f171f08090e080b2717093f1f092f17090b0809,
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2872 : Checked
    (route true [5, 10, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a0e1f37090827171708090d0b0a2f17080c092717370a3f1f1f0a3f080b3f0d370e0a092f0c0e,
    0x0127172f090a1f1f170809372f0a2f1f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2974 : Checked
    (route true [3, 7, 9, 11, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0e0f1f081f0a2f1f0a1717080a0e0917170a1f0f082f0a0c372f0a0e271f0a1717082f0a0e090d,
    0x011f170a1f2f091f0f080a0c1f0f081f0a271f0a1f17080a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3906 : Checked
    (route true [2, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x012f17172f0d1f17270d090b27080d09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3916 : Checked
    (route true [4, 9, 7, 1, 10, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a3f0d170f17172f0d172f0d0b172f0d172f0d0b0c2f080d170a093f080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c0d2f08170a0937]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4030 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f0d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4286 : Checked
    (route true [12, 0, 3, 1, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0908172f08090b17170837090c1717080f1708270a0b2f170a092f1f090c0a2f1f091f17090a0e,
    0x013f270a171f08093f2f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4515 : Checked
    (route true [10, 7, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090f17080a080c0f0f09170a0f0f090f17080a080f0f091f27080a171f091f170909080c0d0a09,
    0x0117370a172f083f0a27270a0c172f092f270a081f1f0a0c0d0a0f0f0f090a0f0f080f0a2f27090f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4593 : Checked
    (route true [2, 11, 0, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f2f0a0d373727090c271f080a271708270a081f17081f0a3f080d0b170f08270a271708270a0b09,
    0x011f1709370a271f0a08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4678 : Checked
    (route true [12, 0, 1, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270837270f090a080f27080b171708170b09271f09171f080b2f1f09090c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4866 : Checked
    (route true [10, 6, 11, 5, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09170f090a0e0f170a17170f080a171f0a090e0c37170f090a172f0a0f170a090c082717080d090a,
    0x010f2709271f3f090a1f1727090a081f0d0f0f0a0f0f]) (n := 100)
  decide +kernel

/-- 61 leaves below the indicated path. -/
theorem tilePos5543 : Checked
    (route true [9, 13, 4, 5, 3, 7, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f0f0f08170a081709170f0a0f090a0f0f081f0a1709170f080a0e0c0d0b0f17080f17080a0908,
    0x0f080f0a0f0f080a0f0f080f090f0f080a0f0f09270a0e0c0f0f0a0f0f080a0f0f080f090f0f080a,
    0x0f0a0f0f08270a0b1f090f0f08170e0f17080a0f0f08170e0f0f080a170f091f0a2f0f0a0e0c0d0f,
    0x011f]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5598 : Checked
    (route true [7, 11, 9, 6, 5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a093f0f0f080f0f080a090e0f2708270b0f0f0817090a2f0f090f2f080c0f170827090a0e090d0b,
    0x080a0f1f08270a0e090d17270a0f0f080f0f080a0e0f0f090f0f090a2717090f0f090a0e0917273f,
    0x01170f081f0a0f0f080f0a170f0a0e0917170a17170a0e0f2f080f0f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5814 : Checked
    (route true [10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f090f091f0f090a0c0f0f0a0f17080a0f0f080f0f080a0f0f08090f0f0a0f0f08090a0c080d,
    0x010f0f0a0f0f090f0f090a0c17170a1f170a0f170a0a0c080f0f080f0f08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6058 : Checked
    (route true [2, 4, 12, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01372f1f08092f1f0b0b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6146 : Checked
    (route true [9, 7, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f270f0b08372f270f1709170b0a0c08171f09172708172f0827091f0b0a080d0f0b090c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6255 : Checked
    (route true [2, 7, 4, 6, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1717091f0a2f0e0c2f170817270b270a0c2f171f0b1f0a0c090b]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6429 : Checked
    (route true [10, 5, 7, 9, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f0a2f0b2727082f0b1717081717080b0a0c171708270b271f090a1f1f1708091f37090a0c0e09,
    0x01272f0b1f170b0a2737370a090c272f0a0e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6570 : Checked
    (route true [9, 4, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x272f272f0b090a2f0f171f08090a2f17170f08090a0e17171f080a0d270c1f371f0b091f0c0b0809,
    0x01271f270808]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos6773 : Checked
    (route true [0, 4, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x2717080b0a17170f080b171f090a082f1708371f170a0b090c0e0d0b171f091f273f0b1f0a0e0b0a,
    0x09171f0f080b0f170b0a0f0f09170a081f1f170a090c0e1f1f0b1f0a0f17091f0f0f08090b1f0f08,
    0x011f170a271f170a090e2f1f0f0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6783 : Checked
    (route true [0, 11, 6, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012727170809271f1708092f0e1f080f0f091f0a2f081f0f081f1f090927080c0d1f37090a0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
