import SPR.N8.Atlas445.Pos046

/-!
# Kernel checks of 727 closed cells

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
theorem tilePos0127 : Checked
    (route true [8, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0197 : Checked
    (route true [2, 4, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0212 : Checked
    (route true [12, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0627 : Checked
    (route true [12, 4, 2, 8, 3, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081f0a0c272f0f0f08080c270a09171f080b2f270b17270b170f0808091f1f170f082f0b08090b0e,
    0x0127170f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1176 : Checked
    (route true [12, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117170917270827081f0908172f0809272f2f080908]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1316 : Checked
    (route true [6, 11, 12, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27170b09170f090f091f17090b270e17080a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1484 : Checked
    (route true [6, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f09170f08270d171708090b3727090a1f0e1f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1491 : Checked
    (route true [11, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a270f082f0d17081f0f080a0b171f081f08370a09170f08270f080b1f092f0f080a170e17080e,
    0x012f1f092f0f08170e1f081f0f08270e0d0c2717]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1897 : Checked
    (route true [7, 1, 2, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0827091f27080a2727090c2f0b3f2f082f0a270b271f080c0d27271708091f0c0e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1936 : Checked
    (route true [3, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f270f1709272f0e2f090d0c1717090908]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2042 : Checked
    (route true [6, 11, 5, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f170f090b0f0a1709]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2172 : Checked
    (route true [12, 10, 9, 8, 11, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b170a0e17080f0f080f080f0f080f170e090b171f0e0f080a1717092f0e1f08270f17090b0a0c0e,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2517 : Checked
    (route true [2, 0, 12, 10, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27091f17080a171f0837092f0e2f17092f0c0a0d0b09172f170f090d0b2f0a08172f090e172f090c,
    0x011f0f082f1f1708270a090b27270a0d2f17092f0a171f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2725 : Checked
    (route true [13, 5, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d0b0927271f0b270a170f08080e0a171f092f1f27081f17091f0f09080b090e3f27091f080a0c,
    0x0137270a2717083f0a0b3f270f09080f27080f170e083f270f09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2786 : Checked
    (route true [6, 12, 3, 2, 8, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f37270e093f1f27082f0e090a1f1f091f0e370d2f0f08170e2727090d0a0817372f08090c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2825 : Checked
    (route true [3, 6, 12, 9, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f080e08270f1f082f0e0a2727373f0c0a092f270b1f0c0e080d0917172f082f1f081f0e08090c,
    0x012f2f0f2f081f090a1f0f17080f0f080b091f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3195 : Checked
    (route true [11, 5, 5, 3, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2709270b27081f08172f172f0d370b172f0d370b0a0927080d0f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3422 : Checked
    (route true [8, 7, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3459 : Checked
    (route true [10, 4, 9, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f080937080f173f0d2f08170a093f080b0c0d170a090f3709080d170a173f170a270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f17370d17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3998 : Checked
    (route true [3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f082f080f172f0d170a2f08092f080b0c0d170a093f080d170a0f2f092f08270d2f080d,
    0x01170f170f172f0d092f082f080f3f170a2f08092f080b0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4209 : Checked
    (route true [11, 6, 12, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f0a0d27082f0b371f1f08270b0d1f0b092f2f091f081f1f080b2f0e2f370a2f0b090a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4777 : Checked
    (route true [1, 10, 4, 0, 5, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f08272f090a0c0e0827272f0b0a37271f082f090a0e2f1f1f0827090a371f1f0837090a0e080d,
    0x011f2f2717090e0a371709171f081727081f090a0c2f171f0817090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5068 : Checked
    (route true [8, 7, 4, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5083 : Checked
    (route true [11, 3, 9, 1, 7, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f170f3f2f08090f3f2f08090c3f2f083f2f080c0b2f080d170a093f080d170a3f2f0d2f080d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5277 : Checked
    (route true [3, 4, 9, 1, 7, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d27080f3f092f080b172f0d27080f3f092f080b0c2f080d170a0937080d170a3f270d27080d,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5331 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011717270d0d2708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5334 : Checked
    (route true [3, 9, 1, 7, 4, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0937080d170a3f27080d170f17172f0d172f0d172f0d0c0b2f080d170a0937080d170a3f27080d0c,
    0x01170f17172f0d172f0d172f0d0c0b2f080d170a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5417 : Checked
    (route true [5, 4, 8, 10, 0, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171709271f0f080b2f2f0b090e2f17080d172f0b2f3f0b09171f09080e0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5440 : Checked
    (route true [1, 3, 4, 9, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090f170f0a0f090c0a0f0f17080a0f270817170a0a170f0917170a17090a27170f090a0e0d0c08,
    0x010f]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos5605 : Checked
    (route true [3, 2, 1, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170e2f090827093f170f080f0e0817090a0c0f0f080f0e170f090a1f170f090b270a0c0f09080d,
    0x080c1f09170f09170e0f0908370f0f080f0f080e0f0f080f0f080e0b0f0f08170e0a0837093f1717,
    0x010f0f0f08170a083f0f17080f17080f0e0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6001 : Checked
    (route true [8, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01171f2f081f3f271f0a0a2f0b09081f1f2708080c2f0b1f0f0c0d09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6096 : Checked
    (route true [3, 1, 9, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x010f1f171f080e08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6141 : Checked
    (route true [12, 6, 4, 9, 0, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x170b0c0f17080f0f0a170b0c091f0f080f17091f0b0f1709170b0f0f08270b0e0d0c081717080b0a,
    0x011f1f082f0f0f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6294 : Checked
    (route true [8, 9, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6306 : Checked
    (route true [10, 7, 2, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f0b270a370e37270b170a271f081f0a371f0a0c0e092f170a170e272f0b270a090d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6461 : Checked
    (route true [5, 0, 9, 4, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f2f09171f090a172f090c2f2f0b1727090a172f090c0e09371f170b0a370c2f270a2f092f0b090b,
    0x01272f0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6616 : Checked
    (route true [4, 12, 7, 10, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a170e0c0b09372f271f0a0b1f0e0908173709172f092f1f0a090b271f1f27090b09080a1f170a0e,
    0x0127372f0a0b271f0a1f1f0a1f17082f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
