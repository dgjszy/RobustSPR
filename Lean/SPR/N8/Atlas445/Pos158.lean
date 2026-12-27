import SPR.N8.Atlas445.Pos152

/-!
# Kernel checks of 716 closed cells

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

/-- 23 leaves below the indicated path. -/
theorem tilePos0324 : Checked
    (route true [6, 5, 7, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f0a1f0c081f0e1f1f080927170f081f092f0c170e08271f09090b1f0f081727090b1f0e1f0c0c,
    0x012f1f092f2f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0483 : Checked
    (route true [10, 11, 13, 9, 0, 5, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727082f2f08081f1f080e272f08370e0a1f27082f270908271f2708080d272f080a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0514 : Checked
    (route true [3, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0573 : Checked
    (route true [3, 11, 13, 9, 5, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270f1f0e0b0c170f0f08170c0b2f090e080d171f0b0f2708270e0f0f0b2f0e2f090d080a171f0809,
    0x011f1f0b2709170f0b171727080b0c1f170f081f0c0b0e082f270b2f09170f0b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1074 : Checked
    (route true [1, 6, 4, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f27081f091f1717080817090b370a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1215 : Checked
    (route true [7, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1405 : Checked
    (route true [4, 13, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f082f370909270c1f3f08271f1f0908090b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1986 : Checked
    (route true [7, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f0837090e372f1f0b2f092737090c080d270b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2645 : Checked
    (route true [13, 11, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f080f1708090e0d0c1f370a270f27080a0f1f081f171f080a37090d0e0c0b080f0f270808090a,
    0x01172f171f0827090c080f17080917170a1f0b0f17080f17080a0f0f0a0f27080e17092f270a2709]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2731 : Checked
    (route true [4, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090d2f0c0b08371f17090809171f08171f08171f08170e080b37271f2708080b0d270c1f1708090a,
    0x011f270827091f1709172708370a2727090e171f0827]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos2802 : Checked
    (route true [7, 12, 3, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08170f0e170e170f080f0e27090d080b0f0f080927170f0e08170f091f0f080f0e080b17090a0c,
    0x171708170f080e0d0b0837093f0f0f080f0e0f0f080f0e17090b081f090a370f0f080f0e1709080f,
    0x013f0f0f08170e17091f0f0f08082f0f080e0d1f0f0f0e082709]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2996 : Checked
    (route true [11, 7, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f082f092f1f270a081f27081f1f0a2709081f1f2708080b0c172708090a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3059 : Checked
    (route true [6, 0, 5, 10, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f081f0b092f1f0a2f370a0b2f270a080a172f2708270e092f271f0a2f270a3f0e0b090a0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3334 : Checked
    (route true [13, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3362 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d170a093f080f172f0d2f080937080b0c0d170a093f2f0a080d170a173f270d2f08090d,
    0x01170f170f173f0d170a093f080f172f0d2f08093708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3453 : Checked
    (route true [8, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3460 : Checked
    (route true [5, 3, 11, 9, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2708170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3500 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3880 : Checked
    (route true [12, 9, 12, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3950 : Checked
    (route true [13, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1709]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4240 : Checked
    (route true [1, 5, 7, 9, 11, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d172f27082f27080b37082f3f092f080a272727082f0c092727082f090827272708090a0c0d0b,
    0x0127272f092f08272f0827080a1f272708093f0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4326 : Checked
    (route true [10, 2, 13, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08270a1f2708270a1f0e08271f08270a1f0e1f1f08270a170e080d27170a171f081f0a0809]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4530 : Checked
    (route true [10, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f37270a091f172709090a27271f0a2f08092737270a090a081f1708270a0d3f0c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4554 : Checked
    (route true [4, 0, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f080a0b272709082717080d2f271f080a3708091f27091f081f0d3727082f0a0b2f1f0b3708090a,
    0x01272f092f2f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4841 : Checked
    (route true [3, 12, 9, 13, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17080a370d090e1f270a1f1f081f27080a2f1f080d370c2f2709271f082f080a171f0a0d090e0c,
    0x0117170a2717081f170f080b0a3f0d170f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4994 : Checked
    (route true [3, 11, 2, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081727172f0d172f0d0c370b172f0d370b0a092f080d0927270908]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5125 : Checked
    (route true [0, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f2f083f0b091f1f080a09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5143 : Checked
    (route true [11, 3, 9, 1, 7, 11, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f170f3f2f08090f3f2f08090c3f2f083f2f080c0b0d0f08170a090d2708170a3f270d2f080d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5501 : Checked
    (route true [10, 7, 1, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a080b270f0a092f1708171f081717080a371f08080b37090c0d1f17082f37170a37080b0d0a,
    0x011f1f0a170f08170f080a0f0f080f0f080a1f0f0817]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5503 : Checked
    (route true [10, 0, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170f08091f0a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5787 : Checked
    (route true [0, 8, 10, 6, 9, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08090b2f1f0a272f081f1f0a080b0f0f08270a171f082f17090b08090a37370b37171708090a0c0d,
    0x0f08170f0f0808090f0f080f1f08082f0f0f0908090a171708173f090a0c170f082f3709092f171f,
    0x010f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5829 : Checked
    (route true [1, 10, 6, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170a271717080a080f0f081f0a2f090a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6457 : Checked
    (route true [13, 12, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a172f08271f0a0b0927170a2f1f081f0f08270a0e0b082f1f081f0f0a171f08371f0a0b0e090a0c,
    0x01170f0a2f170a170f08270a0b0f0f081f0f080b080e170f080f0f092f17090b0f0f0a080e0a271f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6546 : Checked
    (route true [4, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01270f17170f0f080a0b0f0f0a17271f1f080a090b0e1727080d090a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6625 : Checked
    (route true [2, 4, 6, 3, 12, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f17082f0a2f1f0a092f2f1708270a0e2f170a090b3f2717080b08]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos6782 : Checked
    (route true [4, 6, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1717080908272f090e2f0f0f08090c0d2727092717082f1708090d0a0b0927171f170809270a0b08,
    0x27271f0a091737090a0b1f1f09270a0f0f080f0f080a2f17080e2f17080c0f0f080f0f080a0f0f08,
    0x011f170a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos6811 : Checked
    (route true [0, 4, 12, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f2f080f0f09090f0f080f0f08090f17090c0e0d1f27090f1708270a170f081f1708090e0d0a0b09,
    0x270a1f0f17080917170a0f0f082f0a170f080c0e0d171f08370a0a0b1717092f0a0f17080f170809,
    0x01171f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
