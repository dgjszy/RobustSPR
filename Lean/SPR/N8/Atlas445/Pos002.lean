import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 796 closed cells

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
theorem tilePos0143 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0250 : Checked
    (route true [9, 4, 5, 0, 1, 9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0333 : Checked
    (route true [10, 11, 13, 5, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a1f2f081f370b1f0a0c090e1f170817170f080b370c270f080a271708170f080c270f080a0d0e08,
    0x01372f2f270c092f270c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0840 : Checked
    (route true [11, 3, 7, 9, 8, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x3f270c27082f27091f08092708372709270827080b3f1f08371f08092708372709270817080b0a0d,
    0x010f170a]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0893 : Checked
    (route true [9, 0, 12, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2708372709080b1717081f171708080b0a0f0f08173f080b1f270b0a09271f08271f0809270e0e0c,
    0x010f0f08170f1708080b171f0b0a0f170b270a091f17080f17081f0a0b2f0e0e1f1f081f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0935 : Checked
    (route true [0, 11, 7, 9, 8, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a2f170a270e1f0c170a0d171709270a270f081f0a0e2727093f0a1727092f0a0e0d1f17090a090b,
    0x01270f0a171f09170a09171f092f0a2f1f0a0e171f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1248 : Checked
    (route true [6, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f0809]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1427 : Checked
    (route true [6, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08171f08091f1f1f0808171f08090a27272708083f2709090b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1783 : Checked
    (route true [13, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f273f0a271727081f1f0a08270b0e090f373708090c270b0e172717082f092f2f2f09090c0e0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1904 : Checked
    (route true [0, 1, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082f09273f080a1f1f2f08080b1f2709172f080b171f0827090a270e0e1f27081f0e2f0b2f090d0c,
    0x011f2708270a2f0b2f091f27082f270b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2015 : Checked
    (route true [9, 10, 1, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b080c0d1f09270f0f0f08080e0f0f080f090f0f0f0808270a09170f090f0f0f0808270a090c0d08,
    0x01170f1f080f09081f1f170f0f080f0e0c08270908170f09171717170b0d080f090f0f080f09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2031 : Checked
    (route true [6, 11, 12, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f081f0917092f271f08171f080b08171708090a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2211 : Checked
    (route true [7, 8, 10, 11, 5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2254 : Checked
    (route true [12, 7, 2, 10, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170817090b080f0f08090f17081709170f17081f090827090b0a1f1f083f090e273f081f1708090c,
    0x010f1f081f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2306 : Checked
    (route true [9, 6, 10, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f09371f0909]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2676 : Checked
    (route true [13, 9, 11, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c1f1f0f080a271f0a0f083f37270a0f080a0d0c082f170f1f080f090c0a2f0f08170e1f08080b09,
    0x01170f082f1717080a0c2f1f1708270e0a0d2f272f17270a080c090b17270a172708171f1f0a080a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2867 : Checked
    (route true [8, 11, 12, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f081f0e3f1f0e0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3231 : Checked
    (route true [8, 5, 7, 5, 11, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x2f270827082f27083727090a37080c0b2727083f2f090c2f08372709372f09372f090a0c2f080b0a,
    0x011f1f08372f080c2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3305 : Checked
    (route true [2, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3344 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d171709270d0b1717092f0d171709270d0b0c27080d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3698 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3709 : Checked
    (route true [9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a093f080b0c0d,
    0x01170f173f3f0c2f080d170a093f080f173f3f0c2f08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3971 : Checked
    (route true [0, 10, 5, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0a090f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c081f0f0a0b0f0a090c0f0a090e,
    0x012f170f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c081f0f0a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4029 : Checked
    (route true [0, 10, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f08270d1f0a09270a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4199 : Checked
    (route true [11, 13, 12, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b0f0f0a091f170a17170a0b0f0f0a0908170f091f0a170f09090f0f0a0f0f0a0b0f0f0a09080a,
    0x010f0f0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4298 : Checked
    (route true [12, 7, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f1f092f2f08080b2f1f080f0f08370a0b090a371f1708093f1f1708090a0c273f09272f090a0e,
    0x011f1f09271f08082f1f2708080b170f082f0a1f2f080b093727]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4792 : Checked
    (route true [10, 1, 2, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f081717080a0c1f1f08370a0e08272f0a1f17081f1f080a0c373f0a0e2f1f1f080a27270a0e080d,
    0x011717083f0a3f1f0a0e171f080f17080a1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5675 : Checked
    (route true [9, 11, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f090a08170f0f080f090c0f0f08170f0f0f08080f0f080f0f080f0f080f0808090d0e0c080b09,
    0x010f0f0a0f0f080f0f0f08090a0e0f0f0f080f0b0e0b0f0f080f0f0a0a0f0f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6054 : Checked
    (route true [3, 0, 9, 11, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6399 : Checked
    (route true [6, 5, 3, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b0927270a3f2f0a171708270a2f1708082f270a0e0b2717082f1f081f08370e0b0d090a27370a0c,
    0x012f27270a270e2f1f17080a1f0c3f082f17080e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6633 : Checked
    (route true [10, 5, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a0a2f171f08272709093f080e2f0d271f09172709271f170809271708080b2717080d0e0a0c09,
    0x01171f2f0a1727080c0927170827]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6690 : Checked
    (route true [11, 5, 10, 7, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117170817370a171f0a2f09080a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6823 : Checked
    (route true [0, 6, 4, 5, 3, 9, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01170f0a1f0a270f082f0f0a1f080f17090f0f080a170f0a0e0d0c2f2f090a0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6854 : Checked
    (route true [11, 7, 10, 1, 9, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f17081717081f0b0937170f080b170f081717080b091f1f0a2f1717080b09080a2f1f2f090a0e0d,
    0x010f0f08170f08090f0f08170f0809170f0f0809080a170f0f080a0e]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6907 : Checked
    (route true [3, 1, 0, 2, 4, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f0917170909080a0f17090f17090a0c1f1f09370b17270b270f08090a2717081717090a0c0e0d,
    0x082f090a170f17080a0c0f0f083f09170f080f0f08090a170f08170f080a0c0e1717091f0b1f1f09,
    0x01171f090f17]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6929 : Checked
    (route true [8, 0, 2, 11, 12, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080f0f080a0e0c0d170f0f090a0f0f0a170b0c170f0f080a1f0b1f0f0f090a17270a370b0e0c0d0b,
    0x010f0f08170a1f170a0c0f0f080f0a0f0f08170a0e0f0f08170a170f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
