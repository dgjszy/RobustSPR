import SPR.N8.Atlas445.Pos075

/-!
# Kernel checks of 771 closed cells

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
theorem tilePos0280 : Checked
    (route true [7, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0347 : Checked
    (route true [2, 1, 11, 13, 12, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0e090b0c0e1f1f0f080f0b0c271f091f081f27080b270f081f170f08170e090b0c0e0d08,
    0x01372f27171f080c371f1f080c0d08370b0e1f1f0f080f0b0c2f1f080f081f27080b270f0e27]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0945 : Checked
    (route true [2, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1125 : Checked
    (route true [7, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1459 : Checked
    (route true [8, 7, 10, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f2708270c2f0e3f1f081f0c270e0a2f1f1f08270a092717080e0d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1479 : Checked
    (route true [8, 13, 4, 5, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137271f27080c0d]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1742 : Checked
    (route true [10, 7, 2, 11, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0e09271f0f0a090f0f082f0a0c170f08170a2f0c0e1f0f0a0f27080f0a0c0f0f081f0c1f0a0e090d,
    0x010f0f0817080f0f08170a0c2f0f08170c0f080e0f2f08270a0f0f08270c]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1829 : Checked
    (route true [1, 10, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080d0c0f0f080f082f170f0e080f090f0f0e0817272708080f17080a0f091f0f0a0f09080d0c0a,
    0x010f0f080f0f1708080f09270b0f0f080f09081f171f08170b0837093f17]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1920 : Checked
    (route true [5, 0, 1, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f2708082f092f1f091f090b0a1717083f091727082f090b0c2727092f27090b1f1f080c2f0e0e,
    0x01373f2f0908172f08092717091f090b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1943 : Checked
    (route true [3, 9, 13, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1709172f08270e271f09090d08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2214 : Checked
    (route true [12, 6, 3, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f170f17080f1708171708170f08080a0c0e170b08272709272f271f1f08080e09171f080b080c09,
    0x0137]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2348 : Checked
    (route true [9, 6, 5, 4, 0, 8, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708271f2f082f0d0c082f171f080809]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2597 : Checked
    (route true [12, 0, 9, 13, 11, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a1f0f081f0a1f0f0a0e0c170f080f0f080a0f0f080f082f0f080a170f081708270f080a0e0c0b,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2714 : Checked
    (route true [6, 0, 3, 12, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172708092f17092727092f09081f1709372709080d0b271f091f2f082f090b0a1f27091f1f080a0c,
    0x01171f08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2846 : Checked
    (route true [3, 8, 11, 2, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f273708090a0e2f172f171f080909270c0e2f1f2709090a172f2f0a091f0c372f08270c0a0e0d,
    0x01271f171f081f270908090e2f171f08090a271f1709270f08270e081717080c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2860 : Checked
    (route true [10, 1, 11, 5, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f171f08090a270c2f272f0a0a081f1f17082f08091f0c0d2f1f17080a1f0c2f0d0e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2885 : Checked
    (route true [7, 12, 3, 8, 9, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f082f0a0f2708170a171f0817092f3f0b0a0e0c]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos3000 : Checked
    (route true [10, 9, 1, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a273f3f3f1f2f080e0c0a080f2708090c1f2f0f090a2717092f27092f0917090a0c0f08080d,
    0x010f0f080f1f0f2f080a0f2f080b080c1f09170f08170f0e0f0f0e0b17080c0f090f0808270f1f08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3819 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f170a270d2f08090d,
    0x01170f170f17370d2f08170a0937080f173f0d2f08170a0937080b0f17370d2f]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos3864 : Checked
    (route true [3, 9, 1, 9, 1, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0f0f1f0f0a0d090f0f1f0f0a0d090c270f0a080f2f0f0a090f2f0f0a090c170f0a080b0f0a090c08,
    0x0f0f0f170f0a0d090f0f170f0a0d090c270f0a080f270f0a090f270f0a090c170f0a080b0f0a090f,
    0x010f0f17092f0b0f0a270d090f0f2f09370b0f0a270d090c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3912 : Checked
    (route true [10, 11, 9, 7, 1, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a093f080d170a0f2f09270d2f080d,
    0x01170f17172f0d27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3947 : Checked
    (route true [8, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4146 : Checked
    (route true [6, 9, 11, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270f0809]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4192 : Checked
    (route true [2, 4, 13, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f081f0a0b270c3f270a2f27093f0a0b093f1f0a372f092f1f080a0b2f1f0a1f1f081f0a0b0908,
    0x010f1709]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4450 : Checked
    (route true [13, 5, 9, 3, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0d171f0a0f170a091717090d083f1f0a2f27081f1f090a0927370a273f0a092727090d080c,
    0x01372727080a1f1f0a093f17]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4517 : Checked
    (route true [2, 0, 12, 3, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270b270a2f0c1f09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4540 : Checked
    (route true [0, 12, 1, 10, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f271f08090e1717081f17080a2f2f1f080a1f270a081f3f0a0d0b27370a1f1f0a08091f1f090c0a,
    0x012f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4727 : Checked
    (route true [11, 7, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09370f1f080a2f0b170f0a0908370b0f0f0a170b271f0b0f17080a1f170a0b0e172708170b090a,
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5580 : Checked
    (route true [12, 10, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08170b091f0f081f0f0a0f0f080e090a17170f081717080b09170f081f1709270f0808090a0c,
    0x0117]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos5669 : Checked
    (route true [1, 2, 4, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081717080c0f1708090a0d171f091717080917081f172f090b172708091708270f0827090a0d080b,
    0x09080f0f0f08081709171f0817090a0f0f081f0f0f0a0b080f0f08090f1f081f090c0f0f08270f09,
    0x013f17090f170817091f0f090a0d1717]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5827 : Checked
    (route true [7, 5, 8, 3, 6, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170817091f3f0a2f090a371f17090a172708171708091f170a270f0909080a0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5866 : Checked
    (route true [11, 12, 3, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f272f3f0e080c2f272f080c0a2f0b08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5942 : Checked
    (route true [11, 12, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080b37270b271708082f1f170b090b0a272f0a1f17081f170b0b2f0e092f17081f27270b090b0a0e,
    0x011f17081f0b171f081f0b0917170b17170b2f0a0c0827272708]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6158 : Checked
    (route true [2, 7, 11, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127271709091f170b1f090b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6296 : Checked
    (route true [9, 1, 4, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f081f2708271f27080b0e1f0d0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6517 : Checked
    (route true [7, 2, 11, 5, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0917170a0b171f092f270a0b0c0917270a2f1f0a1727081717090a0b0f1f09270f17090a0b0c090d,
    0x012f1727090a1f1f]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6946 : Checked
    (route true [9, 6, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080a0e0d0c17270a170f17090a1f0f0b1737270a090a0d1f0f080e0c08171717081f1708080c0b09,
    0x170f0f080a0f0f080f0f0817090a0f170a0e0f1708170b0f1709170f0808170f0f0808090a1f170f,
    0x012f1f270f080a0c1f17080b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
