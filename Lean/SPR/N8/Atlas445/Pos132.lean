import SPR.N8.Atlas445.Pos126

/-!
# Kernel checks of 776 closed cells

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

/-- 16 leaves below the indicated path. -/
theorem tilePos0423 : Checked
    (route true [1, 7, 3, 13, 9, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f270b370b1f1f0b0a2f2f270e081f3f0e0b2f2f0b27270b0b0d2f370b0a0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0629 : Checked
    (route true [9, 8, 3, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091f271f2737080c170b08091f2708171f171f080c082f1f0927170817170b2f0e0c080a090e0d0c,
    0x01271f2f08083f27171f2708080c1727083f170f08270b0c080e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1034 : Checked
    (route true [2, 5, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f08172f170b0b270d2727090c0f0827170f08170f08091f0d0b0f2f0b0a1f1f090c270d0f08090b,
    0x012f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1055 : Checked
    (route true [1, 0, 4, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x17091f0f08091717090f0f09091717090c0e0d0f0f0a2f091f1f090c0f0f09370a2f1f090c0d0a0b,
    0x013727092f27090a0f1f082709170f08170f08090e17]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos1230 : Checked
    (route true [0, 1, 0, 4, 5, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f2f092f0b0b270a0d0d092f0a0c0d0f0f080f0f2f09090d0f0f081f0f2f090d0d2f0a0c0b2f0a09,
    0x2f090b1f0a0d1f0a0d090f0f0f0f0f0f09090f0f0f09090c0f0f17092f0b090f0f17092f0b090c08,
    0x010f0f0f080f0f0f0f0f0f09090f1f0f0809080f0f0f09090f1f270809080c0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1232 : Checked
    (route true [8, 0, 4, 5, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1307 : Checked
    (route true [13, 4, 8, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1420 : Checked
    (route true [5, 7, 9, 1, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a271717080837090b271709271f080b0e1f2f0917170827090a1f17080f0f08090b1717080e0c,
    0x011737082f09172f080f0f081f0d1f0e080f0f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2083 : Checked
    (route true [12, 0, 2, 10, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f2f0927090f1f081f090a0e0f171f08080f1f08090f0f1708083f090a17170837090e0c270f0909,
    0x010f0f08170b2f090f0f0f0f090b080f0f08090a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2087 : Checked
    (route true [6, 4, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727272f0817080b09]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos2263 : Checked
    (route true [4, 5, 8, 10, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17272f0b090c171f08172708170f3708090a0c0d08090b17170b1f17080f1f082f0f08080b090e0a,
    0x080f0f080a0f0f080f0f080a090f0f082f0a0f0f0a0f0f08270a0c0d081717080f0f080f0b0f0f08,
    0x013f0f0f080f0f08170b082f27171708080a0e090f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2384 : Checked
    (route true [4, 10, 0, 9, 1, 11, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0b170a090d0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b0d170a0908270a090d,
    0x010f3f080f170f090d170e0f0a0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f0909]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2464 : Checked
    (route true [2, 7, 13, 5, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f09271f090927272709170e0b27272f080b09081f1f090c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2669 : Checked
    (route true [7, 3, 1, 13, 9, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270837090e0c270f27080a2f09370f170817090a0e2f1f091f272709082f090a27171f08090e0c0d,
    0x01170f0f0a0f0f080e081f091f0f27080f0f080f0e0a080f1f080917]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2917 : Checked
    (route true [10, 7, 2, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a271717080b270a2f2f08270a0c0e09171f09270c1f0a271f0a0e1f27080f0a2f27092f0a0e090d,
    0x0127370b170a1727091f0a0c2f1708270a2717080c0e37270b17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3042 : Checked
    (route true [12, 3, 8, 2, 4, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a170f0a0f0f0f0a08170f0a0a0c0f0f08170a0f17080a171f17090827090f1f0817090a0c0e08,
    0x010f1f080f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3382 : Checked
    (route true [8, 4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3583 : Checked
    (route true [7, 11, 2, 5, 7, 10, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f090a0b0d17173f2f09272f1708090a2f27092f08273f090c3737093f081727090c0a0b0d0d09,
    0x01270f1f09170a172f1f0809]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3655 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3752 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4121 : Checked
    (route true [6, 4, 5, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1708]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4381 : Checked
    (route true [6, 11, 12, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371727090a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4438 : Checked
    (route true [2, 3, 1, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f270a27081f0d1f27091f17090917170908370d0c3f0e0d2f170827091f1f0f08090c270e1f0d08,
    0x011f0f081709270f090a1717090e1f1f09370a1f0f08270a09270f080e0c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4472 : Checked
    (route true [8, 3, 7, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717081717270909271f270a09080a170f171f09090a0c0f172f0a0a0d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4771 : Checked
    (route true [10, 8, 6, 9, 4, 5, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f0a2f27091f27080a081717091727080a1f1f092f27080a1f1f0a0c080d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4833 : Checked
    (route true [7, 12, 3, 2, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09270a1717092f0a092f2f091f1f090a271f093f0a090827271f0a09172f09172709370a09080c,
    0x0117]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos4904 : Checked
    (route true [4, 7, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0f0f09090f0f0f09090c09270a080f1f1f08090b1f0a0d091f0f092f081717080a1f0d0f090a,
    0x0d0a1727080f0f090a1727091f0f090a080b2f0f0a0f0f0f0f09090f0f0f090f0a2f0b090c0f0a09,
    0x010f170f090a1f0d170f092f0f09081f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5008 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a0937080f173f0d170a0937080b0c0d170a0937270a080d170a173f2f082f0d2f08090d,
    0x01170f170f17372f080d170a0937080f173f0d170a0937080b0f173f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5511 : Checked
    (route true [4, 9, 5, 3, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708272727090b1737090809]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5660 : Checked
    (route true [13, 5, 10, 8, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f1f090a170f0b0f0f081f170a0e0a0f0f080f0b0f0f0a1f170a080a090c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5664 : Checked
    (route true [0, 1, 2, 11, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171709170a0f0f082709270a170f09170a170f0f080b1f093f0e1f0f080a0c0d17080b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6152 : Checked
    (route true [9, 12, 7, 3, 1, 11, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b2f1f1f080b370a09082f1f082f0a2f271f080b2727090a093f1f2f092f0a09080c2717081f0c0e,
    0x012f370b270e1f1f0b0a2727092727080b1f170b0a09272f170a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6187 : Checked
    (route true [10, 7, 4, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f370a37270a272f0817170a0908370c1f2f081f0a0a092717172f0809171f090a090d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6203 : Checked
    (route true [4, 13, 12, 9, 10, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f091f1f17082f1f0a0e1727090a0b09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6542 : Checked
    (route true [10, 9, 7, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117172f082f0a09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6574 : Checked
    (route true [13, 11, 5, 3, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f092f0b0d2727091f0b0908270b3f172f0809270b1f2f082f0a2727090b171709270a2f0b09080a,
    0x011f1f093709171f091f0b17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
