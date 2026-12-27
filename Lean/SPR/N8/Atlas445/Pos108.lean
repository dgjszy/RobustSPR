import SPR.N8.Atlas445.Pos102

/-!
# Kernel checks of 787 closed cells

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0060 : Checked
    (route true [2, 4, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0119 : Checked
    (route true [7, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0663 : Checked
    (route true [11, 9, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x3717080f0f17090a0f0b17080a271f17081f17081f090c0f080a0f0b0f08090d0f0b27170b2f0a08,
    0x010f0f0f0f0f09090c0f0b0a0f1709170f17080c0f0b0a1f0809170f0a08]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0760 : Checked
    (route true [8, 10, 12, 4, 9, 8, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b090b0f1f0f080b0a0c1f0f08270b270a2f2709270a27082f1f0b37080b1f1f0f080b0a0c0d0e,
    0x0f0b2f1f0b0f082f270b17080d2717080b0c0f0f0b0a2f1f0b270a17270b1f0a0f081f2f08170f08,
    0x0137]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0819 : Checked
    (route true [0, 1, 6, 5, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1191 : Checked
    (route true [8, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1685 : Checked
    (route true [0, 12, 6, 10, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1717081f0e3f09081f0f090f17081f0e3709080d0b0f1708170917170f0e082f090b0a0c370f0909,
    0x2709170f27082f27170c080e082f090b2f0f17080c0f09171f2f0b0f09080b0a1737083f09170f09,
    0x010f0f1f080f17080e08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1851 : Checked
    (route true [3, 2, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f1f2708080c0d1f0f09272f1f1f0827080d1f0b0827270f08080a0c09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1995 : Checked
    (route true [9, 10, 0, 12, 4, 8, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080c272f081f272f080e08272f081f1f08270b080c0d2f1f1f2708081f37270908273f080d0c0e09,
    0x012f2f372f090e270b082727091727082f0a1f1f082f0b0e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2117 : Checked
    (route true [6, 4, 5, 0, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17170f080c0f090b1f0a0f0e0f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2139 : Checked
    (route true [6, 4, 5, 7, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f17081709171f0827090c080f1f08090f0f17081f09081f090b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2271 : Checked
    (route true [7, 9, 10, 1, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117271709082f09170f0f080f0b170b080f17080917370f17080b081f1709090c0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2319 : Checked
    (route true [5, 4, 8, 10, 6, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0e272f09271f082f0a2f0e0c3f1f0a091f1708270a082f1f1f1f0808090b272f171f080b090e0a,
    0x012727083f3f271f08080c2f0b092727]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2665 : Checked
    (route true [3, 8, 7, 13, 2, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f081f0e0a0c2f1f2f0827270a081f0e09171f091f08270e0a372f081f0e2717081f0e0a0c0d,
    0x011f1f171f0908091f0f080e170f080f08270e0a2737270f0a08270e091f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2988 : Checked
    (route true [3, 2, 8, 4, 0, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a081f1708270b2f1f083727090b2727090d0a272f09270d271f092f0d0a080c0e27271f08090d,
    0x01170f0f08092f271f17080a1f370a080e0c271717080a1f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos3047 : Checked
    (route true [5, 3, 1, 4, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3708271f17082f090a0e2f272f0927080a08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3604 : Checked
    (route true [9, 6, 5, 7, 1, 6, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x08093708271f172f0d0927080937080c272717370d0927080937082f2717370d092708093f080c0b,
    0x01271f172f0d0927]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3745 : Checked
    (route true [8, 7, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3832 : Checked
    (route true [0, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f371f3f0a27090a0d171f1f080f090a171f09270f082f1f0927080a2f1f17080a090a0d0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3934 : Checked
    (route true [13, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4169 : Checked
    (route true [5, 10, 1, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01370f1f09172709370a0b270c0917172709090a1f1f0f08270a091727090a0e270c]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4324 : Checked
    (route true [6, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f2708093f271f08090a2f0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4801 : Checked
    (route true [1, 0, 2, 4, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c0e0d170f09170f090a1f270a1f2708170f090a0c1f1f082727080a171f091717090a0c0e0d0b,
    0x01170f090f17080a1f1f08171f080a271f081717080a2f27]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4808 : Checked
    (route true [1, 2, 4, 0, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0827090e080f1f081727080a17170a170f09170f090a0c170f0a27091717081717080a0c0e080d0b,
    0x0f0a170f090f0f080a081727080f17080a171f080f0f080a171708270a0e080d17170a17170a1727,
    0x0117]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4838 : Checked
    (route true [10, 9, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170a1f170a09080f17170a090c170f080f0f0a091f1f091717090a0b17371f0a090c082f17080d,
    0x010f1f0917170a09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4862 : Checked
    (route true [12, 9, 13, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080b17090f0f080f090a0e171f081f0a1f1f1f090b171f090a170f0f080b0f17080a090e0c0b,
    0x012f171708170a1717092f0a0c0e0f0f0a17]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4924 : Checked
    (route true [11, 12, 8, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0f0809170a0f0f081f0e2f081f170f080b0a0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4947 : Checked
    (route true [12, 3, 1, 6, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c170f08270f080a171f17080a0f170a0817170817080e170f081f0a1717090e170f08080a0c08,
    0x011f0f17080a0f270a17091717080e0f0f081f0a17091f17090e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5081 : Checked
    (route true [2, 1, 7, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5311 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011717270d0d2f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5376 : Checked
    (route true [7, 3, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170b17270b0a0e27170b1f091f0b0f17081f0a1727080b0a272f081f0b1f1708370b2f0e0a0e0d0c,
    0x012717170b0a0f17080f0b0f0f081f0b0a0f0f08]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5431 : Checked
    (route true [3, 8, 4, 2, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27091f17090a271f0a0d0c270e0a1f170a1f1f0a1f1f0a09170e0c1f0d2f271708270a170d0c0a08,
    0x011f17082f0a270d17170f080b173f0b0a1f1708170f080a09371f0a0e2727090d0c1f17081f0f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5703 : Checked
    (route true [5, 3, 7, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17080f0f08270a0b170f081717080b090a3f2f09371f090a0e171708170f0809170f0837090a0c,
    0x013f270a170f080b1f1708370b09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5863 : Checked
    (route true [5, 3, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127271f27080c082f2f2f091f27081f0e083f27370e080a090c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5879 : Checked
    (route true [7, 10, 1, 9, 11, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080a3f270b270a0d2f1f0a2f0b270a1f27081f27080b2727090a0e3f270b1f0a1f1f08270a0e0d0c,
    0x01171f082f0b1f1f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6484 : Checked
    (route true [10, 1, 4, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f271f080a0e271f17081f0e0a270c2f0e08271f081f371f08090a2717080c172f0a081f2f0a0e0d,
    0x0127271f080a370b1f1f17080a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
