import SPR.N8.Atlas445.Pos174

/-!
# Kernel checks of 701 closed cells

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
theorem tilePos0229 : Checked
    (route true [12, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0353 : Checked
    (route true [4, 13, 9, 7, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717092f170e27370d270a08170c3f090b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0530 : Checked
    (route true [4, 5, 9, 8, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e1727370e270c0b0a1717091f0817270f080b0d1f0c171f170f080b170c0b0a271717090a0e090b,
    0x011f2f0f08091717081f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0658 : Checked
    (route true [3, 7, 2, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0679 : Checked
    (route true [1, 2, 3, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f371f0b2709170b08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0749 : Checked
    (route true [8, 11, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0794 : Checked
    (route true [8, 9, 7, 6, 11, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f2f09080c0d2f1f0b170a372f17080b2717080a37370b170a092f370b270a271f08270b090d0c0b,
    0x011f1709170a271f17090b270a271f09080c272f0b170a3f1f17090b370a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1371 : Checked
    (route true [4, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17091717092f09272f090d0b3717090a270c1f081f0e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1429 : Checked
    (route true [1, 0, 2, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717092f0e1f0927270a270e1f09371f09270e0c0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1625 : Checked
    (route true [12, 0, 3, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f171f0e0f0b1f0f17080e0f0b170f08270e170b0e0c09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1750 : Checked
    (route true [1, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01273f17092f171f080b1f090a08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1814 : Checked
    (route true [5, 7, 4, 2, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x172f082f270b0b2709271f0b0a0e2f2f270b370a0e2f090d080c1727080a0f2f0f0a080f0a0b2709,
    0x01271f170b170a083f170b2f170b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1871 : Checked
    (route true [12, 2, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a0e170b0c271f1f2f08080a1f091f0b2737170b082f17091f27081709080a370b27270a090c08,
    0x011f2f092737370f1f09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1944 : Checked
    (route true [1, 10, 9, 13, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372f1f0e1f0b1f17091f0b2f0e0c0827170b2f270b3f0e3f1727080b270e0c080d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1983 : Checked
    (route true [3, 11, 12, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f272f170b0d3f09080e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2023 : Checked
    (route true [6, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27082f091f09172708170f082f0c170e0f0f08170c1709170e0d08170f08090f37081f091f090b0a,
    0x010f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2099 : Checked
    (route true [4, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082727092f0e1f2f1f0809081f1f09171f17081f3f0b0d0908371f080e0b09]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2803 : Checked
    (route true [5, 10, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708082709172f0817090a0c270f0e271f0a2f0d0b17080f090f0f08170e0a2f170f090e0c0f0808,
    0x37270a27093f2f0a1f0f080e1f27081f090d0b080f170809371f0f0e170f08170e0b082f090a171f,
    0x01172708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3179 : Checked
    (route true [12, 10, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3326 : Checked
    (route true [3, 11, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d170a093f080f3f2f08170a0937080b0c0d170a090f3709080d170a1f3f270d2f08090d,
    0x01170f170f173f0d170a093f080f3f2f08170a093708]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3743 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37080b0f172f0d2f08170a0937080f3f2f080937080b0c0d170a0937270a080d170a173f2f08090d,
    0x01170f170f3f2f08170a0937080f3f2f0809]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3917 : Checked
    (route true [11, 9, 7, 1, 10, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0937080d170a3f0d170f173f172f0d0b3f172f0d0b0c2f080d170a093f080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c0d2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3939 : Checked
    (route true [2, 0, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4035 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4187 : Checked
    (route true [11, 13, 5, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a090d1f171f080d2727080b272f0a09082f1f1f0827080e371f080a3f2f0a0b271f0a270b090a,
    0x01272f1f2f0d2f080e27]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4536 : Checked
    (route true [0, 12, 1, 3, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0809271f082f092f27090827272f08083727080d0b3f27082f27080b090a1f1f092f1f17080a090c,
    0x01171f081f17]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4545 : Checked
    (route true [4, 0, 12, 3, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f082f0a171f080f0a1f2f0837270a082f27081f1f08080d0e0c0b2f27082f0a092f3708270b0a,
    0x01271f08370a3f270a081f1f0a271f08080d]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4557 : Checked
    (route true [0, 9, 4, 7, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f080a370c272f0a2f2727080a0e0b3f2f0c0d372717080a2f2f0a0b271f080d09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5573 : Checked
    (route true [12, 7, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090f0f1708080f090a2f1f170b080f0f08090f0f091f170f0a0b080f0f08090f17081f090e0a0c,
    0x01370f0b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5631 : Checked
    (route true [6, 10, 8, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f090917170a1f1f091717090e090b172f091f170a1f170a0e0b080a371f1f082f27080a090c0d,
    0x0117170f080f0f080b09170f081f170a0f1f0908090a2f1f17081717080e1717080f17080e0b091f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5906 : Checked
    (route true [9, 1, 10, 4, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x08270b1f0c172f2708270e091f271f08370e092727080b0a2717080c08171f2f170b0809170c0d0e,
    0x012f3f080f0b270c271f1f2f0909]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6020 : Checked
    (route true [8, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0117372727170b1f0d08170b0c09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6149 : Checked
    (route true [0, 3, 1, 11, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f1f1f17080b2f0a092f1708270a1f08270d0c0f1f09170c0d1f2f090a1f0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6265 : Checked
    (route true [5, 10, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0a0c090b1f1f090a1727091f171f091f0a0c0b1f0d1f0a080c1f2f2f0f2f170a0b0c1f0a090c0e,
    0x01171708170a1f27083f270f1f09]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos6711 : Checked
    (route true [0, 1, 13, 4, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090c1f1f0a080a0e0c270f2f0a1f1f0f17090a0e171f0a271717090a0b2f0f0f0a0b080e0c0a0d0b,
    0x0f080a271f1f0a090e0d0c0a0f0f0f080a1f170f0917080a0f0f080f0b17170a271708270f0f080a,
    0x010f1f0a0f0f0a17170a271f170a090e170f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6793 : Checked
    (route true [4, 5, 2, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012727081f2f091f2f092f0a090b3f0a272708272f092f2727090b090b370a08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6860 : Checked
    (route true [9, 4, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a090a27270b1f2f271f0a0b090a0d080e2f170b173709270f0f08170f080e1f0c3f0b09080e0b09,
    0x011f170b17170817170837080a0f17081f0b0f1f081f2709090a2f0f080f170f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
