import SPR.N8.Atlas445.Pos092

/-!
# Kernel checks of 765 closed cells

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
theorem tilePos0024 : Checked
    (route true [2, 11, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0149 : Checked
    (route true [8, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0361 : Checked
    (route true [3, 11, 13, 9, 7, 12, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0c272f082f0e1f17080c0e0d171f0b0f17080f0e0c17270b171708170e0c0d0a081f1717080809,
    0x0b27090c1f2f0b0a1f170b0f0f08172f0e0b0c171f1f080b2717080c0e27170b1717081f1f0f0908,
    0x01171f08270b271f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0412 : Checked
    (route true [11, 9, 8, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01171f272708170b08092f272f2f2f0e0c08090d]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0936 : Checked
    (route true [7, 11, 7, 9, 8, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f27090b270a1f172709270a0b1f27090a09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1019 : Checked
    (route true [3, 7, 8, 4, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170f08090e1f1708170f0809271f080e0c0d2f170a3f091f270b270a1f0f081f090c2f27090e0d0a,
    0x010f0f0817090f0f0817090a2f1f090e170f0837090c1f1708170f08091f0f080f0f08090a170f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1322 : Checked
    (route true [6, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f37083f2f09091f27081f092f2708170c270908370e27171709080f171f0808090b0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1657 : Checked
    (route true [13, 8, 3, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717270808]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1686 : Checked
    (route true [7, 12, 6, 10, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127170b1f091709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1960 : Checked
    (route true [3, 7, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2040 : Checked
    (route true [11, 12, 8, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08170f080e370b0917170f08170b091f1f0817080e0c0a0d082f270927271f0f080a1f0e09080e09,
    0x170e080917270f0f080e270b09270f0f08170b170f080e090c0a17172f0e1f1f0f0e080c091f0f17,
    0x01172708171709171f27]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2235 : Checked
    (route true [3, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2355 : Checked
    (route true [5, 7, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b2f1f080d2f1709270a27170a081f17080e2f1f0a270a27092f17081f0a080b371f080d0c1f09,
    0x01370f093708271f080a2717080f092f1f0808272708]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2567 : Checked
    (route true [0, 2, 13, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270a1727092708370a270e271708270a0c2f1f082f0a1f0e0d0b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2609 : Checked
    (route true [2, 13, 11, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f081f170827083717080e0c271f080d0b2f3f2f0a0c2f0d1f092f2f2f0a080b09271709270d08,
    0x011f17092f081717081f17080a2f1f081f080e0c2f1f080d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2739 : Checked
    (route true [6, 0, 3, 12, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e080f2708090b271f27170a0b080f2f08090a271f09170f091727082709080b17270837090a0c,
    0x010f271709083709272f17091f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3031 : Checked
    (route true [13, 5, 3, 8, 2, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f1f08092f0f080a1f1f093f370a271f0a080e27372f1f0a090e0a0c]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3144 : Checked
    (route true [9, 4, 7, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1727080a1f0d1f1709090a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3278 : Checked
    (route true [9, 6, 1, 7, 5, 6, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x2f0d0927080937082727172f0d090937080c2f2717370d092708093f082f2717370d090937080c0b,
    0x01271f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3651 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3792 : Checked
    (route true [0, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0a270a09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3897 : Checked
    (route true [0, 1, 11, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f08272f080b1f0a2f0d1f0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3922 : Checked
    (route true [2, 7, 1, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3959 : Checked
    (route true [10, 9, 1, 7, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0f0a08170d0f0a0f0a08090f1717370d0d170a2708170a1f0d170f37090f0a081f0d0f0a08090c,
    0x010f1717370d0d170a2708170a1f0d17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4088 : Checked
    (route true [0, 3, 1, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f08091717082f2709092f1f08372f08090b0a172f1f08090c1727090e2f1f37090a1f0e0d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4396 : Checked
    (route true [13, 5, 3, 8, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270b272f091f0b09080f1f090c1f27092f2f0909371f1f090b1717091f2f080b09080f17090c0a,
    0x012737091f0b171f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4409 : Checked
    (route true [6, 4, 5, 3, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f091f08271f082708091f27080b271f09270b1f2f09082f17081f0b27270908090a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4427 : Checked
    (route true [6, 4, 5, 8, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0f08270b092f2f0f080a0f08171f09271f090b3f08090a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5214 : Checked
    (route true [11, 3, 9, 1, 7, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37170a092f080c0f37170a090f0f0f09170a090c0b2f080d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f2f170a092f080f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5238 : Checked
    (route true [3, 1, 9, 0, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27270a170a0c370b08270a092f0a0f3f270b0f0f2f0d090f27170a0f0a090c370b08270a092f0a0c,
    0x010f2f270b27270a170a]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5338 : Checked
    (route true [7, 11, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x092f080d170a3f0d170f0f27090f0f2f09090c170a0937080d170a3f27080d0b0c1717270d0d0a09,
    0x0117270f3f090c2f08170a370d2f0f27170a092f080c170a3f0d0b170f0f37092f08170a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5428 : Checked
    (route true [12, 2, 11, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0f090f0908]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5811 : Checked
    (route true [9, 4, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0f17080f0f080f090a08090f1f080f0f0f08090f1709170b0f0f0b0c0d081f1f0f0908090b0e,
    0x090b0f1f080f0f090a0f0f080f0f090a0f0f080f0b0f0c0f0f080f0f08090f0f080c0a0d08170f0f,
    0x010f0f080f17090a0f17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6082 : Checked
    (route true [12, 0, 1, 9, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01171708172f080f17082f1708081717080e0a091f2f080b1f1f1f08370b090c]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos6537 : Checked
    (route true [5, 3, 9, 0, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090c271f1f27090b092f17271f08090b0a1f1f0a2f17080a0827270f081f0f080a2f0f080e090c0e,
    0x090b171f17080b0a270f27090b1f0f1f090b0a0d171f17080b27270a0a0817171727080b271f0a0a,
    0x011f0f1f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6652 : Checked
    (route true [12, 4, 7, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171708270b170f0a091f0b2f0f09270b2f0f091f1f0a0b080a1717081f0b271717080b0a0e]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6749 : Checked
    (route true [0, 4, 12, 2, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17170a171f09270a090d0f1f09270f080a0e0d0c0b0917172f090b270f1f081717092f0a0c0b090a,
    0x1f08270a0c0b271f0a171f090f17080a171f090f0f090a1717090f0f080a0e1f170a0f2708170a09,
    0x0127172f0917]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
