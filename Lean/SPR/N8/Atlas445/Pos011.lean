import SPR.N8.Atlas445.Pos005

/-!
# Kernel checks of 781 closed cells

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
theorem tilePos0202 : Checked
    (route true [8, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0441 : Checked
    (route true [10, 9, 11, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b0c370f1f080b09171f0b1f090a0d270f0827170f080b0c170a081f170f090b270a1f0e1f080e,
    0x010f0f0b3f170f080b0c17170b0a171f0b170a09171f0b170f082f17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0501 : Checked
    (route true [11, 5, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x37170b0b2f3708171708270a091f0e2f271f09270b080b0e1f2708270b3f27091f2f0827090b0e0a,
    0x01171f08270b1f170b1f27083f0b080c372f0b0a271f0b2f0a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0547 : Checked
    (route true [5, 0, 9, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e0a1f090f080f270e0f090b1f0f090f0e2f0a17092f17090b0c1f2f0b271f090b170f090c0f080e,
    0x011f1f170a0e17082f0f0b1f170a0e1f080c1737]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0623 : Checked
    (route true [13, 10, 13, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1709]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0676 : Checked
    (route true [4, 10, 7, 10, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0b08270f0b271709081f1f080c17270f0b080d0f0b270f0808091f0f08170f08090f0b17080a0d,
    0x08081727090a17370a0f0f091f0a171709080d170f080a0f0b1f080937271f2f09090a170b270f08,
    0x01172709170b2717]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0910 : Checked
    (route true [8, 10, 0, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f081f0f08090e371f270909272f0f08090e2f0c0d3727092f270a0e1f37091f2f090e170c0d0a,
    0x0117170917170909]) (n := 100)
  decide +kernel

/-- 66 leaves below the indicated path. -/
theorem tilePos1153 : Checked
    (route true [9, 5, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0f0f0f09090f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090a0c0d080a0c0d0908,
    0x0a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f09090f,
    0x09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f0f0f090f0f0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1456 : Checked
    (route true [8, 7, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x37080c1f1727081f0c090e0a1f27170b2f0c092727080e272f1727080b09271f080c3727080e0a0d,
    0x011f171f08270e270b091f27081f0b27]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1663 : Checked
    (route true [1, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e080d0f0f080f0f0e0f0a0f0f0e080f17080f0b0f0a1f270c0f0a080d0c0f090b1f0f0b170b0a,
    0x170f080e170a271f081f0a1f0f08080c0f090f0f081f0b170a170f081f1f0e0b1f17080a0c0f090f,
    0x0117]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2136 : Checked
    (route true [11, 5, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08170f08170f080e0c1717080f0f0817080a091f0f0f08090b170f080f09170f080b0f080e]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2146 : Checked
    (route true [7, 1, 3, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f270f0b0e2717091f0f0b0f1f081f0b0e0f1708170b271f0b370b0e0d0a0c]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2485 : Checked
    (route true [4, 9, 12, 3, 13, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f0809]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2678 : Checked
    (route true [0, 2, 13, 4, 7, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f0a370e1727082f093f17090a271f0a0e1727091f2f080a370e0c0b0d2f172f080b270f090a09,
    0x011f1709370a0f0f080f09170f090a2f170a0e2f1709170f090a1f1f090e0c0b1717]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2759 : Checked
    (route true [3, 1, 11, 9, 13, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270a091f17080c0e2f1f090a082f17170837090e1f1f080c1f27080a271f1708091f0f080a080d,
    0x0137271f0a080f270809271f090c171f08270b0a3f371f1f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos2775 : Checked
    (route true [3, 1, 9, 11, 13, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f170b0a2f1f091f17090a0c2f1f1708171f082f0a090e2f17090a1717170809171f090a0c080d,
    0x080a0f27080f17080a0c0f1f090f0f081f080f0f080a0e272f0f0f08170a090e0c081f3f0b0f1708,
    0x010f17080f0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2824 : Checked
    (route true [13, 5, 9, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f271f37083f273f09080a090e17172708090c27272f2708081f37080c090b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3379 : Checked
    (route true [3, 5, 9, 7, 1, 4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b2f083f3f0b2f080c0d170a090f3709080f173f3f0b3f3f0b0c2f080d170a3708090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3403 : Checked
    (route true [13, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3435 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3542 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3578 : Checked
    (route true [12, 7, 5, 3, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3593 : Checked
    (route true [4, 5, 1, 7, 4, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x172f0d0927080937080e2727172f0d0937080e0b2f27172f0d091f08092f082717270d092f080b0a,
    0x012f2f27]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3619 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173727082f0b0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4100 : Checked
    (route true [6, 4, 12, 7, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270a371717080b091f0e1f170827270909170e0a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4320 : Checked
    (route true [10, 2, 13, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f092f2708082f0e2f27091f1f08270a081f27092f270808270e0d09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5050 : Checked
    (route true [3, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a0937080f173f27080d170a0937080b0c0d170a09371f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a0937080f173f0d2f08170a0937080b0f173f2f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5248 : Checked
    (route true [3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f080b2f080f3f092f080f172f0d092f080b2f080c0d170a093f080d170a3f270d2f080d,
    0x01170f17172f0d27080f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5531 : Checked
    (route true [12, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0809170f09171f080f17083f090b08270f0f080b090a1f27080f1f08090e0f17082f082f1f09090c,
    0x010f0f1708080f0f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5585 : Checked
    (route true [12, 8, 11, 9, 0, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080a2f080f0f080f1708090f1f090a0f0f0817170f080809171f0917080c1f171708090a0e0b,
    0x01271709]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5848 : Checked
    (route true [1, 2, 5, 4, 8, 3, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f090f0f0817170a0a0c0f0f080f0a0f0f080f0f080a0b08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6436 : Checked
    (route true [0, 2, 4, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a0e0d170f08170a2f0f080f0f080a0e0f0f081f0b1f0f08170a0c270f08270a3f1f0a0c0e0d0b,
    0x01170f0a0f0f0a0e270f081f0a27]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6452 : Checked
    (route true [2, 11, 13, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f08170a170f081f0a0b271f1f09091f2709370a0b0d1f170a270f0a0b08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6703 : Checked
    (route true [2, 0, 13, 4, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370f0a0f0f0a170f080f17090f0f080a0e0d0f0f080f0a172f0f080b0f0f090a1f0f0a080d0e0c0b,
    0x010f0f0827172f170a090d0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6891 : Checked
    (route true [4, 6, 2, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01271f0a1f3f2f0a0b1f27090a092f1f0a08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6962 : Checked
    (route true [9, 4, 5, 1, 3, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x270a0f0f0f090a1f1f0f080a0e1f0f0f090a2f0b1f0f080f0f080f0f08090a0e0d0c09080f27090b,
    0x0117170f17080a0c0f0f080f0f081717090a0c090f270a371f0f1708090a0c0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
