import SPR.N8.Atlas445.Pos168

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

/-- 1 leaves below the indicated path. -/
theorem tilePos0026 : Checked
    (route true [12, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0109 : Checked
    (route true [7, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0278 : Checked
    (route true [8, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0358 : Checked
    (route true [2, 7, 12, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011717081f0f1f0b08270a0b2f09271f27080f090b0c1f2f17080b0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0445 : Checked
    (route true [3, 1, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0667 : Checked
    (route true [12, 9, 0, 8, 5, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f170b170b37272708270908371f090b0e171f081f092f0b2727081f172f082709080b0e0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0895 : Checked
    (route true [1, 10, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170a170f0a27092f3f0b1f17080a1f1f090e0d0c171708170a27170a1f092f0e0c082f0f0927080a,
    0x01170f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1286 : Checked
    (route true [3, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f0817171f270808270d1f09172709080e0c1f0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1302 : Checked
    (route true [9, 1, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081717080f0f0809172708270d3727081f0d08171f08090a0e3f0d370b2f271f0837090a1f0d080c,
    0x012737082f081f37]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1341 : Checked
    (route true [12, 0, 1, 11, 13, 5, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f1708170e092717083f1f08272f080b090a0c1f1f08170827271708170e090a1f0f17090a0c0e,
    0x011f1f2f1f0808092f271f0f0808091717080b0a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1351 : Checked
    (route true [4, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f09272f09170f090a0b1f0c2f0e1708]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos1495 : Checked
    (route true [5, 7, 3, 9, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f090f0e0f082f0f08170e17080b2f0f09170e0f080a0e0c0f0f080f0f080f0f080e0c170909,
    0x0e1f0f08270e0d2f2f08091f0f0808270f2f0f080e0c17080b170f0e17090f08171f0f090c1f090b,
    0x01370f0a17091f0b171f0d2f0b170f0e0a0f080e270f0f08]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1727 : Checked
    (route true [13, 3, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717170f080f081f170827080d0e0f0b0c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1784 : Checked
    (route true [1, 4, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c0e37170a2727082f0a0b1f17081f1708170a0b1f0c0d2f17081f0a1f081f0f081f0a0d170c0e08,
    0x011f1f0b1f17090a2727093f0a0d2f0c171f08271f2709080b272f270a0b0d1f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2080 : Checked
    (route true [1, 5, 0, 2, 10, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f081709]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2372 : Checked
    (route true [10, 9, 1, 0, 1, 0, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f0f09090c0b0f0f0f08090f1f0f08090c0f0f0f08090f1f0f08090c0b080d0d1f0a092f0a0c,
    0x0f17090f0f090b0f17090f0f090b08170a0d0d092f0a0f0f0f0f0f0f09090f0f0f09090c0f0f0f08,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2619 : Checked
    (route true [5, 10, 8, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09080a1f2f170a170e090e1f272709272f2f0a0b2f0c08092737170f08082f0e090a2717080e0c,
    0x0127270a172708091f27081708083f2f17090b1f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2821 : Checked
    (route true [6, 12, 10, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09090b0a2f0f0e1717090f0e1f0f081f0c270e0d0b270f080f0e0a082727270f08081f2f080a090c,
    0x0117370917170817170e09273f170e090d0b1f17082f1f17]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3575 : Checked
    (route true [4, 5, 7, 5, 3, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f092f0b1f0809172f2f08270a090a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3850 : Checked
    (route true [11, 5, 5, 3, 7, 2, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d1f081f17270d090c092f080b2717270d172f0d172f0d0c0b092f080a0e091f1f092709080d0e,
    0x01272709271f27092f2f090a1f2717270d1708091f17]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4014 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f0d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4215 : Checked
    (route true [6, 11, 5, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f1f0a091727090c0d0b1f0e0917171f090908172709172709172f09370a0b09171f0908270e0a,
    0x012f2f0a2f270a2727092f0b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4222 : Checked
    (route true [6, 11, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b270e2f08271f0a1f1f09370a0b2f270a080927272f090b2717081f170a0b091f171f0909080a,
    0x011727093f2f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4440 : Checked
    (route true [7, 9, 3, 1, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f090b372f090a2f1f091f17090a091727090e0c2f17082f091f17091f1f090a0c2f0d1727090e0d,
    0x0127270a271f0a0a1f1f0a0937270f08090e2f27]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4565 : Checked
    (route true [5, 10, 1, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a1717081f17080a0c2f370a37270a0c0e37370a08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4795 : Checked
    (route true [10, 8, 2, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f0a0c172f090e1f17081f1f080a1f17080c1f17080e083f0f1f090a2f0c1f270a082f1f080e0d,
    0x011717092f1f080a]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5474 : Checked
    (route true [10, 8, 6, 2, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a171f080f17080a1f170a371f0a080b171f08172f080b09170f0a37170a0b170f0a090a080d0c,
    0x0f0f0a09170f0a17090a08270f09170a0f1708090f0f0a0f0f0a0b0f0f0a09080f0f08170a0f0f08,
    0x010f0f0a0f17081f0a08171f0b0a0f0f08170a0f0f0a0a0f0f0a170f0a0b]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos5575 : Checked
    (route true [13, 4, 5, 3, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08271f17090c17170e0f0f080f0f080e0c171f0f0f080e090f0f0f08170b091f27080e0c0d080b09,
    0x090f17080e0c0d170f080f0f080e171f170a090c370f0e170f081f0e0a2f370b171708270e0a0c0d,
    0x012f1717081717080b0a0f0f080f0e170f0f080a0c0f0f080f0f080f0e0a0f0f081f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5765 : Checked
    (route true [7, 11, 2, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717090f17080f0a0f0f090f0f080a0c0b172727090b0a0d170f09170a0f0f081f0a170f090a0b09,
    0x01171f08170a0f0f09170f090c170f090a0b]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5915 : Checked
    (route true [8, 9, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01171f3f0e1f0d2f0c09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6075 : Checked
    (route true [12, 0, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x271f092f170808090b0a17270927272f09090b172f09080e271f0a2717081f1f081717080a0b090c,
    0x011f0f1708092f08171f1f09170f082f0b08090b171f170809171708]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6115 : Checked
    (route true [9, 4, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f17082f172f08081717080e270b37171708270b171f083708171f080b0d090809]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6184 : Checked
    (route true [10, 0, 4, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012717082f0a3f37270a0937270a0d0e2f17081f0a0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6347 : Checked
    (route true [13, 12, 10, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f27271f081f2f1f080a09370d3f080e172f1f370a0e2f0c090c0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6417 : Checked
    (route true [5, 0, 9, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f2f0a092f0c370e1f2f3f0b09271708270b0a2f2717080a0c27370a1f0c0e0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6728 : Checked
    (route true [12, 10, 1, 0, 9, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x172f091f27081f0b1727091f2f090b0c1f1f27090a0d09080a270f08171f3f0b091f080a270e0e0c,
    0x011f1f2f092f271f1f090a0c080a271f1f270b090a0e17171f08091f37172f090b09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6963 : Checked
    (route true [11, 5, 1, 3, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01270f0f080f0a0a1f0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
