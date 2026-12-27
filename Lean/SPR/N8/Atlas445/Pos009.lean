import SPR.N8.Atlas445.Pos003

/-!
# Kernel checks of 789 closed cells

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
theorem tilePos0186 : Checked
    (route true [7, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0274 : Checked
    (route true [7, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0584 : Checked
    (route true [5, 9, 7, 11, 13, 3, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f0b271f0f09080c171f082f0a1f0f080c0e1f0f17081f090e0f1f0817091f270f09080e0c0b09,
    0x01371f1708081f1f0827080c271f17081f0c090e1f3727170f080c0e090b]) (n := 100)
  decide +kernel

/-- 75 leaves below the indicated path. -/
theorem tilePos1196 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d08090c,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0f0f09090f0f0f09090a0c080d090a0d08090f0f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x010f0f0f0f0f0f0f0f090f0f090f0f0f09090a0c080d090f0f0f0f0f090f]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos1320 : Checked
    (route true [9, 13, 11, 12, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082f0e17091717080f0e370b0c1f1f082f0b1f09271f0f08080f09170f090e0c0d170f09170e0809,
    0x0f1709170e0f08170e0c171f0c0f2f170c0e09171f1708090f080e1f1f17092f08091f0e0c0d0f0f,
    0x011f170f080f080e170f0e0f080e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1325 : Checked
    (route true [5, 0, 8, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b27171708082f090a0e371f27081f09081717081f090b2727170e082f090a170f081f09270e0e0c,
    0x011f171f0c170a081f09270b1f1f082f091717082709]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1902 : Checked
    (route true [8, 9, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f08092f0c172f3708091f0c081f17080e]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2069 : Checked
    (route true [8, 3, 13, 11, 5, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e0f0f08080f0f080f080b09170f0f08090f080e0f1709270f080f0827170b0b090f0f090e0c0d,
    0x011f0f080f0f080f08170f0e0b090f1f090f080e170f0f08170b090f082f0e0c0f0f080f0e1f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2100 : Checked
    (route true [6, 11, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08372f091f27170809082727091f1f27082f0809080b09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2275 : Checked
    (route true [13, 10, 8, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f08270f080a170b0e]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2761 : Checked
    (route true [8, 11, 9, 13, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37370a0e2717081f0a1f270a2f08171f1f08090a2717080c0e271708170a271708370a1f0c0e0d0b,
    0x01272f1f0a0e270c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2788 : Checked
    (route true [10, 2, 8, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a1f2f081f27080a09172f090c1f171f08370a1717080e09270c0e2f1f08370e270c0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2871 : Checked
    (route true [8, 12, 13, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f1f080e1f3f0e0b2f0c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3041 : Checked
    (route true [5, 3, 8, 2, 4, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f092f170a17090a0c372f0a27092f2f0f09080a27270a2f0e1f1f0a093f1f0a0f1708090a0c0e08,
    0x01170f090f0f080a2f0f091f0f090a0e271f0a0f1f080a2f1f1f0a08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3072 : Checked
    (route true [3, 7, 2, 11, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0c0e172f0837171f080a0c1f270a1f27082f171f080b0a0c0e091f2f17080a1f1717080a090d,
    0x012f272f0a0a1f1f17080a272f17]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3102 : Checked
    (route true [9, 3, 5, 1, 11, 6, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090908270e0c3f1f0a3f170a09170f08082f0f080e1737092f0a1f2f2709090d173f0d08170e0c08,
    0x0127170a37091f1f081f0a2717090908171f090e171f091f1709091f2709271f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3115 : Checked
    (route true [6, 3, 5, 9, 8, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171708090b0a27171f090b1f27090a08271f272f080b270e091f1f2f09090a372f0a2f1f080a080c,
    0x011f171708091f170a1f170a0927171708090d0b171f093f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3224 : Checked
    (route true [12, 5, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3246 : Checked
    (route true [8, 7, 6, 4, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09090f0f090a271709171f08090f1709273709091727092f1f08270a09080f0f090c0d272f090a0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3317 : Checked
    (route true [13, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3417 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3524 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3799 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3953 : Checked
    (route true [3, 9, 1, 9, 0, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a090f270f0f0f09090f0f0f09090c270d08270f0f0f09090f0f0f09090c270d080b170a090c,
    0x010f370f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b2f0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4247 : Checked
    (route true [5, 10, 8, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f081f0a3f0c0d0b0908172f1f0a092f0d1f2f08371727092f0c0b09080a172f1f0a091727090a0c,
    0x01270f1f09172f08270a0b0927270a271f0a2f2f0a1f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4757 : Checked
    (route true [10, 8, 9, 4, 0, 12, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27080f0f080a2f2f080f0f080a081717081f0a1f1f090e1717081f0a1f27090e080d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4942 : Checked
    (route true [1, 6, 2, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a170f080e0f1708170a0f1708091f1f080e1f1708170a0f08270e080c172f17090c2f080a0b0d,
    0x012f17081f0f1f081f0a0c3f0a171f1f090c0f0a080b27271f081f080c170a0f1708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5097 : Checked
    (route true [10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f0d2f08170a0937080b0c0d170a093f1f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f0d2f08170a0937080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5362 : Checked
    (route true [11, 7, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f2708081f1f0b0a1f2f08171f0b0a0e271f081f1f082f090a1f1f08272f0b0a0e0d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5387 : Checked
    (route true [11, 10, 1, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0827092f27080a]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos5642 : Checked
    (route true [12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a0f0f080f0f080a0b080f0f090f0f080a0f0f08170a0f0f0a090b0f0f080f0f0a0b080a0c0e,
    0x170f08170b0f0f08080f0f080f0f080a0f0f08080a0f0f080f090f0f090a1f0f0f080a0f0f0a090b,
    0x010f0f08270a170f0f080f0f0a090e0f17090f0f08090a0c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6085 : Checked
    (route true [3, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01371f2708272f37170b0827170b272f1f0b080e0d090c170b08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6322 : Checked
    (route true [9, 11, 1, 5, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01372f1f1f080a270d272f080b091727081f370a09270d272f082f270809370d0b08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6571 : Checked
    (route true [6, 4, 5, 3, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f2709092f0b17270908370e1f270b3f1f0b092f0e1f2f09080a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6655 : Checked
    (route true [5, 4, 7, 10, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x172f091f27093f170a090b081717092f1f08170f08090b2717081f37090b080a1727091f0f080a0e,
    0x013f2717082f0a0b271709171708170a0b09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6832 : Checked
    (route true [10, 9, 1, 7, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f270f0a1f0f0f090f0a0b0827370f0a0c271717091f0a0b080d0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
