import SPR.N9.SingleCalc.Ceiling

/-!
# Two even-width readings and one late odd-width reading

The affine lower estimate for Z uses the arithmetic mean of Z and Z−M.
For the additional estimate one may assume Z is below the indicated cut.
-/

namespace SPR.N9.SingleCalc
open Dyadic

def fall (t a : ℕ) :=
  divD (mulD a (sqD t)) (mulU (compU a t) (scale - t))

def reserve (m y : ℕ) :=
  let t := lo scale (m + y)
  let w := rootD (sqD m + 4 * mulD (sqD y) (sqD (sqD (scale - t))))
  hi (divD (y + m / 2) (scale + 2 * y)) (lo t ((m + w) / 2))

structure Volume where
  ri : ℕ
  rx : ℕ
  K : ℕ
  m : ℕ
  z : ℕ
  j : ℕ
  h : ℕ

def volume (v : State) (f : Early) (l : Ceiling) : Volume :=
  let ri := fall v.i f.a
  let rx := fall v.x f.a
  let K := hi v.K (inc l.k v.x)
  let m := hi (hi (hi v.m (inc (mulU f.I (scale - ri)) v.x)) (inc l.N v.x)) (hi K rx)
  let y := mulD (rootD v.d) (lo (mulD v.x (scale - v.x)) (mulD f.X (scale - f.X)))
  let z := hi (hi (hi (hi v.z m) (rootD rx)) (divD rx v.M))
    (hi (reserve m y) (inc (mulU f.I (scale - rootD ri)) v.x))
  let j := divD z (2 * scale - z)
  ⟨ri, rx, K, m, z, j, hi (hi v.h (m + j - scale)) K⟩

def passVolume (v : State) (p : Volume) :=
  Nat.blt p.ri scale && Nat.blt p.rx scale && Nat.blt p.z scale && Nat.ble p.m v.M

end SPR.N9.SingleCalc
