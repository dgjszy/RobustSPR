import SPR.N8.Bounds445.LengthPass

/-!
# The quadratic mass and first-contact price in fixed point
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def uLo := max b.u (down b.x b.n)
def uHi := min b.U (min (high b.X b.N) ((b.J+b.N)/2+1))
def sigma := max (sqL (unit-b.uHi)) (unit+b.v-2*b.uHi)
def massFloor := down (sqL (quot (down b.a b.b) (unit+b.R))) b.sigma
def vLo := max b.v (max b.massFloor (sqL b.uLo))

def ratioCost := high (high b.L b.I) (high (high b.wide b.M) b.N)
def massDen := down (down (unit+b.r) b.j) b.vLo
def fromMass := topRoot (cap (high b.ratioCost b.T) b.massDen)
def kappa := min b.J (min b.fromMass (cap b.T b.k))

/-- Lower estimate for the right-hand side of the first contact
comparison, before removing (1-n)(1-M). -/
def contact :=
  let num := down (down (unit-b.w+down keep b.r) b.a) (sqL (unit-b.kappa))
  let den := high (unit+b.Q) (sqH (mixH b.A b.kappa))
  quot num den

def atFirst := sqH (mixH b.A b.uHi) + high (sqH b.Z) (b.V-sqL b.uLo)
def need := quot (down b.sigma b.contact) b.atFirst
def firstU :=
  let c := root (quot b.contact (high (unit-b.m) (unit-b.n)))
  unit-cap unit (b.z+c)

def Mtop := min b.M (unit-quot b.need (unit-b.n))
def Ntop := min (min b.N b.Mtop) (unit-max (root b.need) (quot b.need (unit-b.m)))
def uTop := max b.uLo b.firstU

def project : Cell :=
  { b with
    n := max b.n (quot b.uTop b.X)
    N := b.Ntop
    M := b.Mtop
    u := b.uTop
    U := b.uHi
    x := max b.x (quot b.uTop b.Ntop)
    v := b.vLo }

end Cell

end
end SPR.N8.Bounds445
