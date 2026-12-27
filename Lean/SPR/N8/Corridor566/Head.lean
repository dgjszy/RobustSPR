import SPR.N8.Corridor566.Scene
import SPR.N8.Corridor566.Distances

/-!
# The early chord and the normalized toll
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene

variable (D : Scene)

def gain (t : ℝ) :=
  (D.s-t)/(D.s-D.a) * ((t-D.r)/(D.a-D.r) * (D.a/t))

def toll :=
  (1-D.η)*(D.c-D.a)*D.gain 1/((1-D.c)*(1-D.a))

def upperCost := D.H 1 / (D.g*(D.k-1)*(D.n-1)) * (1/(D.π-1)+1/(1-D.a))

def alpha := 1-(1-D.η)*(1/(D.k-1)+1/(D.n-1))

/-- The two weak-root prices and the two estimates using the same
upper odd amplitude. No endpoint is moved in deriving these. -/
structure Head : Prop where
  half : 2*D.r < D.a
  ab : D.a*D.b < 2*((D.a-D.r)*(D.b-D.r))
  last : D.a*D.b < 2*((D.a-D.s)*(D.b-D.s))
  chord : D.gain D.b * ((1-D.b)/(1-D.a)) < (D.c-D.b)/(D.c-D.a)
  cost : D.toll < D.upperCost
  slope : D.upperCost < D.alpha

end Scene

end
end SPR.N8.Corridor566
