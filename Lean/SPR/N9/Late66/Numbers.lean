import SPR.N9.Late66.Gain

/-!
# Numerical readings determined by the shifted odd polynomial
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Gaps

def t (G : Gaps) := G.g+G.i
def value (G : Gaps) := G.width 1/(1+G.d)
def dot (G : Gaps) := deriv G.width 1/(1+G.d)
def gamma (G : Gaps) (a₀ : ℝ) :=
  2*r G.ω-r G.H+13*time G/5+a₀-2*r G.q
def star (G : Gaps) (l₀ : ℝ) := 2+r G.H-13*time G/5-l₀
def xi (G : Gaps) (l₀ : ℝ) := star G l₀ * value G - dot G

variable (T : Marked L) (I : Plot L)

theorem value_eq :
    let G := T.distances I
    value G = G.i*L.W.eval L.p/L.U L.p := by
  dsimp only
  rw [value,T.odd I,uk T (I := I),T.unit_scale]

theorem dot_eq :
    dot (T.distances I) = value (T.distances I)*(mean L.W L.p/L.p) := by
  have hd := L.price L.pp
  unfold Rate at hd
  have hp : L.v+1=L.p := T.unit_scale
  let G := T.distances I
  have hh : HasDerivAt (fun x : ℝ => L.v+x) 1 1 := (hasDerivAt_id' (1:ℝ)).const_add _
  rw [←hp] at hd
  have hk : G.width = fun x => G.i*L.W.eval (L.v+x) := funext (T.odd I)
  have he := (hd.scomp (1:ℝ) hh).const_mul G.i
  simp only [smul_eq_mul,one_mul,Function.comp_apply,hp] at he
  rw [dot,value,hk,he.deriv]
  dsimp
  rw [hp]
  ring

theorem payment {P : Bridge I} (K : Remainder P) :
    let G := T.distances I
    K.amount*((G.a-G.R)*(1-G.q))^2 = multiplier T K*value G := by
  dsimp only
  rw [←bprice T,value_eq,multiplier,Remainder.amount]
  have hu := L.late L.vp
  have hy := yp I
  have hb := I.bp
  field_simp

end
end SPR.N9.Late66
