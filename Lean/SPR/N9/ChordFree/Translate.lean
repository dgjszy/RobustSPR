import SPR.N9.ChordCost.Endpoint
import SPR.N9.TailQuad.Determinant

/-!
# Translation of the real free-pin chart to the first root of the other endpoint
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem strictCS : M.c < M.s :=
  sub_lt_sub_right (M.ok.mono 3 4 (by decide) (by decide) (by decide)) _

theorem strictSD : M.s < M.d :=
  sub_lt_sub_right (M.ok.mono 4 5 (by decide) (by decide) (by decide)) _

def fee (u : Bool) := M.hi * M.lead true u
def odds (u : Bool) := M.lo * M.lead false true / M.fee u

theorem fee_pos (u : Bool) : 0 < M.fee u := mul_pos M.hp (M.lead_pos _ _)
theorem odds_pos (u : Bool) : 0 < M.odds u :=
  div_pos (mul_pos M.lop (M.lead_pos _ _)) (M.fee_pos u)

def moved (L : Twin.Pair) : Twelve.Frame :=
  ⟨M.z-M.ω,M.a-M.ω,M.b-M.ω,M.x-M.ω,M.y-M.ω,M.n-M.ω,
    M.r-M.ω,M.s-M.ω,M.h-M.ω,M.l-M.ω,M.c-M.ω,M.d-M.ω,
    M.j-M.ω,M.α-M.ω,M.i-M.ω,M.Y-M.ω,M.O-M.ω,M.ρ-M.ω,
    M.π-M.ω,M.γ-M.ω,M.δ-M.ω,M.η-M.ω,M.k-M.ω,M.n-M.ω,
    
    M.odds false,M.odds true,L,M.odds_pos _,M.odds_pos _,sub_pos.mpr M.ωα,
    sub_lt_sub_right M.αz _,
    sub_lt_sub_right M.zr _,
    sub_lt_sub_right M.ra _,
    sub_lt_sub_right M.aρ _,
    sub_lt_sub_right M.ρη _,
    sub_lt_sub_right M.ηb _,
    sub_lt_sub_right M.bc _,
    sub_lt_sub_right M.cπ _,
    sub_lt_sub_right M.πi _,
    sub_lt_sub_right (M.iK.trans (M.Kv.trans M.vd)) _,
    sub_lt_sub_right M.dx _,
    sub_lt_sub_right M.xk _,
    sub_lt_sub_right M.kY _,
    sub_lt_sub_right M.Yγ _,
    sub_lt_sub_right M.γn _,
    sub_lt_sub_right (M.ny.trans (M.yj.trans (M.jp.trans (M.pN.trans M.Nδ)))) _,
    sub_lt_sub_right M.δO _,
    sub_lt_sub_right (M.strictCS) _,
    sub_lt_sub_right (M.strictSD) _,
    sub_lt_sub_right M.kh _,
    sub_lt_sub_right M.hn _,
    sub_lt_sub_right (M.hn.trans M.ny) _,
    sub_lt_sub_right M.yj _,
    sub_lt_sub_right (M.jp.trans (M.pN.trans M.Nδ)) _,
    sub_lt_sub_right (M.δq.trans M.ql) _,
    sub_lt_sub_right (M.Yγ.trans M.γn) _,
    sub_lt_sub_right M.ny _⟩

end
end SPR.N9.FreePin.Layout
