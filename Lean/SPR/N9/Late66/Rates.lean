import SPR.N9.Late66.Pin

/-!
# Bounds from the three low roots of the quintic remainder
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

theorem inv_lt {a b t : ℝ} (ha : a < b) (hb : b < t) :
    1/(t-a) < 1/(t-b) :=
  one_div_lt_one_div_of_lt (sub_pos.mpr hb) (sub_lt_sub_left ha _)

theorem rel_low (F : Shape K) :
    1/L.p+1/(L.p-L.τ)+1/(L.p-I.β)-1/(L.w-L.p) < F.rel := by
  have h := inv_lt F.fp F.fp'
  rw [sub_zero] at h
  unfold Shape.rel
  linarith only [h,inv_lt F.tg F.gp',inv_lt F.bk (F.ko.trans I.Ωp),
    one_div_lt_one_div_of_lt (sub_pos.mpr L.pw) (sub_lt_sub_right F.wt L.p),
    div_pos (Plot.ζp (L := L)) F.last_pos]

theorem tau_beta (I : Plot L) : 1/(L.p-L.τ) < 1/(L.p-I.β) :=
  inv_lt I.τβ (I.βv.trans L.vp)

theorem back_low (F : Shape K) :
    front I + clean I + mean L.W L.p/L.p < back F := by
  unfold front clean back
  linarith only [tau_beta I,rel_low F,show 2/(I.W-L.p)=2*(1/(I.W-L.p)) by ring]

theorem inner_low (I : Plot L) :
    2*(1/(L.p-L.v)-1/(L.p-I.β))+(1/(L.p-L.u)-1/(L.p-I.β)) < rate I := by
  unfold rate
  linarith only [inv_lt (L.rη.trans I.eβ) (I.βv.trans L.vp),
    inv_lt L.su (L.uv.trans L.vp)]

theorem front_low (I : Plot L) :
    2*(1/(L.p-L.v)-1/L.p) - 2*(1/(L.p-I.β)-1/(L.p-L.τ)) +
      (1/(L.p-L.u)-1/(L.p-I.β)) < front I := by
  unfold front
  linarith only [inner_low I]

end
end SPR.N9.Late66
