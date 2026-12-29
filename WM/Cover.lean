module

public import WM.Weights0
public import WM.Weights1
public import WM.Weights2
public import WM.Weights3

@[expose] public section

namespace WM

private theorem initial : Covered 0 := by intro w hw; omega

private theorem upto9 : Covered 10 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend initial w0) w1) w2) w3) w4) w5) w6) w7) w8) w9

private theorem upto19 : Covered 20 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto9 w10) w11) w12) w13) w14) w15) w16) w17) w18) w19

private theorem upto29 : Covered 30 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto19 w20) w21) w22) w23) w24) w25) w26) w27) w28) w29

private theorem upto39 : Covered 40 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto29 w30) w31) w32) w33) w34) w35) w36) w37) w38) w39

private theorem upto49 : Covered 50 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto39 w40) w41) w42) w43) w44) w45) w46) w47) w48) w49

private theorem upto59 : Covered 60 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto49 w50) w51) w52) w53) w54) w55) w56) w57) w58) w59

private theorem upto69 : Covered 70 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto59 w60) w61) w62) w63) w64) w65) w66) w67) w68) w69

private theorem upto79 : Covered 80 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto69 w70) w71) w72) w73) w74) w75) w76) w77) w78) w79

private theorem upto89 : Covered 90 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto79 w80) w81) w82) w83) w84) w85) w86) w87) w88) w89

private theorem upto99 : Covered 100 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto89 w90) w91) w92) w93) w94) w95) w96) w97) w98) w99

private theorem upto109 : Covered 110 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto99 w100) w101) w102) w103) w104) w105) w106) w107) w108) w109

private theorem upto119 : Covered 120 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto109 w110) w111) w112) w113) w114) w115) w116) w117) w118) w119

private theorem upto129 : Covered 130 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto119 w120) w121) w122) w123) w124) w125) w126) w127) w128) w129

private theorem upto139 : Covered 140 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto129 w130) w131) w132) w133) w134) w135) w136) w137) w138) w139

private theorem upto149 : Covered 150 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto139 w140) w141) w142) w143) w144) w145) w146) w147) w148) w149

private theorem upto159 : Covered 160 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto149 w150) w151) w152) w153) w154) w155) w156) w157) w158) w159

private theorem upto169 : Covered 170 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto159 w160) w161) w162) w163) w164) w165) w166) w167) w168) w169

private theorem upto179 : Covered 180 :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend upto169 w170) w171) w172) w173) w174) w175) w176) w177) w178) w179

private theorem upto180 : Covered 181 :=
  extend upto179 w180

theorem closed (w : ℕ) (hw : w ≤ 180) : Has 180 w :=
  upto180 w (by omega)

end WM
