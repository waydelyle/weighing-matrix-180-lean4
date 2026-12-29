module

public import WM.Cert

@[expose] public section

namespace WM

theorem w1 : Has 180 1 := by
  apply Cert.certify 0 0 0 0 0 1 0 0 1
  decide +kernel

theorem w2 : Has 180 2 := by
  apply Cert.certify 0 1 0 0 0 1 0 0 2
  decide +kernel

theorem w3 : Has 180 3 := by
  apply Cert.certify 0 1 0 0 0 1 0 1 3
  decide +kernel

theorem w4 : Has 180 4 := by
  apply Cert.certify 0 1 0 1 0 1 0 1 4
  decide +kernel

theorem w5 : Has 180 5 := by
  apply Cert.certify 16 2 0 1 0 18 0 0 5
  decide +kernel

theorem w6 : Has 180 6 := by
  apply Cert.certify 16 2 0 1 0 18 0 1 6
  decide +kernel

theorem w7 : Has 180 7 := by
  apply Cert.certify 0 1073774592 0 1 1 1073774592 0 1 7
  decide +kernel

theorem w8 : Has 180 8 := by
  apply Cert.certify 0 18 16 2 0 18 16 2 8
  decide +kernel

theorem w9 : Has 180 9 := by
  apply Cert.certify 12 18 0 0 1 30 0 0 9
  decide +kernel

theorem w10 : Has 180 10 := by
  apply Cert.certify 12 18 0 1 1 30 0 0 10
  decide +kernel

theorem w11 : Has 180 11 := by
  apply Cert.certify 12 18 0 1 1 30 0 1 11
  decide +kernel

theorem w12 : Has 180 12 := by
  apply Cert.certify 0 19 1 12 18 13 0 1 12
  decide +kernel

theorem w13 : Has 180 13 := by
  apply Cert.certify 18 12 0 12 18 12 0 13 13
  decide +kernel

theorem w14 : Has 180 14 := by
  apply Cert.certify 24 6 0 19 18 13 0 18 14
  decide +kernel

theorem w15 : Has 180 15 := by
  apply Cert.certify 18 13 0 19 19 12 0 18 15
  decide +kernel

theorem w16 : Has 180 16 := by
  apply Cert.certify 12 18 12 18 0 30 12 18 16
  decide +kernel

theorem w17 : Has 180 17 := by
  apply Cert.certify 0 30 24 6 18 13 18 12 17
  decide +kernel

theorem w18 : Has 180 18 := by
  apply Cert.certify 1 30 12 18 1 30 12 18 18
  decide +kernel

theorem w19 : Has 180 19 := by
  apply Cert.certify 1 30 24 6 1 30 18 13 19
  decide +kernel

theorem w20 : Has 180 20 := by
  apply Cert.certify 1 30 18 13 1 30 19 12 20
  decide +kernel

theorem w21 : Has 180 21 := by
  apply Cert.certify 30 1099512676353 0 19791221882880 13194158407680 19791221882880 0 1099512676352 21
  decide +kernel

theorem w22 : Has 180 22 := by
  apply Cert.certify 19791210348544 1099524210688 1 19791221882880 1099512676352 19791221882880 1 19791221882880 22
  decide +kernel

theorem w23 : Has 180 23 := by
  apply Cert.certify 19 1073774604 18 19327942657 12 19327942657 0 1073774592 23
  decide +kernel

theorem w24 : Has 180 24 := by
  apply Cert.certify 1 1133872448512 0 1099512676352 1099512676382 19825581655041 1099511627776 1048576 24
  decide +kernel

theorem w25 : Has 180 25 := by
  apply Cert.certify 19327746048 12885491712 0 31 12885295104 19327942656 12 18 25
  decide +kernel

theorem w26 : Has 180 26 := by
  apply Cert.certify 12885295104 19327942656 0 31 12885295122 19327942668 0 1 26
  decide +kernel

theorem w27 : Has 180 27 := by
  apply Cert.certify 32985349881856 1099543085056 0 1099512676353 13194158407680 20890734559233 0 1099512676353 27
  decide +kernel

theorem w28 : Has 180 28 := by
  apply Cert.certify 1099512676382 19791221882881 1 1099512676352 1099512676353 19791221882910 1 1099512676352 28
  decide +kernel

theorem w29 : Has 180 29 := by
  apply Cert.certify 19327746048 12885491712 1 1073774622 12885295104 19327942656 30 1073774592 29
  decide +kernel

theorem w30 : Has 180 30 := by
  apply Cert.certify 19791209299986 12582924 1 20890734559232 13194158407680 19791221882881 1099512676352 19791221882880 30
  decide +kernel

theorem w31 : Has 180 31 := by
  apply Cert.certify 1099512676382 19791221882880 13194158407680 19791221882881 1099512676353 19791221882910 0 1 31
  decide +kernel

theorem w32 : Has 180 32 := by
  apply Cert.certify 0 30 0 30 2235566195768 1650879152646 24 6 32
  decide +kernel

theorem w33 : Has 180 33 := by
  apply Cert.certify 13194158407680 20890734559232 1 1099512676382 19791210348562 1099524210700 30 1099512676352 33
  decide +kernel

theorem w34 : Has 180 34 := by
  apply Cert.certify 20890720927762 13631500 1 1099512676382 13194158407680 20890734559233 19791210348544 1099524210688 34
  decide +kernel

theorem w35 : Has 180 35 := by
  apply Cert.certify 13194158407680 20890734559233 32985349881856 1099543085056 1099512676353 19791221882910 1 1099512676352 35
  decide +kernel

theorem w36 : Has 180 36 := by
  apply Cert.certify 32212287488 1074724864 12885295104 19327942656 1073774592 32213237760 19327746048 12885491712 36
  decide +kernel

theorem w37 : Has 180 37 := by
  apply Cert.certify 20890720927762 13631500 13194158407680 19791221882881 1099512676352 32985380290560 13194158407680 19791221882880 37
  decide +kernel

theorem w38 : Has 180 38 := by
  apply Cert.certify 20890720927762 13631500 13194158407680 19791221882881 1099512676352 32985380290560 13194158407680 19791221882881 38
  decide +kernel

theorem w39 : Has 180 39 := by
  apply Cert.certify 1099512676353 19791221882910 30 19791221882881 13194158407681 19791221882910 1099512676352 19791221882880 39
  decide +kernel

theorem w40 : Has 180 40 := by
  apply Cert.certify 20890720927762 13631500 13194158407680 20890734559232 1099512676352 32985380290560 19791210348556 1099524210706 40
  decide +kernel

theorem w41 : Has 180 41 := by
  apply Cert.certify 30 8869183111681 2216205746176 137573179648 2250599040032 1238159630592 0 30 41
  decide +kernel

theorem w42 : Has 180 42 := by
  apply Cert.certify 13194158407680 20890734559233 1099512676382 19791221882880 1099512676353 32985380290560 13194158407680 20890734559232 42
  decide +kernel

theorem w43 : Has 180 43 := by
  apply Cert.certify 13194158407680 20890734559233 13194158407680 20890734559233 1099512676353 32985380290560 32985349881856 1099543085056 43
  decide +kernel

end WM
