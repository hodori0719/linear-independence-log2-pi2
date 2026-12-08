module

public import HexagonProofs.FourNum.FrostCert

@[expose] public section

/-!
# Frostman certificate `E_W_8_7` (data from the Phase-1 handoff, `frostman_a2_compact.json`)

52 bins, `n_sub = 4`, `R_tail = 160`. The bound is checked by the kernel
(`decide +kernel`, no `native_decide`) in 53 + 52 small pieces: each energy row and each bin
against a claimed rational value (`certW87_ecl`, `certW87_bcl`; the claims are part of the
certificate and are themselves verified here), followed by the final rational sum.
-/

namespace FourNum.Frost.Certs

open FourNum.Frost CertData LForm

def certW87 : CertData where
  n := 4
  pts := [0, 1/16, 1/8, 3/16, 1/4, 5/16, 3/8, 7/16, 1/2, 13/20, 4/5, 19/20, 11/10, 5/4, 7/5, 31/20, 17/10, 37/20, 2, 5/2, 3, 7/2, 4, 9/2, 5, 11/2, 6, 13/2, 7, 15/2, 8, 59/6, 35/3, 27/2, 46/3, 103/6, 19, 125/6, 68/3, 49/2, 79/3, 169/6, 30, 43, 56, 69, 82, 95, 108, 121, 134, 147, 160]
  masses := [3081/25000, 6161/50000, 10139/100000, 2839/50000, 1119/25000, 3559/100000, 2983/100000, 2617/100000, 4983/100000, 463/12500, 3051/100000, 497/20000, 2137/100000, 1853/100000, 1597/100000, 1403/100000, 1259/100000, 293/25000, 96/3125, 2333/100000, 1887/100000, 301/20000, 127/10000, 279/25000, 893/100000, 217/25000, 743/100000, 613/100000, 299/50000, 133/25000, 19/1250, 557/50000, 449/50000, 137/20000, 257/50000, 217/50000, 1/250, 59/20000, 3/1250, 231/100000, 87/50000, 247/100000, 19/25000, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mu := -296591/500000
theorem certW87_prob : certW87.toSD.IsProb :=
  certW87.isProb_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Claimed upper bounds for the energy rows. -/
def certW87_ecl : List ℚ := [-1689929202061/1000000000000, 284025441/1000000000000, 322374218630/1000000000000, 683613140944/1000000000000, 190165702759/1000000000000, 149136819982/1000000000000, 95949969998/1000000000000, 62251783747/1000000000000, 93653850912/1000000000000, 95485245637/1000000000000, 49875316858/1000000000000, 43828657340/1000000000000, 27108018745/1000000000000, 22101880243/1000000000000, 19779215842/1000000000000, 14792509497/1000000000000, 10774129918/1000000000000, 6351363594/1000000000000, 17734828462/1000000000000, 13572070019/1000000000000, 6485580611/1000000000000, 3786380429/1000000000000, 1074686014/1000000000000, -214530789/1000000000000, -1766829773/1000000000000, -374261977/1000000000000, -2810524699/1000000000000, -3956619522/1000000000000, -581941987/1000000000000, -3137187625/1000000000000, -6651108376/1000000000000, -10264045195/1000000000000, -7803835092/1000000000000, -10188536430/1000000000000, -10309240535/1000000000000, -5872527579/1000000000000, -2961925753/1000000000000, -10642507953/1000000000000, -6385036908/1000000000000, -1181500586/1000000000000, -8372170260/1000000000000, 11889683622/1000000000000, -42348480898/1000000000000, -3259166647/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000]

/-- Claimed upper bounds for the bins. -/
def certW87_bcl : List ℚ := [61139546661/1000000000000, 17714655712/1000000000000, 1715203820/1000000000000, 188180879/1000000000000, 19160697/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 272082494/1000000000000, 21981382/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 475191969/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000]

theorem certW87_e0 : (smul (1 / 2) (certW87.erow 0)).ub ≤ certW87_ecl.getD 0 0 := by decide +kernel
theorem certW87_e1 : (smul (1 / 2) (certW87.erow 1)).ub ≤ certW87_ecl.getD 1 0 := by decide +kernel
theorem certW87_e2 : (smul (1 / 2) (certW87.erow 2)).ub ≤ certW87_ecl.getD 2 0 := by decide +kernel
theorem certW87_e3 : (smul (1 / 2) (certW87.erow 3)).ub ≤ certW87_ecl.getD 3 0 := by decide +kernel
theorem certW87_e4 : (smul (1 / 2) (certW87.erow 4)).ub ≤ certW87_ecl.getD 4 0 := by decide +kernel
theorem certW87_e5 : (smul (1 / 2) (certW87.erow 5)).ub ≤ certW87_ecl.getD 5 0 := by decide +kernel
theorem certW87_e6 : (smul (1 / 2) (certW87.erow 6)).ub ≤ certW87_ecl.getD 6 0 := by decide +kernel
theorem certW87_e7 : (smul (1 / 2) (certW87.erow 7)).ub ≤ certW87_ecl.getD 7 0 := by decide +kernel
theorem certW87_e8 : (smul (1 / 2) (certW87.erow 8)).ub ≤ certW87_ecl.getD 8 0 := by decide +kernel
theorem certW87_e9 : (smul (1 / 2) (certW87.erow 9)).ub ≤ certW87_ecl.getD 9 0 := by decide +kernel
theorem certW87_e10 : (smul (1 / 2) (certW87.erow 10)).ub ≤ certW87_ecl.getD 10 0 := by decide +kernel
theorem certW87_e11 : (smul (1 / 2) (certW87.erow 11)).ub ≤ certW87_ecl.getD 11 0 := by decide +kernel
theorem certW87_e12 : (smul (1 / 2) (certW87.erow 12)).ub ≤ certW87_ecl.getD 12 0 := by decide +kernel
theorem certW87_e13 : (smul (1 / 2) (certW87.erow 13)).ub ≤ certW87_ecl.getD 13 0 := by decide +kernel
theorem certW87_e14 : (smul (1 / 2) (certW87.erow 14)).ub ≤ certW87_ecl.getD 14 0 := by decide +kernel
theorem certW87_e15 : (smul (1 / 2) (certW87.erow 15)).ub ≤ certW87_ecl.getD 15 0 := by decide +kernel
theorem certW87_e16 : (smul (1 / 2) (certW87.erow 16)).ub ≤ certW87_ecl.getD 16 0 := by decide +kernel
theorem certW87_e17 : (smul (1 / 2) (certW87.erow 17)).ub ≤ certW87_ecl.getD 17 0 := by decide +kernel
theorem certW87_e18 : (smul (1 / 2) (certW87.erow 18)).ub ≤ certW87_ecl.getD 18 0 := by decide +kernel
theorem certW87_e19 : (smul (1 / 2) (certW87.erow 19)).ub ≤ certW87_ecl.getD 19 0 := by decide +kernel
theorem certW87_e20 : (smul (1 / 2) (certW87.erow 20)).ub ≤ certW87_ecl.getD 20 0 := by decide +kernel
theorem certW87_e21 : (smul (1 / 2) (certW87.erow 21)).ub ≤ certW87_ecl.getD 21 0 := by decide +kernel
theorem certW87_e22 : (smul (1 / 2) (certW87.erow 22)).ub ≤ certW87_ecl.getD 22 0 := by decide +kernel
theorem certW87_e23 : (smul (1 / 2) (certW87.erow 23)).ub ≤ certW87_ecl.getD 23 0 := by decide +kernel
theorem certW87_e24 : (smul (1 / 2) (certW87.erow 24)).ub ≤ certW87_ecl.getD 24 0 := by decide +kernel
theorem certW87_e25 : (smul (1 / 2) (certW87.erow 25)).ub ≤ certW87_ecl.getD 25 0 := by decide +kernel
theorem certW87_e26 : (smul (1 / 2) (certW87.erow 26)).ub ≤ certW87_ecl.getD 26 0 := by decide +kernel
theorem certW87_e27 : (smul (1 / 2) (certW87.erow 27)).ub ≤ certW87_ecl.getD 27 0 := by decide +kernel
theorem certW87_e28 : (smul (1 / 2) (certW87.erow 28)).ub ≤ certW87_ecl.getD 28 0 := by decide +kernel
theorem certW87_e29 : (smul (1 / 2) (certW87.erow 29)).ub ≤ certW87_ecl.getD 29 0 := by decide +kernel
theorem certW87_e30 : (smul (1 / 2) (certW87.erow 30)).ub ≤ certW87_ecl.getD 30 0 := by decide +kernel
theorem certW87_e31 : (smul (1 / 2) (certW87.erow 31)).ub ≤ certW87_ecl.getD 31 0 := by decide +kernel
theorem certW87_e32 : (smul (1 / 2) (certW87.erow 32)).ub ≤ certW87_ecl.getD 32 0 := by decide +kernel
theorem certW87_e33 : (smul (1 / 2) (certW87.erow 33)).ub ≤ certW87_ecl.getD 33 0 := by decide +kernel
theorem certW87_e34 : (smul (1 / 2) (certW87.erow 34)).ub ≤ certW87_ecl.getD 34 0 := by decide +kernel
theorem certW87_e35 : (smul (1 / 2) (certW87.erow 35)).ub ≤ certW87_ecl.getD 35 0 := by decide +kernel
theorem certW87_e36 : (smul (1 / 2) (certW87.erow 36)).ub ≤ certW87_ecl.getD 36 0 := by decide +kernel
theorem certW87_e37 : (smul (1 / 2) (certW87.erow 37)).ub ≤ certW87_ecl.getD 37 0 := by decide +kernel
theorem certW87_e38 : (smul (1 / 2) (certW87.erow 38)).ub ≤ certW87_ecl.getD 38 0 := by decide +kernel
theorem certW87_e39 : (smul (1 / 2) (certW87.erow 39)).ub ≤ certW87_ecl.getD 39 0 := by decide +kernel
theorem certW87_e40 : (smul (1 / 2) (certW87.erow 40)).ub ≤ certW87_ecl.getD 40 0 := by decide +kernel
theorem certW87_e41 : (smul (1 / 2) (certW87.erow 41)).ub ≤ certW87_ecl.getD 41 0 := by decide +kernel
theorem certW87_e42 : (smul (1 / 2) (certW87.erow 42)).ub ≤ certW87_ecl.getD 42 0 := by decide +kernel
theorem certW87_e43 : (smul (1 / 2) (certW87.erow 43)).ub ≤ certW87_ecl.getD 43 0 := by decide +kernel
theorem certW87_e44 : (smul (1 / 2) (certW87.erow 44)).ub ≤ certW87_ecl.getD 44 0 := by decide +kernel
theorem certW87_e45 : (smul (1 / 2) (certW87.erow 45)).ub ≤ certW87_ecl.getD 45 0 := by decide +kernel
theorem certW87_e46 : (smul (1 / 2) (certW87.erow 46)).ub ≤ certW87_ecl.getD 46 0 := by decide +kernel
theorem certW87_e47 : (smul (1 / 2) (certW87.erow 47)).ub ≤ certW87_ecl.getD 47 0 := by decide +kernel
theorem certW87_e48 : (smul (1 / 2) (certW87.erow 48)).ub ≤ certW87_ecl.getD 48 0 := by decide +kernel
theorem certW87_e49 : (smul (1 / 2) (certW87.erow 49)).ub ≤ certW87_ecl.getD 49 0 := by decide +kernel
theorem certW87_e50 : (smul (1 / 2) (certW87.erow 50)).ub ≤ certW87_ecl.getD 50 0 := by decide +kernel
theorem certW87_e51 : (smul (1 / 2) (certW87.erow 51)).ub ≤ certW87_ecl.getD 51 0 := by decide +kernel
theorem certW87_e52 : (smul (1 / 2) (certW87.erow 52)).ub ≤ certW87_ecl.getD 52 0 := by decide +kernel

theorem certW87_b0 : certW87.binVal (VWF (8/7)) 0 ≤ certW87_bcl.getD 0 0 := by decide +kernel
theorem certW87_b1 : certW87.binVal (VWF (8/7)) 1 ≤ certW87_bcl.getD 1 0 := by decide +kernel
theorem certW87_b2 : certW87.binVal (VWF (8/7)) 2 ≤ certW87_bcl.getD 2 0 := by decide +kernel
theorem certW87_b3 : certW87.binVal (VWF (8/7)) 3 ≤ certW87_bcl.getD 3 0 := by decide +kernel
theorem certW87_b4 : certW87.binVal (VWF (8/7)) 4 ≤ certW87_bcl.getD 4 0 := by decide +kernel
theorem certW87_b5 : certW87.binVal (VWF (8/7)) 5 ≤ certW87_bcl.getD 5 0 := by decide +kernel
theorem certW87_b6 : certW87.binVal (VWF (8/7)) 6 ≤ certW87_bcl.getD 6 0 := by decide +kernel
theorem certW87_b7 : certW87.binVal (VWF (8/7)) 7 ≤ certW87_bcl.getD 7 0 := by decide +kernel
theorem certW87_b8 : certW87.binVal (VWF (8/7)) 8 ≤ certW87_bcl.getD 8 0 := by decide +kernel
theorem certW87_b9 : certW87.binVal (VWF (8/7)) 9 ≤ certW87_bcl.getD 9 0 := by decide +kernel
theorem certW87_b10 : certW87.binVal (VWF (8/7)) 10 ≤ certW87_bcl.getD 10 0 := by decide +kernel
theorem certW87_b11 : certW87.binVal (VWF (8/7)) 11 ≤ certW87_bcl.getD 11 0 := by decide +kernel
theorem certW87_b12 : certW87.binVal (VWF (8/7)) 12 ≤ certW87_bcl.getD 12 0 := by decide +kernel
theorem certW87_b13 : certW87.binVal (VWF (8/7)) 13 ≤ certW87_bcl.getD 13 0 := by decide +kernel
theorem certW87_b14 : certW87.binVal (VWF (8/7)) 14 ≤ certW87_bcl.getD 14 0 := by decide +kernel
theorem certW87_b15 : certW87.binVal (VWF (8/7)) 15 ≤ certW87_bcl.getD 15 0 := by decide +kernel
theorem certW87_b16 : certW87.binVal (VWF (8/7)) 16 ≤ certW87_bcl.getD 16 0 := by decide +kernel
theorem certW87_b17 : certW87.binVal (VWF (8/7)) 17 ≤ certW87_bcl.getD 17 0 := by decide +kernel
theorem certW87_b18 : certW87.binVal (VWF (8/7)) 18 ≤ certW87_bcl.getD 18 0 := by decide +kernel
theorem certW87_b19 : certW87.binVal (VWF (8/7)) 19 ≤ certW87_bcl.getD 19 0 := by decide +kernel
theorem certW87_b20 : certW87.binVal (VWF (8/7)) 20 ≤ certW87_bcl.getD 20 0 := by decide +kernel
theorem certW87_b21 : certW87.binVal (VWF (8/7)) 21 ≤ certW87_bcl.getD 21 0 := by decide +kernel
theorem certW87_b22 : certW87.binVal (VWF (8/7)) 22 ≤ certW87_bcl.getD 22 0 := by decide +kernel
theorem certW87_b23 : certW87.binVal (VWF (8/7)) 23 ≤ certW87_bcl.getD 23 0 := by decide +kernel
theorem certW87_b24 : certW87.binVal (VWF (8/7)) 24 ≤ certW87_bcl.getD 24 0 := by decide +kernel
theorem certW87_b25 : certW87.binVal (VWF (8/7)) 25 ≤ certW87_bcl.getD 25 0 := by decide +kernel
theorem certW87_b26 : certW87.binVal (VWF (8/7)) 26 ≤ certW87_bcl.getD 26 0 := by decide +kernel
theorem certW87_b27 : certW87.binVal (VWF (8/7)) 27 ≤ certW87_bcl.getD 27 0 := by decide +kernel
theorem certW87_b28 : certW87.binVal (VWF (8/7)) 28 ≤ certW87_bcl.getD 28 0 := by decide +kernel
theorem certW87_b29 : certW87.binVal (VWF (8/7)) 29 ≤ certW87_bcl.getD 29 0 := by decide +kernel
theorem certW87_b30 : certW87.binVal (VWF (8/7)) 30 ≤ certW87_bcl.getD 30 0 := by decide +kernel
theorem certW87_b31 : certW87.binVal (VWF (8/7)) 31 ≤ certW87_bcl.getD 31 0 := by decide +kernel
theorem certW87_b32 : certW87.binVal (VWF (8/7)) 32 ≤ certW87_bcl.getD 32 0 := by decide +kernel
theorem certW87_b33 : certW87.binVal (VWF (8/7)) 33 ≤ certW87_bcl.getD 33 0 := by decide +kernel
theorem certW87_b34 : certW87.binVal (VWF (8/7)) 34 ≤ certW87_bcl.getD 34 0 := by decide +kernel
theorem certW87_b35 : certW87.binVal (VWF (8/7)) 35 ≤ certW87_bcl.getD 35 0 := by decide +kernel
theorem certW87_b36 : certW87.binVal (VWF (8/7)) 36 ≤ certW87_bcl.getD 36 0 := by decide +kernel
theorem certW87_b37 : certW87.binVal (VWF (8/7)) 37 ≤ certW87_bcl.getD 37 0 := by decide +kernel
theorem certW87_b38 : certW87.binVal (VWF (8/7)) 38 ≤ certW87_bcl.getD 38 0 := by decide +kernel
theorem certW87_b39 : certW87.binVal (VWF (8/7)) 39 ≤ certW87_bcl.getD 39 0 := by decide +kernel
theorem certW87_b40 : certW87.binVal (VWF (8/7)) 40 ≤ certW87_bcl.getD 40 0 := by decide +kernel
theorem certW87_b41 : certW87.binVal (VWF (8/7)) 41 ≤ certW87_bcl.getD 41 0 := by decide +kernel
theorem certW87_b42 : certW87.binVal (VWF (8/7)) 42 ≤ certW87_bcl.getD 42 0 := by decide +kernel
theorem certW87_b43 : certW87.binVal (VWF (8/7)) 43 ≤ certW87_bcl.getD 43 0 := by decide +kernel
theorem certW87_b44 : certW87.binVal (VWF (8/7)) 44 ≤ certW87_bcl.getD 44 0 := by decide +kernel
theorem certW87_b45 : certW87.binVal (VWF (8/7)) 45 ≤ certW87_bcl.getD 45 0 := by decide +kernel
theorem certW87_b46 : certW87.binVal (VWF (8/7)) 46 ≤ certW87_bcl.getD 46 0 := by decide +kernel
theorem certW87_b47 : certW87.binVal (VWF (8/7)) 47 ≤ certW87_bcl.getD 47 0 := by decide +kernel
theorem certW87_b48 : certW87.binVal (VWF (8/7)) 48 ≤ certW87_bcl.getD 48 0 := by decide +kernel
theorem certW87_b49 : certW87.binVal (VWF (8/7)) 49 ≤ certW87_bcl.getD 49 0 := by decide +kernel
theorem certW87_b50 : certW87.binVal (VWF (8/7)) 50 ≤ certW87_bcl.getD 50 0 := by decide +kernel
theorem certW87_b51 : certW87.binVal (VWF (8/7)) 51 ≤ certW87_bcl.getD 51 0 := by decide +kernel

theorem certW87_E : ∀ k < certW87.N + 1, (smul (1 / 2) (certW87.erow k)).ub ≤ certW87_ecl.getD k 0 := by
  intro k hk
  have hN : certW87.N = 52 := rfl
  rw [hN] at hk
  interval_cases k
  exacts [certW87_e0, certW87_e1, certW87_e2, certW87_e3, certW87_e4, certW87_e5, certW87_e6, certW87_e7, certW87_e8, certW87_e9, certW87_e10, certW87_e11, certW87_e12, certW87_e13, certW87_e14, certW87_e15, certW87_e16, certW87_e17, certW87_e18, certW87_e19, certW87_e20, certW87_e21, certW87_e22, certW87_e23, certW87_e24, certW87_e25, certW87_e26, certW87_e27, certW87_e28, certW87_e29, certW87_e30, certW87_e31, certW87_e32, certW87_e33, certW87_e34, certW87_e35, certW87_e36, certW87_e37, certW87_e38, certW87_e39, certW87_e40, certW87_e41, certW87_e42, certW87_e43, certW87_e44, certW87_e45, certW87_e46, certW87_e47, certW87_e48, certW87_e49, certW87_e50, certW87_e51, certW87_e52]

theorem certW87_B : ∀ i < certW87.N, certW87.binVal (VWF (8/7)) i ≤ certW87_bcl.getD i 0 := by
  intro i hi
  have hN : certW87.N = 52 := rfl
  rw [hN] at hi
  interval_cases i
  exacts [certW87_b0, certW87_b1, certW87_b2, certW87_b3, certW87_b4, certW87_b5, certW87_b6, certW87_b7, certW87_b8, certW87_b9, certW87_b10, certW87_b11, certW87_b12, certW87_b13, certW87_b14, certW87_b15, certW87_b16, certW87_b17, certW87_b18, certW87_b19, certW87_b20, certW87_b21, certW87_b22, certW87_b23, certW87_b24, certW87_b25, certW87_b26, certW87_b27, certW87_b28, certW87_b29, certW87_b30, certW87_b31, certW87_b32, certW87_b33, certW87_b34, certW87_b35, certW87_b36, certW87_b37, certW87_b38, certW87_b39, certW87_b40, certW87_b41, certW87_b42, certW87_b43, certW87_b44, certW87_b45, certW87_b46, certW87_b47, certW87_b48, certW87_b49, certW87_b50, certW87_b51]

theorem certW87_sum : (sNF (8/7)).ub + (((List.range (certW87.N + 1)).map fun k => certW87_ecl.getD k 0).sum +
    certW87.mu + ((List.range certW87.N).map fun i => certW87_bcl.getD i 0).sum) ≤ -12557/10000 := by
  decide +kernel

/-- `s_N(κ) + 𝒟₂(V_W; ρ_W, μ_W) ≤ -12557/10000` for `κ = 8/7`, and the penalty is integrable. -/
theorem certW87_D2 : MeasureTheory.IntegrableOn (certW87.toSD.penFn (VW ((8/7 : ℚ) : ℝ)) certW87.mu) (Set.Ioi 0) ∧
    Gq ((8/7 : ℚ) : ℝ) - Gq (((8/7 : ℚ) : ℝ) - 1) + certW87.toSD.D2 (VW ((8/7 : ℚ) : ℝ)) certW87.mu ≤
      ((-12557/10000 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := certW87.D2_le_claims certW87_prob (continuous_VW _) (concave_VW (by norm_num))
    (VWF_eval (8/7)) (by decide +kernel)
    (VW_tail_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide)
    (fun k => certW87_ecl.getD k 0) (fun i => certW87_bcl.getD i 0) certW87_E certW87_B
  have hs := LForm.eval_le_ub (sNF (8/7))
  rw [sNF_eval] at hs
  have ht : (((sNF (8/7)).ub + (((List.range (certW87.N + 1)).map fun k => certW87_ecl.getD k 0).sum +
      certW87.mu + ((List.range certW87.N).map fun i => certW87_bcl.getD i 0).sum) : ℚ) : ℝ) ≤
      ((-12557/10000 : ℚ) : ℝ) := by
    exact_mod_cast certW87_sum
  refine ⟨h1, ?_⟩
  push_cast at ht hs h2 ⊢
  linarith

end FourNum.Frost.Certs
