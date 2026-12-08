module

public import HexagonProofs.FourNum.FrostCert

@[expose] public section

/-!
# Frostman certificate `E_W_7_6` (data from the Phase-1 handoff, `frostman_a2_compact.json`)

52 bins, `n_sub = 4`, `R_tail = 130`. The bound is checked by the kernel
(`decide +kernel`, no `native_decide`) in 53 + 52 small pieces: each energy row and each bin
against a claimed rational value (`certW76_ecl`, `certW76_bcl`; the claims are part of the
certificate and are themselves verified here), followed by the final rational sum.
-/

namespace FourNum.Frost.Certs

open FourNum.Frost CertData LForm

def certW76 : CertData where
  n := 4
  pts := [0, 1/16, 1/8, 3/16, 1/4, 5/16, 3/8, 7/16, 1/2, 13/20, 4/5, 19/20, 11/10, 5/4, 7/5, 31/20, 17/10, 37/20, 2, 5/2, 3, 7/2, 4, 9/2, 5, 11/2, 6, 13/2, 7, 15/2, 8, 59/6, 35/3, 27/2, 46/3, 103/6, 19, 125/6, 68/3, 49/2, 79/3, 169/6, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130]
  masses := [1549/12500, 1223/10000, 5241/50000, 5727/100000, 1137/25000, 3649/100000, 3001/100000, 2641/100000, 2491/50000, 3819/100000, 3089/100000, 641/25000, 541/25000, 23/1250, 329/20000, 1469/100000, 8/625, 119/10000, 3143/100000, 97/4000, 471/25000, 19/1250, 1347/100000, 537/50000, 929/100000, 791/100000, 737/100000, 79/12500, 291/50000, 549/100000, 1479/100000, 513/50000, 17/2000, 1/160, 449/100000, 389/100000, 293/100000, 119/50000, 79/50000, 83/100000, 17/20000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mu := -652889/1000000
theorem certW76_prob : certW76.toSD.IsProb :=
  certW76.isProb_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Claimed upper bounds for the energy rows. -/
def certW76_ecl : List ℚ := [-1128921567912/1000000000000, 15585834536/1000000000000, 178468183439/1000000000000, 513194697921/1000000000000, 133395868290/1000000000000, 105916909334/1000000000000, 79057147361/1000000000000, 45266279629/1000000000000, 72945975024/1000000000000, 65697071142/1000000000000, 42654632482/1000000000000, 31342122904/1000000000000, 24146625923/1000000000000, 19598707338/1000000000000, 11722826808/1000000000000, 10435533117/1000000000000, 10971236475/1000000000000, 5076933522/1000000000000, 13443130962/1000000000000, 9765047585/1000000000000, 5368539867/1000000000000, 1972768740/1000000000000, 33593252/1000000000000, -1547499362/1000000000000, -1756585870/1000000000000, -2634154570/1000000000000, -1433408906/1000000000000, -3616535812/1000000000000, -2137778273/1000000000000, -1697943676/1000000000000, -8812864342/1000000000000, -11925560092/1000000000000, -6544314503/1000000000000, -11005543236/1000000000000, -10807840833/1000000000000, -4474813017/1000000000000, -8481971156/1000000000000, -5647096459/1000000000000, -9399580144/1000000000000, -9958288886/1000000000000, 296972898/1000000000000, -13989943220/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000]

/-- Claimed upper bounds for the bins. -/
def certW76_bcl : List ℚ := [62599326961/1000000000000, 18816522311/1000000000000, 1873710920/1000000000000, 415192653/1000000000000, 145162308/1000000000000, 11849453/1000000000000, 1715490/1000000000000, 0/1000000000000, 881978974/1000000000000, 154482084/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 4789248/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000, 0/1000000000000]

theorem certW76_e0 : (smul (1 / 2) (certW76.erow 0)).ub ≤ certW76_ecl.getD 0 0 := by decide +kernel
theorem certW76_e1 : (smul (1 / 2) (certW76.erow 1)).ub ≤ certW76_ecl.getD 1 0 := by decide +kernel
theorem certW76_e2 : (smul (1 / 2) (certW76.erow 2)).ub ≤ certW76_ecl.getD 2 0 := by decide +kernel
theorem certW76_e3 : (smul (1 / 2) (certW76.erow 3)).ub ≤ certW76_ecl.getD 3 0 := by decide +kernel
theorem certW76_e4 : (smul (1 / 2) (certW76.erow 4)).ub ≤ certW76_ecl.getD 4 0 := by decide +kernel
theorem certW76_e5 : (smul (1 / 2) (certW76.erow 5)).ub ≤ certW76_ecl.getD 5 0 := by decide +kernel
theorem certW76_e6 : (smul (1 / 2) (certW76.erow 6)).ub ≤ certW76_ecl.getD 6 0 := by decide +kernel
theorem certW76_e7 : (smul (1 / 2) (certW76.erow 7)).ub ≤ certW76_ecl.getD 7 0 := by decide +kernel
theorem certW76_e8 : (smul (1 / 2) (certW76.erow 8)).ub ≤ certW76_ecl.getD 8 0 := by decide +kernel
theorem certW76_e9 : (smul (1 / 2) (certW76.erow 9)).ub ≤ certW76_ecl.getD 9 0 := by decide +kernel
theorem certW76_e10 : (smul (1 / 2) (certW76.erow 10)).ub ≤ certW76_ecl.getD 10 0 := by decide +kernel
theorem certW76_e11 : (smul (1 / 2) (certW76.erow 11)).ub ≤ certW76_ecl.getD 11 0 := by decide +kernel
theorem certW76_e12 : (smul (1 / 2) (certW76.erow 12)).ub ≤ certW76_ecl.getD 12 0 := by decide +kernel
theorem certW76_e13 : (smul (1 / 2) (certW76.erow 13)).ub ≤ certW76_ecl.getD 13 0 := by decide +kernel
theorem certW76_e14 : (smul (1 / 2) (certW76.erow 14)).ub ≤ certW76_ecl.getD 14 0 := by decide +kernel
theorem certW76_e15 : (smul (1 / 2) (certW76.erow 15)).ub ≤ certW76_ecl.getD 15 0 := by decide +kernel
theorem certW76_e16 : (smul (1 / 2) (certW76.erow 16)).ub ≤ certW76_ecl.getD 16 0 := by decide +kernel
theorem certW76_e17 : (smul (1 / 2) (certW76.erow 17)).ub ≤ certW76_ecl.getD 17 0 := by decide +kernel
theorem certW76_e18 : (smul (1 / 2) (certW76.erow 18)).ub ≤ certW76_ecl.getD 18 0 := by decide +kernel
theorem certW76_e19 : (smul (1 / 2) (certW76.erow 19)).ub ≤ certW76_ecl.getD 19 0 := by decide +kernel
theorem certW76_e20 : (smul (1 / 2) (certW76.erow 20)).ub ≤ certW76_ecl.getD 20 0 := by decide +kernel
theorem certW76_e21 : (smul (1 / 2) (certW76.erow 21)).ub ≤ certW76_ecl.getD 21 0 := by decide +kernel
theorem certW76_e22 : (smul (1 / 2) (certW76.erow 22)).ub ≤ certW76_ecl.getD 22 0 := by decide +kernel
theorem certW76_e23 : (smul (1 / 2) (certW76.erow 23)).ub ≤ certW76_ecl.getD 23 0 := by decide +kernel
theorem certW76_e24 : (smul (1 / 2) (certW76.erow 24)).ub ≤ certW76_ecl.getD 24 0 := by decide +kernel
theorem certW76_e25 : (smul (1 / 2) (certW76.erow 25)).ub ≤ certW76_ecl.getD 25 0 := by decide +kernel
theorem certW76_e26 : (smul (1 / 2) (certW76.erow 26)).ub ≤ certW76_ecl.getD 26 0 := by decide +kernel
theorem certW76_e27 : (smul (1 / 2) (certW76.erow 27)).ub ≤ certW76_ecl.getD 27 0 := by decide +kernel
theorem certW76_e28 : (smul (1 / 2) (certW76.erow 28)).ub ≤ certW76_ecl.getD 28 0 := by decide +kernel
theorem certW76_e29 : (smul (1 / 2) (certW76.erow 29)).ub ≤ certW76_ecl.getD 29 0 := by decide +kernel
theorem certW76_e30 : (smul (1 / 2) (certW76.erow 30)).ub ≤ certW76_ecl.getD 30 0 := by decide +kernel
theorem certW76_e31 : (smul (1 / 2) (certW76.erow 31)).ub ≤ certW76_ecl.getD 31 0 := by decide +kernel
theorem certW76_e32 : (smul (1 / 2) (certW76.erow 32)).ub ≤ certW76_ecl.getD 32 0 := by decide +kernel
theorem certW76_e33 : (smul (1 / 2) (certW76.erow 33)).ub ≤ certW76_ecl.getD 33 0 := by decide +kernel
theorem certW76_e34 : (smul (1 / 2) (certW76.erow 34)).ub ≤ certW76_ecl.getD 34 0 := by decide +kernel
theorem certW76_e35 : (smul (1 / 2) (certW76.erow 35)).ub ≤ certW76_ecl.getD 35 0 := by decide +kernel
theorem certW76_e36 : (smul (1 / 2) (certW76.erow 36)).ub ≤ certW76_ecl.getD 36 0 := by decide +kernel
theorem certW76_e37 : (smul (1 / 2) (certW76.erow 37)).ub ≤ certW76_ecl.getD 37 0 := by decide +kernel
theorem certW76_e38 : (smul (1 / 2) (certW76.erow 38)).ub ≤ certW76_ecl.getD 38 0 := by decide +kernel
theorem certW76_e39 : (smul (1 / 2) (certW76.erow 39)).ub ≤ certW76_ecl.getD 39 0 := by decide +kernel
theorem certW76_e40 : (smul (1 / 2) (certW76.erow 40)).ub ≤ certW76_ecl.getD 40 0 := by decide +kernel
theorem certW76_e41 : (smul (1 / 2) (certW76.erow 41)).ub ≤ certW76_ecl.getD 41 0 := by decide +kernel
theorem certW76_e42 : (smul (1 / 2) (certW76.erow 42)).ub ≤ certW76_ecl.getD 42 0 := by decide +kernel
theorem certW76_e43 : (smul (1 / 2) (certW76.erow 43)).ub ≤ certW76_ecl.getD 43 0 := by decide +kernel
theorem certW76_e44 : (smul (1 / 2) (certW76.erow 44)).ub ≤ certW76_ecl.getD 44 0 := by decide +kernel
theorem certW76_e45 : (smul (1 / 2) (certW76.erow 45)).ub ≤ certW76_ecl.getD 45 0 := by decide +kernel
theorem certW76_e46 : (smul (1 / 2) (certW76.erow 46)).ub ≤ certW76_ecl.getD 46 0 := by decide +kernel
theorem certW76_e47 : (smul (1 / 2) (certW76.erow 47)).ub ≤ certW76_ecl.getD 47 0 := by decide +kernel
theorem certW76_e48 : (smul (1 / 2) (certW76.erow 48)).ub ≤ certW76_ecl.getD 48 0 := by decide +kernel
theorem certW76_e49 : (smul (1 / 2) (certW76.erow 49)).ub ≤ certW76_ecl.getD 49 0 := by decide +kernel
theorem certW76_e50 : (smul (1 / 2) (certW76.erow 50)).ub ≤ certW76_ecl.getD 50 0 := by decide +kernel
theorem certW76_e51 : (smul (1 / 2) (certW76.erow 51)).ub ≤ certW76_ecl.getD 51 0 := by decide +kernel
theorem certW76_e52 : (smul (1 / 2) (certW76.erow 52)).ub ≤ certW76_ecl.getD 52 0 := by decide +kernel

theorem certW76_b0 : certW76.binVal (VWF (7/6)) 0 ≤ certW76_bcl.getD 0 0 := by decide +kernel
theorem certW76_b1 : certW76.binVal (VWF (7/6)) 1 ≤ certW76_bcl.getD 1 0 := by decide +kernel
theorem certW76_b2 : certW76.binVal (VWF (7/6)) 2 ≤ certW76_bcl.getD 2 0 := by decide +kernel
theorem certW76_b3 : certW76.binVal (VWF (7/6)) 3 ≤ certW76_bcl.getD 3 0 := by decide +kernel
theorem certW76_b4 : certW76.binVal (VWF (7/6)) 4 ≤ certW76_bcl.getD 4 0 := by decide +kernel
theorem certW76_b5 : certW76.binVal (VWF (7/6)) 5 ≤ certW76_bcl.getD 5 0 := by decide +kernel
theorem certW76_b6 : certW76.binVal (VWF (7/6)) 6 ≤ certW76_bcl.getD 6 0 := by decide +kernel
theorem certW76_b7 : certW76.binVal (VWF (7/6)) 7 ≤ certW76_bcl.getD 7 0 := by decide +kernel
theorem certW76_b8 : certW76.binVal (VWF (7/6)) 8 ≤ certW76_bcl.getD 8 0 := by decide +kernel
theorem certW76_b9 : certW76.binVal (VWF (7/6)) 9 ≤ certW76_bcl.getD 9 0 := by decide +kernel
theorem certW76_b10 : certW76.binVal (VWF (7/6)) 10 ≤ certW76_bcl.getD 10 0 := by decide +kernel
theorem certW76_b11 : certW76.binVal (VWF (7/6)) 11 ≤ certW76_bcl.getD 11 0 := by decide +kernel
theorem certW76_b12 : certW76.binVal (VWF (7/6)) 12 ≤ certW76_bcl.getD 12 0 := by decide +kernel
theorem certW76_b13 : certW76.binVal (VWF (7/6)) 13 ≤ certW76_bcl.getD 13 0 := by decide +kernel
theorem certW76_b14 : certW76.binVal (VWF (7/6)) 14 ≤ certW76_bcl.getD 14 0 := by decide +kernel
theorem certW76_b15 : certW76.binVal (VWF (7/6)) 15 ≤ certW76_bcl.getD 15 0 := by decide +kernel
theorem certW76_b16 : certW76.binVal (VWF (7/6)) 16 ≤ certW76_bcl.getD 16 0 := by decide +kernel
theorem certW76_b17 : certW76.binVal (VWF (7/6)) 17 ≤ certW76_bcl.getD 17 0 := by decide +kernel
theorem certW76_b18 : certW76.binVal (VWF (7/6)) 18 ≤ certW76_bcl.getD 18 0 := by decide +kernel
theorem certW76_b19 : certW76.binVal (VWF (7/6)) 19 ≤ certW76_bcl.getD 19 0 := by decide +kernel
theorem certW76_b20 : certW76.binVal (VWF (7/6)) 20 ≤ certW76_bcl.getD 20 0 := by decide +kernel
theorem certW76_b21 : certW76.binVal (VWF (7/6)) 21 ≤ certW76_bcl.getD 21 0 := by decide +kernel
theorem certW76_b22 : certW76.binVal (VWF (7/6)) 22 ≤ certW76_bcl.getD 22 0 := by decide +kernel
theorem certW76_b23 : certW76.binVal (VWF (7/6)) 23 ≤ certW76_bcl.getD 23 0 := by decide +kernel
theorem certW76_b24 : certW76.binVal (VWF (7/6)) 24 ≤ certW76_bcl.getD 24 0 := by decide +kernel
theorem certW76_b25 : certW76.binVal (VWF (7/6)) 25 ≤ certW76_bcl.getD 25 0 := by decide +kernel
theorem certW76_b26 : certW76.binVal (VWF (7/6)) 26 ≤ certW76_bcl.getD 26 0 := by decide +kernel
theorem certW76_b27 : certW76.binVal (VWF (7/6)) 27 ≤ certW76_bcl.getD 27 0 := by decide +kernel
theorem certW76_b28 : certW76.binVal (VWF (7/6)) 28 ≤ certW76_bcl.getD 28 0 := by decide +kernel
theorem certW76_b29 : certW76.binVal (VWF (7/6)) 29 ≤ certW76_bcl.getD 29 0 := by decide +kernel
theorem certW76_b30 : certW76.binVal (VWF (7/6)) 30 ≤ certW76_bcl.getD 30 0 := by decide +kernel
theorem certW76_b31 : certW76.binVal (VWF (7/6)) 31 ≤ certW76_bcl.getD 31 0 := by decide +kernel
theorem certW76_b32 : certW76.binVal (VWF (7/6)) 32 ≤ certW76_bcl.getD 32 0 := by decide +kernel
theorem certW76_b33 : certW76.binVal (VWF (7/6)) 33 ≤ certW76_bcl.getD 33 0 := by decide +kernel
theorem certW76_b34 : certW76.binVal (VWF (7/6)) 34 ≤ certW76_bcl.getD 34 0 := by decide +kernel
theorem certW76_b35 : certW76.binVal (VWF (7/6)) 35 ≤ certW76_bcl.getD 35 0 := by decide +kernel
theorem certW76_b36 : certW76.binVal (VWF (7/6)) 36 ≤ certW76_bcl.getD 36 0 := by decide +kernel
theorem certW76_b37 : certW76.binVal (VWF (7/6)) 37 ≤ certW76_bcl.getD 37 0 := by decide +kernel
theorem certW76_b38 : certW76.binVal (VWF (7/6)) 38 ≤ certW76_bcl.getD 38 0 := by decide +kernel
theorem certW76_b39 : certW76.binVal (VWF (7/6)) 39 ≤ certW76_bcl.getD 39 0 := by decide +kernel
theorem certW76_b40 : certW76.binVal (VWF (7/6)) 40 ≤ certW76_bcl.getD 40 0 := by decide +kernel
theorem certW76_b41 : certW76.binVal (VWF (7/6)) 41 ≤ certW76_bcl.getD 41 0 := by decide +kernel
theorem certW76_b42 : certW76.binVal (VWF (7/6)) 42 ≤ certW76_bcl.getD 42 0 := by decide +kernel
theorem certW76_b43 : certW76.binVal (VWF (7/6)) 43 ≤ certW76_bcl.getD 43 0 := by decide +kernel
theorem certW76_b44 : certW76.binVal (VWF (7/6)) 44 ≤ certW76_bcl.getD 44 0 := by decide +kernel
theorem certW76_b45 : certW76.binVal (VWF (7/6)) 45 ≤ certW76_bcl.getD 45 0 := by decide +kernel
theorem certW76_b46 : certW76.binVal (VWF (7/6)) 46 ≤ certW76_bcl.getD 46 0 := by decide +kernel
theorem certW76_b47 : certW76.binVal (VWF (7/6)) 47 ≤ certW76_bcl.getD 47 0 := by decide +kernel
theorem certW76_b48 : certW76.binVal (VWF (7/6)) 48 ≤ certW76_bcl.getD 48 0 := by decide +kernel
theorem certW76_b49 : certW76.binVal (VWF (7/6)) 49 ≤ certW76_bcl.getD 49 0 := by decide +kernel
theorem certW76_b50 : certW76.binVal (VWF (7/6)) 50 ≤ certW76_bcl.getD 50 0 := by decide +kernel
theorem certW76_b51 : certW76.binVal (VWF (7/6)) 51 ≤ certW76_bcl.getD 51 0 := by decide +kernel

theorem certW76_E : ∀ k < certW76.N + 1, (smul (1 / 2) (certW76.erow k)).ub ≤ certW76_ecl.getD k 0 := by
  intro k hk
  have hN : certW76.N = 52 := rfl
  rw [hN] at hk
  interval_cases k
  exacts [certW76_e0, certW76_e1, certW76_e2, certW76_e3, certW76_e4, certW76_e5, certW76_e6, certW76_e7, certW76_e8, certW76_e9, certW76_e10, certW76_e11, certW76_e12, certW76_e13, certW76_e14, certW76_e15, certW76_e16, certW76_e17, certW76_e18, certW76_e19, certW76_e20, certW76_e21, certW76_e22, certW76_e23, certW76_e24, certW76_e25, certW76_e26, certW76_e27, certW76_e28, certW76_e29, certW76_e30, certW76_e31, certW76_e32, certW76_e33, certW76_e34, certW76_e35, certW76_e36, certW76_e37, certW76_e38, certW76_e39, certW76_e40, certW76_e41, certW76_e42, certW76_e43, certW76_e44, certW76_e45, certW76_e46, certW76_e47, certW76_e48, certW76_e49, certW76_e50, certW76_e51, certW76_e52]

theorem certW76_B : ∀ i < certW76.N, certW76.binVal (VWF (7/6)) i ≤ certW76_bcl.getD i 0 := by
  intro i hi
  have hN : certW76.N = 52 := rfl
  rw [hN] at hi
  interval_cases i
  exacts [certW76_b0, certW76_b1, certW76_b2, certW76_b3, certW76_b4, certW76_b5, certW76_b6, certW76_b7, certW76_b8, certW76_b9, certW76_b10, certW76_b11, certW76_b12, certW76_b13, certW76_b14, certW76_b15, certW76_b16, certW76_b17, certW76_b18, certW76_b19, certW76_b20, certW76_b21, certW76_b22, certW76_b23, certW76_b24, certW76_b25, certW76_b26, certW76_b27, certW76_b28, certW76_b29, certW76_b30, certW76_b31, certW76_b32, certW76_b33, certW76_b34, certW76_b35, certW76_b36, certW76_b37, certW76_b38, certW76_b39, certW76_b40, certW76_b41, certW76_b42, certW76_b43, certW76_b44, certW76_b45, certW76_b46, certW76_b47, certW76_b48, certW76_b49, certW76_b50, certW76_b51]

theorem certW76_sum : (sNF (7/6)).ub + (((List.range (certW76.N + 1)).map fun k => certW76_ecl.getD k 0).sum +
    certW76.mu + ((List.range certW76.N).map fun i => certW76_bcl.getD i 0).sum) ≤ -12865/10000 := by
  decide +kernel

/-- `s_N(κ) + 𝒟₂(V_W; ρ_W, μ_W) ≤ -12865/10000` for `κ = 7/6`, and the penalty is integrable. -/
theorem certW76_D2 : MeasureTheory.IntegrableOn (certW76.toSD.penFn (VW ((7/6 : ℚ) : ℝ)) certW76.mu) (Set.Ioi 0) ∧
    Gq ((7/6 : ℚ) : ℝ) - Gq (((7/6 : ℚ) : ℝ) - 1) + certW76.toSD.D2 (VW ((7/6 : ℚ) : ℝ)) certW76.mu ≤
      ((-12865/10000 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := certW76.D2_le_claims certW76_prob (continuous_VW _) (concave_VW (by norm_num))
    (VWF_eval (7/6)) (by decide +kernel)
    (VW_tail_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide)
    (fun k => certW76_ecl.getD k 0) (fun i => certW76_bcl.getD i 0) certW76_E certW76_B
  have hs := LForm.eval_le_ub (sNF (7/6))
  rw [sNF_eval] at hs
  have ht : (((sNF (7/6)).ub + (((List.range (certW76.N + 1)).map fun k => certW76_ecl.getD k 0).sum +
      certW76.mu + ((List.range certW76.N).map fun i => certW76_bcl.getD i 0).sum) : ℚ) : ℝ) ≤
      ((-12865/10000 : ℚ) : ℝ) := by
    exact_mod_cast certW76_sum
  refine ⟨h1, ?_⟩
  push_cast at ht hs h2 ⊢
  linarith

end FourNum.Frost.Certs
