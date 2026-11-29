import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1

namespace Erdos1052.ExponentObstructions
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1 (prime_of_cert)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem exponent_factor {q d : ℕ} (h : (11 : ZMod q)^d = -1) : q ∣ 1+11^d := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  rw [h, add_neg_cancel]

private theorem cert17029 : Nat.Prime 17029 := by
  apply prime_of_cert 17029 10 (List.replicate 2 2 ++ List.replicate 2 3 ++ [11] ++ [43]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert147457 : Nat.Prime 147457 := by
  apply prime_of_cert 147457 10 (List.replicate 14 2 ++ List.replicate 2 3) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert385531 : Nat.Prime 385531 := by
  apply prime_of_cert 385531 26 ([2] ++ [3] ++ [5] ++ [71] ++ [181]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert1097729 : Nat.Prime 1097729 := by
  apply prime_of_cert 1097729 3 (List.replicate 14 2 ++ [67]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert1376257 : Nat.Prime 1376257 := by
  apply prime_of_cert 1376257 5 (List.replicate 16 2 ++ [3] ++ [7]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert1589249 : Nat.Prime 1589249 := by
  apply prime_of_cert 1589249 3 (List.replicate 14 2 ++ [97]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert3850241 : Nat.Prime 3850241 := by
  apply prime_of_cert 3850241 3 (List.replicate 14 2 ++ [5] ++ [47]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert10027009 : Nat.Prime 10027009 := by
  apply prime_of_cert 10027009 7 (List.replicate 16 2 ++ List.replicate 2 3 ++ [17]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert91865089 : Nat.Prime 91865089 := by
  apply prime_of_cert 91865089 19 (List.replicate 14 2 ++ List.replicate 2 3 ++ [7] ++ [89]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert236716033 : Nat.Prime 236716033 := by
  apply prime_of_cert 236716033 5 (List.replicate 18 2 ++ [3] ++ [7] ++ [43]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert363282433 : Nat.Prime 363282433 := by
  apply prime_of_cert 363282433 5 (List.replicate 14 2 ++ [3] ++ [19] ++ [389]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem cert1191813121 : Nat.Prime 1191813121 := by
  apply prime_of_cert 1191813121 17 (List.replicate 13 2 ++ List.replicate 2 3 ++ [5] ++ [53] ++ [61]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert1840545793 : Nat.Prime 1840545793 := by
  apply prime_of_cert 1840545793 5 (List.replicate 15 2 ++ List.replicate 2 3 ++ List.replicate 2 79) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem cert2383626241 : Nat.Prime 2383626241 := by
  apply prime_of_cert 2383626241 21 (List.replicate 14 2 ++ List.replicate 2 3 ++ [5] ++ [53] ++ [61]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert51358679041 : Nat.Prime 51358679041 := by
  apply prime_of_cert 51358679041 7 (List.replicate 14 2 ++ [3] ++ [5] ++ [53] ++ [3943]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem cert184683593729 : Nat.Prime 184683593729 := by
  apply prime_of_cert 184683593729 3 (List.replicate 32 2 ++ [43]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem cert1819992391681 : Nat.Prime 1819992391681 := by
  apply prime_of_cert 1819992391681 41 (List.replicate 30 2 ++ [3] ++ [5] ++ [113]) (by decide +kernel)
  intro r hr
  simp [List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

/-- In the two 487 patterns the large exponent avoids every odd multiple of each listed index. -/
theorem forbidden_exponents {a e : ℕ} {P : Finset ℕ}
    (ha4 : a%4=2) (five : 5 ∈ P) (no13 : 13 ∉ P)
    (seven : ∀ p ∈ P, 7 ∣ p+1 → p=223 ∨ p=307)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) :
    ∀ d ∈ ([8192*7, 8192*9, 8192*17, 8192*19, 8192*43, 8192*47, 8192*53, 8192*61, 8192*67, 8192*79, 8192*89, 8192*97, 2^29, 2^31] : List ℕ), e%(2*d) ≠ d := by
  obtain ⟨reach, _, unique, occupied, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 11)) balance
  have ban3 (p : ℕ) (hp : p ∈ P) (ne : p ≠ 5) (dv : 3 ∣ p+1) : False :=
    ne (unique 3 (by decide) (by decide) (by decide) p hp 5 five dv (by decide))
  have ban5 := occupied 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha4)
  intro d hd h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have dv := (exponent_factor (q := 1376257) (d := 57344) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1376257 cert1376257 (by decide) (by decide) dv
    exact no13 (reach 13 (by decide) (by decide) (by decide) 1376257 h0 (by decide))
  · have dv := (exponent_factor (q := 147457) (d := 73728) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 147457 cert147457 (by decide) (by decide) dv
    have h1 := reach 17 (by norm_num) (by decide) (by decide) 147457 h0 (by decide)
    exact ban3 17 h1 (by decide) (by decide)
  · have dv := (exponent_factor (q := 10027009) (d := 139264) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 10027009 cert10027009 (by decide) (by decide) dv
    exact ban5 10027009 h0 (by decide)
  · have dv := (exponent_factor (q := 363282433) (d := 155648) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 363282433 cert363282433 (by decide) (by decide) dv
    have h1 := reach 71 (by norm_num) (by decide) (by decide) 363282433 h0 (by decide)
    exact ban3 71 h1 (by decide) (by decide)
  · have dv := (exponent_factor (q := 236716033) (d := 352256) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 236716033 cert236716033 (by decide) (by decide) dv
    have h1 := reach 385531 cert385531 (by decide) (by decide) 236716033 h0 (by decide)
    rcases seven 385531 h1 (by decide) with hs | hs <;> omega
  · have dv := (exponent_factor (q := 3850241) (d := 385024) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 3850241 cert3850241 (by decide) (by decide) dv
    exact ban3 3850241 h0 (by decide) (by decide)
  · have dv := (exponent_factor (q := 51358679041) (d := 434176) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 51358679041 cert51358679041 (by decide) (by decide) dv
    have h1 := reach 293 (by norm_num) (by decide) (by decide) 51358679041 h0 (by decide)
    exact ban3 293 h1 (by decide) (by decide)
  · have dv := (exponent_factor (q := 2383626241) (d := 499712) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 2383626241 cert2383626241 (by decide) (by decide) dv
    have h1 := reach 1191813121 cert1191813121 (by decide) (by decide) 2383626241 h0 (by decide)
    have h2 := reach 47 (by norm_num) (by decide) (by decide) 1191813121 h1 (by decide)
    exact ban3 47 h2 (by decide) (by decide)
  · have dv := (exponent_factor (q := 1097729) (d := 548864) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1097729 cert1097729 (by decide) (by decide) dv
    exact ban3 1097729 h0 (by decide) (by decide)
  · have dv := (exponent_factor (q := 1840545793) (d := 647168) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1840545793 cert1840545793 (by decide) (by decide) dv
    have h1 := reach 313 (by norm_num) (by decide) (by decide) 1840545793 h0 (by decide)
    have h2 := reach 157 (by norm_num) (by decide) (by decide) 313 h1 (by decide)
    have h3 := reach 79 (by norm_num) (by decide) (by decide) 157 h2 (by decide)
    exact ban5 79 h3 (by decide)
  · have dv := (exponent_factor (q := 91865089) (d := 729088) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 91865089 cert91865089 (by decide) (by decide) dv
    exact ban5 91865089 h0 (by decide)
  · have dv := (exponent_factor (q := 1589249) (d := 794624) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1589249 cert1589249 (by decide) (by decide) dv
    exact ban3 1589249 h0 (by decide) (by decide)
  · have dv := (exponent_factor (q := 1819992391681) (d := 536870912) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 1819992391681 cert1819992391681 (by decide) (by decide) dv
    have h1 := reach 17029 cert17029 (by decide) (by decide) 1819992391681 h0 (by decide)
    exact ban5 17029 h1 (by decide)
  · have dv := (exponent_factor (q := 184683593729) (d := 2147483648) (by reduce_mod_char)).trans (one_add_pow_dvd_of_odd_mul h)
    have h0 := seed 184683593729 cert184683593729 (by decide) (by decide) dv
    exact ban3 184683593729 h0 (by decide) (by decide)

#print axioms forbidden_exponents
end Erdos1052.ExponentObstructions
