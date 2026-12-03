import OMAReductions.R_oeis_a138004_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Factorial

namespace DucciCertificate
open OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1
open Function

def value (b : Bool) : ZMod 2 := if b then 1 else 0
def decode (k w : ℕ) (i : Fin k) : ZMod 2 := value (w.testBit i.val)

lemma value_xor (a b : Bool) : value (a ^^ b) = value a + value b := by
  cases a <;> cases b <;> decide

lemma decode_xor (k a b : ℕ) : decode k (a ^^^ b) = decode k a + decode k b := by
  funext i
  exact (congrArg value (Nat.testBit_xor ..)).trans (value_xor ..)

def advance (k mask a d : ℕ) : ℕ :=
  a ^^^ (((a &&& mask) >>> d) ||| ((a <<< (k-d)) &&& mask))

lemma advance_correct {k : ℕ} (hk : 0 < k) (w s : ℕ) :
    decode k (advance k (2^k-1) w ((2^s)%k)) = ducci^[2^s] (decode k w) := by
  funext i
  rw [ducci_iterate_pow_two]
  simp only [decode]
  rw [← value_xor]
  apply congrArg value
  simp only [advance, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one, finRotate_iterate_val hk]
  have hi := i.isLt
  have hd := Nat.mod_lt (2^s) hk
  rw [← Nat.add_mod_mod i.val (2^s) k]
  by_cases h : i.val + 2^s % k < k
  · rw [Nat.mod_eq_of_lt h]
    simp [show ¬ k - 2^s % k ≤ i.val by omega, hi, Nat.add_comm, h]
  · have he : (i.val + 2^s % k) % k = i.val - (k - 2^s % k) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [he]
    simp [show k - 2^s % k ≤ i.val by omega, hi, Nat.add_comm, h]

lemma obstruct {k t m : ℕ} {a b : Fin k → ZMod 2}
    (ht : 0 < t) (ha : a ≠ 0) (haf : ducci^[t] a = a)
    (hb : b ∈ periodicPts ducci) (hbm : ducci^[t] b ≠ b) :
    nontrivialCycleLengths k ≠ {m} := by
  intro hu
  have hfix : IsPeriodicPt ducci t a := haf
  have hmin := minimalPeriod_eq_of_uniform hu ha (mk_mem_periodicPts ht hfix)
  have hd : m ∣ t := hmin ▸ hfix.minimalPeriod_dvd
  exact hbm ((show IsPeriodicPt ducci m b from ducci_iterate_uniform_eq hu hb).trans_dvd hd)

end DucciCertificate

namespace DucciCertificate
open OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1 Function

/-- Scan low binary digits of the exponent. The displacement doubles at each digit. -/
def scan (k mask : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, w => w
  | n+1, e, d, w => scan k mask n (e/2) ((2*d)%k)
      (if e%2 = 1 then advance k mask w d else w)

lemma scan_correct {k : ℕ} (hk : 0 < k) (n e s w : ℕ) (he : e < 2^n) :
    decode k (scan k (2^k-1) n e (2^s%k) w) = ducci^[e * 2^s] (decode k w) := by
  induction n generalizing e s w with
  | zero => have : e = 0 := by simpa using he
            subst e
            simp [scan]
  | succ n ih =>
    have hhalf : e/2 < 2^n := by rw [pow_succ] at he; omega
    have hshift : (2*(2^s%k))%k = 2^(s+1)%k := by rw [pow_succ', Nat.mul_mod_mod]
    rw [scan, hshift, ih _ _ _ hhalf]
    split_ifs with h
    · rw [advance_correct hk, ← iterate_add_apply]
      congr 2
      have hform : e = e/2*2+1 := by omega
      calc e / 2 * 2 ^ (s+1) + 2^s = (e/2*2+1)*2^s := by rw [pow_succ']; ring
           _ = _ := by rw [← hform]
    · have hform : e/2*2 = e := by omega
      rw [pow_succ', ← Nat.mul_assoc, hform]

/-- The XOR of the first n images of a packed word at spacing t. -/
def orbitWord (k fuel t seed : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => orbitWord k fuel t seed n ^^^ scan k (2^k-1) fuel (n*t) 1 seed

lemma ducci_add {k} (a b : Fin k → ZMod 2) : ducci (a+b) = ducci a + ducci b := by
  funext i
  simp only [ducci, Pi.add_apply]
  abel

lemma iter_add {k} (t : ℕ) (a b : Fin k → ZMod 2) :
    ducci^[t] (a+b) = ducci^[t] a + ducci^[t] b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ih, ducci_add, iterate_succ_apply', iterate_succ_apply']

/-- Telescoping the orbit sum leaves only the first and last term. -/
lemma orbit_identity {k} (hk : 1 < k) (n fuel t seed : ℕ) (hn : n*t < 2^fuel) :
    ducci^[t] (decode k (orbitWord k fuel t seed n)) + decode k seed =
      decode k (orbitWord k fuel t seed n) + ducci^[n*t] (decode k seed) := by
  induction n with
  | zero =>
    have hz : decode k 0 = 0 := by funext i; simp [decode,value]
    simp [orbitWord, hz, ducci_iterate_zero]
  | succ n ih =>
    have hlt : n*t < 2^fuel := by rw [Nat.succ_mul] at hn; omega
    have hscan := scan_correct (by omega : 0 < k) fuel (n*t) 0 seed hlt
    simp only [pow_zero, Nat.mod_eq_of_lt hk, mul_one] at hscan
    rw [orbitWord, decode_xor, hscan, iter_add, ← iterate_add_apply]
    rw [Nat.succ_mul, Nat.add_comm (n*t) t]
    have hprev := ih hlt
    abel_nf at hprev ⊢
    linear_combination (norm := abel) hprev

end DucciCertificate

namespace DucciCertificate
open Function OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1

abbrev K : ℕ := 3511^2
abbrev T : ℕ := (2^1755-1)/7
def packed (j : ℕ) := scan K (2^K-1) 1755 (j*T) 1 3

lemma packed_correct {j : ℕ} (hj : j ≤ 7) :
    decode K (packed j) = ducci^[j*T] (decode K 3) := by
  have hlt : j*T < 2^1755 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right T hj) (by decide +kernel)
  simpa only [packed, pow_zero, mul_one, Nat.mod_eq_of_lt (by decide : 1 < K)] using
    scan_correct (k:=K) (by decide) 1755 (j*T) 0 3 hlt

lemma seed_full : ducci^[7*T] (decode K 3) = decode K 3 := by
  have seed : decode K 3 = ducci (decode K 2) := by
    have h := advance_correct (k:=K) (by decide) 2 0
    have hw : advance K (2^K-1) 2 (1%K) = 3 := by decide +kernel
    simpa only [pow_zero, hw, Function.iterate_one] using h
  have hrot (i : Fin K) : (finRotate K)^[2^1755] i = finRotate K i := by
    simpa only [Function.iterate_one] using
      (finRotate_iterate_eq_of_modEq (k:=K) (a:=2^1755) (b:=1) (by decide) (by decide +kernel) i)
  rw [seed, ← Function.iterate_succ_apply]
  have he : (7*T).succ = 2^1755 := by decide +kernel
  rw [he]
  funext i
  rw [ducci_iterate_pow_two, hrot]
  rfl

end DucciCertificate

namespace DucciCertificate
def mark (j : ℕ) := (packed j).testBit 3
set_option maxRecDepth 16000 in
lemma m0 : mark 0 = false := by decide +kernel
set_option maxRecDepth 16000 in
lemma m1 : mark 1 = false := by decide +kernel
set_option maxRecDepth 16000 in
lemma m2 : mark 2 = true := by decide +kernel
set_option maxRecDepth 16000 in
lemma m3 : mark 3 = false := by decide +kernel
set_option maxRecDepth 16000 in
lemma m4 : mark 4 = false := by decide +kernel
set_option maxRecDepth 16000 in
lemma m5 : mark 5 = false := by decide +kernel
set_option maxRecDepth 16000 in
lemma m6 : mark 6 = false := by decide +kernel
end DucciCertificate

namespace DucciCertificate
open Function OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1

lemma projected_nonzero : decode K (orbitWord K 1755 T 3 7) ≠ 0 := by
  intro he
  have hi := congrFun he (⟨3, by decide⟩ : Fin K)
  have hb : (orbitWord K 1755 T 3 7).testBit 3 = true := by
    let bit (n : ℕ) := (orbitWord K 1755 T 3 n).testBit 3
    have hs (n : ℕ) : bit (n+1) = (bit n ^^ mark n) := Nat.testBit_xor _ _ _
    have h0 : bit 0 = false := rfl
    change bit 7 = true
    rw [hs 6, hs 5, hs 4, hs 3, hs 2, hs 1, hs 0, h0]
    rw [m0,m1,m2,m3,m4,m5,m6]
    rfl
  change value ((orbitWord K 1755 T 3 7).testBit 3) = 0 at hi
  rw [hb] at hi
  exact (by decide : value true ≠ 0) hi

lemma seed_moved : ducci^[2*T] (decode K 3) ≠ decode K 3 := by
  rw [← packed_correct (j:=2) (by decide)]
  intro he
  have hi := congrFun he (⟨3, by decide⟩ : Fin K)
  change value (mark 2) = value (Nat.testBit 3 3) at hi
  rw [m2] at hi
  exact (by decide : value true ≠ value (Nat.testBit 3 3)) hi

theorem nonuniform_3511 (m : ℕ) : nontrivialCycleLengths (3511^2) ≠ {m} := by
  let a := decode K (orbitWord K 1755 T 3 7)
  let b := decode K 3
  have hfull : IsPeriodicPt ducci (7*T) b := seed_full
  have hb : b ∈ periodicPts ducci := mk_mem_periodicPts (by decide +kernel : 0 < 7*T) hfull
  have hsum := orbit_identity (k:=K) (by decide) 7 1755 T 3 (by decide +kernel)
  rw [seed_full] at hsum
  have hfix : IsPeriodicPt ducci T a := add_right_cancel hsum
  exact obstruct (by decide +kernel : 0 < 2*T) projected_nonzero (hfix.const_mul 2) hb seed_moved

end DucciCertificate

namespace DucciCertificate
open OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1 Function

theorem nonuniform_1093 (m : ℕ) : nontrivialCycleLengths (1093^2) ≠ {m} := by
  intro h
  have hmin : ∀ s : Fin 364, 0 < s.val → ¬ (1093^2 : ℕ) ∣ 2^s.val-1 := by decide +kernel
  exact not_even_min_ord_of_composite (t:=182) (by decide +kernel) h (by decide)
    (by decide +kernel) (fun s hs hlt => hmin ⟨s,hlt⟩ hs)
    (by exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2))

theorem square_forces_wieferich {p m : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hu : nontrivialCycleLengths (p^2) = {m}) : p^2 ∣ 2^(p-1)-1 := by
  have hs : Odd (p^2) := ho.pow
  have hu' := uniform_of_dvd hs hp.one_lt (by simp [sq] : p ∣ p^2) hu
  have hcop : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ho.not_two_dvd_nat
  have he := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at he
  exact (pow_two_sub_one_dvd_iff hs hu).mpr ((pow_two_sub_one_dvd_iff ho hu').mp
    (pow_two_sub_one_dvd_iff_modEq.mpr he))

/-- A witness at a divisor excludes uniformity at every odd multiple. -/
theorem propagate {d k : ℕ} (hk : Odd k) (hd : 1 < d) (hdvd : d ∣ k)
    (h : ∀ m, nontrivialCycleLengths d ≠ {m}) (m : ℕ) :
    nontrivialCycleLengths k ≠ {m} := fun hu => h m (uniform_of_dvd hk hd hdvd hu)

theorem multiples_of_3511_square {k : ℕ} (hk : Odd k) (h : 3511^2 ∣ k) (m : ℕ) :
    nontrivialCycleLengths k ≠ {m} := propagate hk (by decide) h nonuniform_3511 m

end DucciCertificate

namespace DucciCertificate
def testOdd (j : ℕ) : Bool :=
  let p := 2*j+1
  (256 < p && Nat.gcd p (Nat.factorial 256) != 1) || p ≤ 1 || p == 1093 || p == 3511 || (1 <<< (p-1)) % (p*p) != 1

def testRange : ℕ → ℕ → Bool
  | 0,a => testOdd a
  | n+1,a => testRange n a && testRange n (a+2^n)

theorem from_range {n a j : ℕ} (hb : testRange n a = true) (lo : a ≤ j)
    (hi : j < a+2^n) : testOdd j = true := by
  induction n generalizing a with
  | zero => have : j = a := by simp at hi; omega
            simpa [this, testRange] using hb
  | succ n ih =>
    simp only [testRange, Bool.and_eq_true] at hb
    by_cases ht : j < a+2^n
    · exact ih hb.1 lo ht
    · exact ih hb.2 (by omega) (by rw [pow_succ] at hi; omega)

theorem direct_excludes {p j : ℕ} (hp : Nat.Prime p) (he : p=2*j+1)
    (hpass : testOdd j = true) (hw : p^2 ∣ 2^(p-1)-1) : p=1093 ∨ p=3511 := by
  have hmod := OMA.R_oeis_a138004_R1.pow_two_sub_one_dvd_iff_modEq.mp hw
  change 2^(p-1) % (p^2) = 1 % (p^2) at hmod
  have hp2 : 1 < p*p := by have := hp.two_le; nlinarith
  rw [sq, Nat.mod_eq_of_lt hp2] at hmod
  have := hp.two_le
  by_cases hlarge : 256 < p
  · have hcop := (hp.coprime_factorial_of_lt hlarge).gcd_eq_one
    simpa [testOdd, ← he, hlarge, hcop, Nat.one_shiftLeft, hmod, show ¬p ≤ 1 by omega] using hpass
  · simpa [testOdd, ← he, hlarge, Nat.one_shiftLeft, hmod, show ¬p ≤ 1 by omega] using hpass

end DucciCertificate

namespace DucciCertificate
open OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1
private theorem leaf0 : testRange 12 0 = true := by decide +kernel
private theorem leaf1 : testRange 12 4096 = true := by decide +kernel
private theorem leaf2 : testRange 12 8192 = true := by decide +kernel
private theorem leaf3 : testRange 12 12288 = true := by decide +kernel
private theorem leaf4 : testRange 12 16384 = true := by decide +kernel
private theorem leaf5 : testRange 12 20480 = true := by decide +kernel
private theorem leaf6 : testRange 12 24576 = true := by decide +kernel
private theorem leaf7 : testRange 12 28672 = true := by decide +kernel
private theorem leaf8 : testRange 12 32768 = true := by decide +kernel
private theorem leaf9 : testRange 12 36864 = true := by decide +kernel
private theorem leaf10 : testRange 12 40960 = true := by decide +kernel
private theorem leaf11 : testRange 12 45056 = true := by decide +kernel
private theorem leaf12 : testRange 12 49152 = true := by decide +kernel
private theorem leaf13 : testRange 12 53248 = true := by decide +kernel
private theorem leaf14 : testRange 12 57344 = true := by decide +kernel
private theorem leaf15 : testRange 12 61440 = true := by decide +kernel
private theorem leaf16 : testRange 12 65536 = true := by decide +kernel
private theorem leaf17 : testRange 12 69632 = true := by decide +kernel
private theorem leaf18 : testRange 12 73728 = true := by decide +kernel
private theorem leaf19 : testRange 12 77824 = true := by decide +kernel
private theorem leaf20 : testRange 12 81920 = true := by decide +kernel
private theorem leaf21 : testRange 12 86016 = true := by decide +kernel
private theorem leaf22 : testRange 12 90112 = true := by decide +kernel
private theorem leaf23 : testRange 12 94208 = true := by decide +kernel
private theorem leaf24 : testRange 12 98304 = true := by decide +kernel
private theorem leaf25 : testRange 12 102400 = true := by decide +kernel
private theorem leaf26 : testRange 12 106496 = true := by decide +kernel
private theorem leaf27 : testRange 12 110592 = true := by decide +kernel
private theorem leaf28 : testRange 12 114688 = true := by decide +kernel
private theorem leaf29 : testRange 12 118784 = true := by decide +kernel
private theorem leaf30 : testRange 12 122880 = true := by decide +kernel
private theorem leaf31 : testRange 12 126976 = true := by decide +kernel
private theorem leaf32 : testRange 12 131072 = true := by decide +kernel
private theorem leaf33 : testRange 12 135168 = true := by decide +kernel
private theorem leaf34 : testRange 12 139264 = true := by decide +kernel
private theorem leaf35 : testRange 12 143360 = true := by decide +kernel
private theorem leaf36 : testRange 12 147456 = true := by decide +kernel
private theorem leaf37 : testRange 12 151552 = true := by decide +kernel
private theorem leaf38 : testRange 12 155648 = true := by decide +kernel
private theorem leaf39 : testRange 12 159744 = true := by decide +kernel
private theorem leaf40 : testRange 12 163840 = true := by decide +kernel
private theorem leaf41 : testRange 12 167936 = true := by decide +kernel
private theorem leaf42 : testRange 12 172032 = true := by decide +kernel
private theorem leaf43 : testRange 12 176128 = true := by decide +kernel
private theorem leaf44 : testRange 12 180224 = true := by decide +kernel
private theorem leaf45 : testRange 12 184320 = true := by decide +kernel
private theorem leaf46 : testRange 12 188416 = true := by decide +kernel
private theorem leaf47 : testRange 12 192512 = true := by decide +kernel
private theorem leaf48 : testRange 12 196608 = true := by decide +kernel
private theorem leaf49 : testRange 12 200704 = true := by decide +kernel
private theorem leaf50 : testRange 12 204800 = true := by decide +kernel
private theorem leaf51 : testRange 12 208896 = true := by decide +kernel
private theorem leaf52 : testRange 12 212992 = true := by decide +kernel
private theorem leaf53 : testRange 12 217088 = true := by decide +kernel
private theorem leaf54 : testRange 12 221184 = true := by decide +kernel
private theorem leaf55 : testRange 12 225280 = true := by decide +kernel
private theorem leaf56 : testRange 12 229376 = true := by decide +kernel
private theorem leaf57 : testRange 12 233472 = true := by decide +kernel
private theorem leaf58 : testRange 12 237568 = true := by decide +kernel
private theorem leaf59 : testRange 12 241664 = true := by decide +kernel
private theorem leaf60 : testRange 12 245760 = true := by decide +kernel
private theorem leaf61 : testRange 12 249856 = true := by decide +kernel
private theorem leaf62 : testRange 12 253952 = true := by decide +kernel
private theorem leaf63 : testRange 12 258048 = true := by decide +kernel
private theorem leaf64 : testRange 12 262144 = true := by decide +kernel
private theorem leaf65 : testRange 12 266240 = true := by decide +kernel
private theorem leaf66 : testRange 12 270336 = true := by decide +kernel
private theorem leaf67 : testRange 12 274432 = true := by decide +kernel
private theorem leaf68 : testRange 12 278528 = true := by decide +kernel
private theorem leaf69 : testRange 12 282624 = true := by decide +kernel
private theorem leaf70 : testRange 12 286720 = true := by decide +kernel
private theorem leaf71 : testRange 12 290816 = true := by decide +kernel
private theorem leaf72 : testRange 12 294912 = true := by decide +kernel
private theorem leaf73 : testRange 12 299008 = true := by decide +kernel
private theorem leaf74 : testRange 12 303104 = true := by decide +kernel
private theorem leaf75 : testRange 12 307200 = true := by decide +kernel
private theorem leaf76 : testRange 12 311296 = true := by decide +kernel
private theorem leaf77 : testRange 12 315392 = true := by decide +kernel
private theorem leaf78 : testRange 12 319488 = true := by decide +kernel
private theorem leaf79 : testRange 12 323584 = true := by decide +kernel
private theorem leaf80 : testRange 12 327680 = true := by decide +kernel
private theorem leaf81 : testRange 12 331776 = true := by decide +kernel
private theorem leaf82 : testRange 12 335872 = true := by decide +kernel
private theorem leaf83 : testRange 12 339968 = true := by decide +kernel
private theorem leaf84 : testRange 12 344064 = true := by decide +kernel
private theorem leaf85 : testRange 12 348160 = true := by decide +kernel
private theorem leaf86 : testRange 12 352256 = true := by decide +kernel
private theorem leaf87 : testRange 12 356352 = true := by decide +kernel
private theorem leaf88 : testRange 12 360448 = true := by decide +kernel
private theorem leaf89 : testRange 12 364544 = true := by decide +kernel
private theorem leaf90 : testRange 12 368640 = true := by decide +kernel
private theorem leaf91 : testRange 12 372736 = true := by decide +kernel
private theorem leaf92 : testRange 12 376832 = true := by decide +kernel
private theorem leaf93 : testRange 12 380928 = true := by decide +kernel
private theorem leaf94 : testRange 12 385024 = true := by decide +kernel
private theorem leaf95 : testRange 12 389120 = true := by decide +kernel
private theorem leaf96 : testRange 12 393216 = true := by decide +kernel
private theorem leaf97 : testRange 12 397312 = true := by decide +kernel
private theorem leaf98 : testRange 12 401408 = true := by decide +kernel
private theorem leaf99 : testRange 12 405504 = true := by decide +kernel
private theorem leaf100 : testRange 12 409600 = true := by decide +kernel
private theorem leaf101 : testRange 12 413696 = true := by decide +kernel
private theorem leaf102 : testRange 12 417792 = true := by decide +kernel
private theorem leaf103 : testRange 12 421888 = true := by decide +kernel
private theorem leaf104 : testRange 12 425984 = true := by decide +kernel
private theorem leaf105 : testRange 12 430080 = true := by decide +kernel
private theorem leaf106 : testRange 12 434176 = true := by decide +kernel
private theorem leaf107 : testRange 12 438272 = true := by decide +kernel
private theorem leaf108 : testRange 12 442368 = true := by decide +kernel
private theorem leaf109 : testRange 12 446464 = true := by decide +kernel
private theorem leaf110 : testRange 12 450560 = true := by decide +kernel
private theorem leaf111 : testRange 12 454656 = true := by decide +kernel
private theorem leaf112 : testRange 12 458752 = true := by decide +kernel
private theorem leaf113 : testRange 12 462848 = true := by decide +kernel
private theorem leaf114 : testRange 12 466944 = true := by decide +kernel
private theorem leaf115 : testRange 12 471040 = true := by decide +kernel
private theorem leaf116 : testRange 12 475136 = true := by decide +kernel
private theorem leaf117 : testRange 12 479232 = true := by decide +kernel
private theorem leaf118 : testRange 12 483328 = true := by decide +kernel
private theorem leaf119 : testRange 12 487424 = true := by decide +kernel
private theorem leaf120 : testRange 12 491520 = true := by decide +kernel
private theorem leaf121 : testRange 12 495616 = true := by decide +kernel
private theorem leaf122 : testRange 12 499712 = true := by decide +kernel
private theorem leaf123 : testRange 12 503808 = true := by decide +kernel
private theorem leaf124 : testRange 12 507904 = true := by decide +kernel
private theorem leaf125 : testRange 12 512000 = true := by decide +kernel
private theorem leaf126 : testRange 12 516096 = true := by decide +kernel
private theorem leaf127 : testRange 12 520192 = true := by decide +kernel

private theorem combine {n a : ℕ} (left : testRange n a = true)
    (right : testRange n (a + 2^n) = true) : testRange (n+1) a = true :=
  by simp [testRange,left,right]

theorem checkedRange : testRange 19 0 = true := (combine (combine (combine (combine (combine (combine (combine leaf0 leaf1) (combine leaf2 leaf3)) (combine (combine leaf4 leaf5) (combine leaf6 leaf7))) (combine (combine (combine leaf8 leaf9) (combine leaf10 leaf11)) (combine (combine leaf12 leaf13) (combine leaf14 leaf15)))) (combine (combine (combine (combine leaf16 leaf17) (combine leaf18 leaf19)) (combine (combine leaf20 leaf21) (combine leaf22 leaf23))) (combine (combine (combine leaf24 leaf25) (combine leaf26 leaf27)) (combine (combine leaf28 leaf29) (combine leaf30 leaf31))))) (combine (combine (combine (combine (combine leaf32 leaf33) (combine leaf34 leaf35)) (combine (combine leaf36 leaf37) (combine leaf38 leaf39))) (combine (combine (combine leaf40 leaf41) (combine leaf42 leaf43)) (combine (combine leaf44 leaf45) (combine leaf46 leaf47)))) (combine (combine (combine (combine leaf48 leaf49) (combine leaf50 leaf51)) (combine (combine leaf52 leaf53) (combine leaf54 leaf55))) (combine (combine (combine leaf56 leaf57) (combine leaf58 leaf59)) (combine (combine leaf60 leaf61) (combine leaf62 leaf63)))))) (combine (combine (combine (combine (combine (combine leaf64 leaf65) (combine leaf66 leaf67)) (combine (combine leaf68 leaf69) (combine leaf70 leaf71))) (combine (combine (combine leaf72 leaf73) (combine leaf74 leaf75)) (combine (combine leaf76 leaf77) (combine leaf78 leaf79)))) (combine (combine (combine (combine leaf80 leaf81) (combine leaf82 leaf83)) (combine (combine leaf84 leaf85) (combine leaf86 leaf87))) (combine (combine (combine leaf88 leaf89) (combine leaf90 leaf91)) (combine (combine leaf92 leaf93) (combine leaf94 leaf95))))) (combine (combine (combine (combine (combine leaf96 leaf97) (combine leaf98 leaf99)) (combine (combine leaf100 leaf101) (combine leaf102 leaf103))) (combine (combine (combine leaf104 leaf105) (combine leaf106 leaf107)) (combine (combine leaf108 leaf109) (combine leaf110 leaf111)))) (combine (combine (combine (combine leaf112 leaf113) (combine leaf114 leaf115)) (combine (combine leaf116 leaf117) (combine leaf118 leaf119))) (combine (combine (combine leaf120 leaf121) (combine leaf122 leaf123)) (combine (combine leaf124 leaf125) (combine leaf126 leaf127)))))))

theorem bounded_squares {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hlt : p < 1048576)
    (m : ℕ) : nontrivialCycleLengths (p^2) ≠ {m} := by
  intro hu
  obtain ⟨j,hj⟩ := ho
  have hpass := from_range (j:=j) checkedRange (Nat.zero_le j) (by omega)
  rcases direct_excludes hp hj hpass (square_forces_wieferich hp ⟨j,hj⟩ hu) with h | h
  · rw [h] at hu; exact nonuniform_1093 m hu
  · rw [h] at hu; exact nonuniform_3511 m hu

theorem bounded_square_divisors {p k : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hlt : p < 1048576) (hk : Odd k) (hpk : p^2 ∣ k) (m : ℕ) :
    nontrivialCycleLengths k ≠ {m} := by
  apply propagate hk _ hpk (bounded_squares hp ho hlt) m
  have := hp.two_le
  nlinarith

end DucciCertificate

theorem OMA.solution : OMA.R_oeis_a138004_R1_H1_R1.H1 :=
  fun _ hp ho bound => DucciCertificate.bounded_squares hp ho bound
