import Triples

namespace PrimeTriples

/-- Two adjacent Farey fractions leave no room for a fraction with smaller denominator. -/
private theorem between {a b c d z v : ℕ} (det : c*b=a*d+1)
    (left : a*v < b*z) (right : d*z < c*v) : b+d ≤ v := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show a*v+1 ≤ b*z by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d*z+1 ≤ c*v by omega)
  have I := congrArg (d*·) hi
  have J := congrArg (b*·) hj
  have K := congrArg (·*v) det
  change d*(b*z) = d*(a*v+1+i) at I
  change b*(c*v) = b*(d*z+1+j) at J
  change (c*b)*v = (a*d+1)*v at K
  nlinarith [Nat.zero_le (d*i), Nat.zero_le (b*j)]

/-- No integer solution can equal this intermediate reduced fraction. -/
private theorem not_middle {A p z v c d w : ℕ} (vz : v.Coprime z) (dc : d.Coprime c)
    (hv : 0 < v) (eq : z^5=A*v^5+p^5*w) (hmod : ¬p^5 ∣ c^5-A*d^5) :
    d*z ≠ c*v := by
  intro h
  have vd : v ∣ d := vz.dvd_of_dvd_mul_right (h ▸ Nat.dvd_mul_left v c)
  have dv : d ∣ v := dc.dvd_of_dvd_mul_left (h ▸ Nat.dvd_mul_right d z)
  obtain rfl := Nat.dvd_antisymm vd dv
  have zc : z=c := Nat.eq_of_mul_eq_mul_left hv (by simpa [Nat.mul_comm] using h)
  subst c
  apply hmod
  rw [eq, Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_right _ _

private def pass (p A L M a b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (c,d) :: tail =>
    decide (0 < d ∧ c*b=a*d+1 ∧ M < b+d) &&
    (decide (2*p^5*d^5 < (c^5-A*d^5)*L^5) ||
      (decide (d.Coprime c ∧ ¬p^5 ∣ c^5-A*d^5) && pass p A L M c d tail))

private theorem pass_sound {p A L M z v w : ℕ} (hv : 0 < v) (vmax : v ≤ M)
    (vz : v.Coprime z) (eq : z^5=A*v^5+p^5*w) (error : w*L^5 ≤ 2*v^5)
    (tail : List (ℕ × ℕ)) {a b : ℕ} (left : a*v < b*z)
    (ok : pass p A L M a b tail = true) : False := by
  induction tail generalizing a b with
  | nil => simp [pass] at ok
  | cons cd rest ih =>
    obtain ⟨c,d⟩ := cd
    simp only [pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have ⟨⟨hd,det,order⟩,casework⟩ := ok
    have right : c*v ≤ d*z := by
      by_contra! h
      have := between det left h
      omega
    rcases casework with gap | ⟨⟨dc,hmod⟩,next⟩
    · have kd : A*d^5 ≤ c^5 := by
        by_contra! h
        rw [Nat.sub_eq_zero_of_le h.le] at gap
        simp at gap
      have delta := Nat.sub_add_cancel kd
      have upper := Nat.mul_le_mul_left (p^5*d^5) error
      have strict := Nat.mul_lt_mul_of_pos_right gap (pow_pos hv 5)
      have comp := Nat.mul_le_mul_right (L^5) (Nat.pow_le_pow_left right 5)
      rw [mul_pow, mul_pow, eq] at comp
      have K := congrArg (fun t : ℕ => t*v^5*L^5) delta
      change ((c^5-A*d^5)+A*d^5)*v^5*L^5 = c^5*v^5*L^5 at K
      nlinarith only [upper,strict,comp,K]
    · exact ih (lt_of_le_of_ne right (not_middle vz dc hv eq hmod).symm) next

/-- A row certifies a whole range L ≤ q ≤ H, with q < r < p*q. -/
def band (p L H : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a,b) :: tail => decide (0 < b ∧ a^5 ≤ (p^5+1)*b^5) &&
      pass p (p^5+1) L (p*H^2) a b tail

theorem band_sound {p q r z L H : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p<q) (qr : q<r) (bal : r<p*q) (lo : L≤q) (hi : q≤H)
    (row : List (ℕ × ℕ)) (cert : band p L H row) :
    (p^5+1)*(q*r)^5+p^5*(q^5+r^5) ≠ z^5 := by
  intro eq
  cases row with
  | nil => simp [band] at cert
  | cons ab tail =>
    obtain ⟨a,b⟩ := ab
    simp only [band,Bool.and_eq_true,decide_eq_true_eq] at cert
    have ⟨⟨hb,lower⟩,passcert⟩ := cert
    have vpos := Nat.mul_pos hq.pos hr.pos
    have vmax : q*r ≤ p*H^2 := calc
      q*r ≤ H*(p*H) := by gcongr; exact bal.le.trans (Nat.mul_le_mul_left _ hi)
      _ = _ := by ring
    have E : (q^5+r^5)*L^5 ≤ 2*(q*r)^5 := by
      have qsmall := Nat.mul_le_mul_left (q^5) (Nat.pow_le_pow_left (lo.trans qr.le) 5)
      have rsmall := Nat.mul_le_mul_left (r^5) (Nat.pow_le_pow_left lo 5)
      rw [mul_pow]
      nlinarith only [qsmall,rsmall]
    have low := Nat.mul_le_mul_right ((q*r)^5) lower
    have left : a*(q*r)<b*z := by
      by_contra! h
      have bad := Nat.pow_le_pow_left h 5
      rw [mul_pow, mul_pow,←eq] at bad
      have positive := Nat.mul_pos (pow_pos hb 5) (Nat.mul_pos (pow_pos hp.pos 5)
        (Nat.add_pos_left (pow_pos hq.pos 5) (r^5)))
      nlinarith only [low,bad,positive]
    exact pass_sound vpos vmax (root_coprime hp hq hr pq qr eq).symm eq.symm E tail left passcert

def bands (p target L : ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => decide (target < L)
  | (H,row)::tail => band p L H row && bands p target (H+1) tail

theorem bands_sound {p q r z target L : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p<q) (qr : q<r) (bal : r<p*q) (lo : L≤q) (hi : q≤target)
    (rows : List (ℕ × List (ℕ × ℕ))) (ok : bands p target L rows) :
    (p^5+1)*(q*r)^5+p^5*(q^5+r^5) ≠ z^5 := by
  induction rows generalizing L with
  | nil => simp [bands] at ok; omega
  | cons head tail ih =>
    rcases head with ⟨H,row⟩
    simp only [bands,Bool.and_eq_true] at ok
    by_cases within : q ≤ H
    · exact band_sound hp hq hr pq qr bal lo within row ok.1
    · exact ih (by omega) ok.2

def shortRow (p q : ℕ) (row : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (¬ q.Prime ∨ q ≤ p) ||
  chain ((p^5+1)*q^5+p^5) ((p*q)^5) (p*q-1) (max (q+1) (5*p^4/(3*q)+1)) row

theorem shortRow_sound {p q r z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (qr : q<r) (bal : r<p*q) (row : List (ℕ × ℕ × ℕ × ℕ))
    (ok : shortRow p q row) : (p^5+1)*(q*r)^5+p^5*(q^5+r^5) ≠ z^5 := by
  intro eq
  have pos := hq.pos
  simp only [shortRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (h|h)|h
  · exact h hq
  · omega
  have gap := balanced_gap hp.pos pq.le qr.le eq
  have bound : 5*p^4/(3*q) < r := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using gap)
  have proof := chain_sound (pow_pos (Nat.mul_pos hp.pos hq.pos) 5) row h
    (show max (q+1) (5*p^4/(3*q)+1) ≤ r by omega)
    (show ((p^5+1)*q^5+p^5)*r^5+(p*q)^5 = z^5 by rw [← eq]; ring)
  omega

def shortBlock (p start : ℕ) : List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | [] => true
  | row::rows => shortRow p start row && shortBlock p (start+1) rows

theorem shortAdvance {p q r z : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p<q) (qr : q<r)
    (bal : r<p*q) (eq : (p^5+1)*(q*r)^5+p^5*(q^5+r^5)=z^5)
    (start : ℕ) (rows : List (List (ℕ × ℕ × ℕ × ℕ))) (lo : start≤q)
    (ok : shortBlock p start rows) : start+rows.length ≤ q := by
  induction rows generalizing start with
  | nil => simpa using lo
  | cons row rows ih =>
    simp only [shortBlock,Bool.and_eq_true] at ok
    have next : start+1 ≤ q := by
      by_contra! no
      have same : start=q := by omega
      subst start
      exact shortRow_sound hp hq pq qr bal row ok.1 eq
    have := ih (start+1) next ok.2
    simp only [List.length_cons]
    omega

end PrimeTriples
