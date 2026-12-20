-- SPDX-License-Identifier: MIT
/-
  SpectralSquare.lean

  Machine-checked parts of the notes
  "Spectral bases of Z_n when n+1 is a square" (notes/spectral-square-notes.pdf).

  Checked with Lean 4.36.0, core library only (no Mathlib):   lean SpectralSquare.lean

  WHAT IS PROVED HERE
    * `idem_left`, `idem_right`      Lemma 2.1: complementary pairs are idempotent
    * `pythagorean_criterion`        Corollary 2.2, first part
    * `ex24`, `ex288`, ...           the examples, by evaluation
    * `tri_*`                        Proposition 3.2(E): triangular numbers, even c
    * `plus_*`, `minus_*`            Proposition 3.2(O): the pair {t^2, c^2 - t^2}, for any t with 4 | t
    * `two_pow_add_one_sq`           Lemma 4.1(a): 2^s + 1 = t^2 implies s = 3
    * `coprime_mul_sq`               coprime factors of a square are squares
    * `even_case_impossible`,
      `plus_case`, `minus_case`      the three cases in the proof of Theorem 4.2
    * `family_I`, `family_II`,
      `family_III`                   Theorem 5.1: the three families satisfy (c^2-1) | (ab)^2
    * `consecutive_squares`          Lemma 6.1(a); Lemma 6.1(b) is `plus_complementary`/`minus_complementary`
    * `basis2400`, `basis9408`,
      `basis4704`                    the three numbers of Theorem 6.4, by evaluation

  WHAT IS NOT FORMALIZED HERE
    * the definition of the spectral basis through prime factorization, and its uniqueness (CRT);
    * Lemma 3.1 (if c^2 - 1 has two prime factors then c is even or c = 2^(s+1) +- 1);
    * Theorem 4.4 (it cites Darmon-Merel and Gyory) and Lemma 4.1(b),(c) for exponents above 2;
    * the case analysis in the proof of Theorem 6.4 (three prime factors);
    * infinitude of the families (Pell equations) and the computational statements.
  With Mathlib these would be stated using `Nat.primeFactors` and `ZMod`.
-/

namespace SpectralSquare

/-! ## Definitions -/

/-- `e` is idempotent modulo `n`. -/
def IsIdem (n e : Nat) : Prop := e * e % n = e % n

/-- `x` and `y` are complementary modulo `n` in the strong sense used in the notes:
their sum is exactly `n + 1` and their product is divisible by `n`. -/
def Complementary (n x y : Nat) : Prop := x + y = n + 1 ∧ n ∣ x * y

/-! ## Lemma 2.1 and Corollary 2.2 -/

theorem idem_left {n x y : Nat} (h : Complementary n x y) : IsIdem n x := by
  obtain ⟨hs, k, hk⟩ := h
  unfold IsIdem
  have e : x * x + n * k = n * x + x := by
    rw [← hk, ← Nat.mul_add, hs, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  have h1 : (x * x + n * k) % n = x * x % n := Nat.add_mul_mod_self_left ..
  have h2 : (n * x + x) % n = x % n := Nat.mul_add_mod ..
  rw [← h1, e, h2]

theorem Complementary.symm {n x y : Nat} (h : Complementary n x y) : Complementary n y x := by
  obtain ⟨hs, hd⟩ := h
  exact ⟨by omega, by rwa [Nat.mul_comm]⟩

theorem idem_right {n x y : Nat} (h : Complementary n x y) : IsIdem n y := idem_left h.symm

/-- Corollary 2.2: for a Pythagorean triple, `a^2` and `b^2` are complementary modulo `c^2 - 1`
exactly when `(c^2 - 1) ∣ (ab)^2`. -/
theorem pythagorean_criterion {a b c : Nat} (hc : 0 < c) (h : a * a + b * b = c * c) :
    Complementary (c * c - 1) (a * a) (b * b) ↔ (c * c - 1) ∣ (a * b) * (a * b) := by
  have hpos : 0 < c * c := Nat.mul_pos hc hc
  have e : (a * a) * (b * b) = (a * b) * (a * b) := by grind
  unfold Complementary
  rw [e]
  constructor
  · exact fun h' => h'.2
  · exact fun h' => ⟨by omega, h'⟩

/-! ## The examples -/

theorem ex24 : Complementary 24 9 16 := by unfold Complementary; decide
theorem ex288 : Complementary 288 225 64 := by unfold Complementary; decide
theorem ex24_residues : 9 % 8 = 1 ∧ 9 % 3 = 0 ∧ 16 % 3 = 1 ∧ 16 % 8 = 0 := by decide
theorem ex288_residues : 225 % 32 = 1 ∧ 225 % 9 = 0 ∧ 64 % 9 = 1 ∧ 64 % 32 = 0 := by decide
theorem ex24_pythagorean : 3 * 3 + 4 * 4 = 5 * 5 ∧ 5 * 5 - 1 = 24 := by decide
theorem ex288_pythagorean : 15 * 15 + 8 * 8 = 17 * 17 ∧ 17 * 17 - 1 = 288 := by decide

/-- The three-factor examples of index one: Pythagorean quadruples. -/
theorem ex2400 : 15 * 15 + 40 * 40 + 24 * 24 = 2400 + 1 ∧ 2400 + 1 = 49 * 49 := by decide
theorem ex9408 : 63 * 63 + 56 * 56 + 48 * 48 = 9408 + 1 ∧ 9408 + 1 = 97 * 97 := by decide

/-! ## Proposition 3.2(E): even `c = 2(k+1)`

Here `c - 1 = 2k+1`, `c + 1 = 2k+3`, `T_c = (k+1)(2k+3)` and `T_{c-1} = (k+1)(2k+1)`. -/

theorem tri_complementary (k : Nat) :
    Complementary ((2*k+1) * (2*k+3)) ((k+1) * (2*k+3)) ((k+1) * (2*k+1)) := by
  refine ⟨by grind, ⟨(k+1) * (k+1), by grind⟩⟩

theorem tri_mod_one (k : Nat) : (k+1) * (2*k+3) % (2*k+1) = 1 % (2*k+1) := by
  have e : (k+1) * (2*k+3) = (2*k+1) * (k+2) + 1 := by grind
  rw [e, Nat.mul_add_mod]

theorem tri_mod_one' (k : Nat) : (k+1) * (2*k+1) % (2*k+3) = 1 % (2*k+3) := by
  have e : (k+1) * (2*k+1) = (2*k+3) * k + 1 := by grind
  rw [e, Nat.mul_add_mod]

theorem tri_mod_zero (k : Nat) : (k+1) * (2*k+3) % (2*k+3) = 0 := Nat.mul_mod_left ..
theorem tri_mod_zero' (k : Nat) : (k+1) * (2*k+1) % (2*k+1) = 0 := Nat.mul_mod_left ..

/-! ## Proposition 3.2(O): odd `c = 2t ± 1` with `4 ∣ t` (in the notes `t = 2^s`, `s ≥ 2`) -/

/-- Case `c = 2t + 1`: `n = 4t(t+1)`, basis `{t^2, (t+1)(3t+1)}`. -/
theorem plus_complementary (t : Nat) (h : 4 ∣ t) :
    Complementary (4 * t * (t+1)) (t * t) ((t+1) * (3*t+1)) := by
  obtain ⟨j, rfl⟩ := h
  refine ⟨by grind, ⟨j * (12*j+1), by grind⟩⟩

theorem plus_sum_is_square (t : Nat) : t * t + (t+1) * (3*t+1) = (2*t+1) * (2*t+1) := by grind

theorem plus_mod_one (t : Nat) : t * t % (t+1) = 1 % (t+1) := by
  cases t with
  | zero => rfl
  | succ u =>
    have e : (u+1) * (u+1) = (u+1+1) * u + 1 := by grind
    rw [e, Nat.mul_add_mod]

theorem plus_mod_one' (t : Nat) (h : 4 ∣ t) : (t+1) * (3*t+1) % (4*t) = 1 % (4*t) := by
  obtain ⟨j, rfl⟩ := h
  have e : (4*j+1) * (3*(4*j)+1) = (4*(4*j)) * (3*j+1) + 1 := by grind
  rw [e, Nat.mul_add_mod]

theorem plus_mod_zero (t : Nat) (h : 4 ∣ t) : t * t % (4*t) = 0 := by
  obtain ⟨j, rfl⟩ := h
  have e : (4*j) * (4*j) = (4*(4*j)) * j := by grind
  rw [e, Nat.mul_mod_right]

/-- Case `c = 2t - 1`, written with `Q = t - 1 = 4i + 3`: `n = 4(Q+1)Q`, basis `{(Q+1)^2, Q(3Q+2)}`. -/
theorem minus_complementary (Q : Nat) (h : Q % 4 = 3) :
    Complementary (4 * (Q+1) * Q) ((Q+1) * (Q+1)) (Q * (3*Q+2)) := by
  obtain ⟨i, rfl⟩ : ∃ i, Q = 4*i+3 := ⟨Q / 4, by omega⟩
  refine ⟨by grind, ⟨(i+1) * (12*i+11), by grind⟩⟩

theorem minus_sum_is_square (Q : Nat) :
    (Q+1) * (Q+1) + Q * (3*Q+2) = (2*Q+1) * (2*Q+1) := by grind

theorem minus_mod_one (Q : Nat) : (Q+1) * (Q+1) % Q = 1 % Q := by
  have e : (Q+1) * (Q+1) = Q * (Q+2) + 1 := by grind
  rw [e, Nat.mul_add_mod]

theorem minus_mod_one' (Q : Nat) (h : Q % 4 = 3) : Q * (3*Q+2) % (4*(Q+1)) = 1 % (4*(Q+1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, Q = 4*i+3 := ⟨Q / 4, by omega⟩
  have e : (4*i+3) * (3*(4*i+3)+2) = (4*(4*i+3+1)) * (3*i+2) + 1 := by grind
  rw [e, Nat.mul_add_mod]

/-- `4^s = (2^s)^2`, linking the statements above to the notes. -/
theorem four_pow (s : Nat) : 4 ^ s = 2 ^ s * 2 ^ s := by
  rw [← Nat.mul_pow]

theorem four_dvd_two_pow {s : Nat} (hs : 2 ≤ s) : 4 ∣ 2 ^ s := by
  obtain ⟨r, rfl⟩ : ∃ r, s = 2 + r := ⟨s - 2, by omega⟩
  exact ⟨2 ^ r, by rw [Nat.pow_add]⟩

/-! ## Lemma 4.1(a) and the coprime-square lemma -/

/-- An odd divisor of a power of two is `1`. -/
theorem odd_dvd_two_pow (d k : Nat) (h : d ∣ 2 ^ k) (hd : d % 2 = 1) : d = 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hc : Nat.Coprime d 2 := by
      have h1 := Nat.gcd_dvd_right d 2
      have h2 := Nat.gcd_dvd_left d 2
      have h3 := Nat.le_of_dvd (by decide) h1
      have h4 : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_right d (by decide)
      unfold Nat.Coprime
      rcases (by omega : Nat.gcd d 2 = 1 ∨ Nat.gcd d 2 = 2) with h | h
      · exact h
      · rw [h] at h2; omega
    rw [Nat.pow_succ] at h
    exact ih (hc.dvd_of_dvd_mul_right h)

theorem two_pow_eq_two {j : Nat} (h : 2 ^ j = 2) : j = 1 := by
  match j, h with
  | 0, h => simp at h
  | 1, _ => rfl
  | j + 2, h =>
    have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Lemma 4.1(a): if `2^s + 1` is a perfect square then `s = 3`. -/
theorem two_pow_add_one_sq {s t : Nat} (h : 2 ^ s + 1 = t * t) : s = 3 := by
  -- t is odd
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hs0 : s ≠ 0 := by
    intro h0; subst h0
    have : t * t = 2 := by simpa using h.symm
    have h1 : t ≤ 1 ∨ 2 ≤ t := by omega
    rcases h1 with h1 | h1
    · have := Nat.mul_le_mul h1 h1; omega
    · have := Nat.mul_le_mul h1 h1; omega
  have heven : 2 ^ s % 2 = 0 := by
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [Nat.pow_succ]; omega
  have htodd : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have : t * t % 2 = 0 := by rw [Nat.mul_mod, h0]
      omega
    · exact h1
  obtain ⟨w, rfl⟩ : ∃ w, t = 2 * w + 1 := ⟨t / 2, by omega⟩
  have e : 2 ^ s = 4 * (w * (w + 1)) := by grind
  -- s ≥ 2 and 2^(s-2) = w (w+1)
  have hs2 : 2 ≤ s := by
    rcases (by omega : s = 1 ∨ 2 ≤ s) with h1 | h1
    · subst h1; omega
    · exact h1
  obtain ⟨r, rfl⟩ : ∃ r, s = 2 + r := ⟨s - 2, by omega⟩
  have e' : 2 ^ r = w * (w + 1) := by
    rw [Nat.pow_add] at e; omega
  -- the odd one of w, w+1 equals 1
  have hw : w = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · have : w + 1 = 1 := odd_dvd_two_pow (w + 1) r ⟨w, by rw [e', Nat.mul_comm]⟩ (by omega)
      have : w = 0 := by omega
      subst this
      have := Nat.pow_pos (n := r) (show 0 < 2 by decide)
      omega
    · exact odd_dvd_two_pow w r ⟨w + 1, e'⟩ h1
  subst hw
  have : r = 1 := two_pow_eq_two (by simpa using e')
  omega

/-- If `x * y` is a perfect square and `gcd x y = 1`, then `x` is a perfect square. -/
theorem coprime_mul_sq {x y a : Nat} (hg : Nat.gcd x y = 1) (h : x * y = a * a) :
    ∃ u, x = u * u := by
  refine ⟨Nat.gcd a x, ?_⟩
  have h1 : Nat.gcd (a ^ 2) (x ^ 2) = (Nat.gcd a x) ^ 2 := Nat.pow_gcd_pow
  have h2 : a ^ 2 = x * y := by rw [h, Nat.pow_two]
  have h3 : x ^ 2 = x * x := Nat.pow_two x
  rw [h2, h3, Nat.gcd_mul_left, Nat.gcd_comm y x, hg, Nat.mul_one, Nat.pow_two] at h1
  exact h1

/-! ## The three cases in the proof of Theorem 4.2 -/

/-- Even `c`: the two triangular numbers cannot both be squares. -/
theorem even_case_impossible {k a b : Nat}
    (ha : a * a = (k+1) * (2*k+1)) (hb : b * b = (k+1) * (2*k+3)) : False := by
  have hsq : (a * b) ^ 2 = (k+1) ^ 2 * ((2*k+1) * (2*k+3)) := by
    have : (a * b) ^ 2 = (a * a) * (b * b) := by grind
    rw [this, ha, hb]; grind
  have hd : (k+1) ^ 2 ∣ (a * b) ^ 2 := ⟨_, hsq⟩
  have hd' : (k+1) ∣ a * b := (Nat.pow_dvd_pow_iff (by decide)).mp hd
  obtain ⟨y, hy⟩ := hd'
  have hyy : y * y = (2*k+1) * (2*k+3) := by
    have e1 : (k+1) ^ 2 * (y * y) = (k+1) ^ 2 * ((2*k+1) * (2*k+3)) := by
      rw [← hsq, hy]; grind
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.succ_pos k)) e1
  rcases (by omega : y ≤ 2*k+1 ∨ 2*k+2 ≤ y) with h1 | h1
  · have := Nat.mul_le_mul h1 h1
    grind
  · have := Nat.mul_le_mul h1 h1
    grind

theorem two_pow_even {s : Nat} (hs : 1 ≤ s) : 2 ^ s % 2 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  rw [Nat.pow_succ]; omega

/-- For even `t`, `gcd (t+1) (3t+1) = 1`. -/
theorem gcd_plus {t : Nat} (ht : t % 2 = 0) : Nat.gcd (t+1) (3*t+1) = 1 := by
  have h1 := Nat.gcd_dvd_left (t+1) (3*t+1)
  have h2 := Nat.gcd_dvd_right (t+1) (3*t+1)
  have h3 : Nat.gcd (t+1) (3*t+1) ∣ 3*t+1 + 2 := by
    have : 3*t+1+2 = (t+1) * 3 := by omega
    rw [this]; exact Nat.dvd_trans h1 (Nat.dvd_mul_right ..)
  have h4 : Nat.gcd (t+1) (3*t+1) ∣ 2 := (Nat.dvd_add_right h2).mp h3
  have h5 := Nat.le_of_dvd (by decide) h4
  have h6 : 0 < Nat.gcd (t+1) (3*t+1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos t)
  rcases (by omega : Nat.gcd (t+1) (3*t+1) = 1 ∨ Nat.gcd (t+1) (3*t+1) = 2) with h | h
  · exact h
  · rw [h] at h1; omega

/-- Odd `c = 2^(s+1) + 1`: if the basis element `Q(3Q-2)`, `Q = 2^s + 1`, is a square then `s = 3`,
that is, `c = 17` and `n = 288`. -/
theorem plus_case {s a : Nat} (hs : 1 ≤ s) (h : (2 ^ s + 1) * (3 * 2 ^ s + 1) = a * a) : s = 3 := by
  obtain ⟨u, hu⟩ := coprime_mul_sq (gcd_plus (two_pow_even hs)) h
  exact two_pow_add_one_sq hu

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_mod_four (u : Nat) : u * u % 4 = 0 ∨ u * u % 4 = 1 := by
  have h := Nat.mod_lt u (show 0 < 4 by decide)
  rw [Nat.mul_mod]
  rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with h | h | h | h <;>
    rw [h] <;> decide

/-- For `Q` odd, `gcd Q (3Q+2) = 1`. -/
theorem gcd_minus {Q : Nat} (hQ : Q % 2 = 1) : Nat.gcd Q (3*Q+2) = 1 := by
  have h1 := Nat.gcd_dvd_left Q (3*Q+2)
  have h2 := Nat.gcd_dvd_right Q (3*Q+2)
  have h3 : Nat.gcd Q (3*Q+2) ∣ Q * 3 := Nat.dvd_trans h1 (Nat.dvd_mul_right ..)
  have h4 : Nat.gcd Q (3*Q+2) ∣ 2 := by
    have h2' : Nat.gcd Q (3*Q+2) ∣ Q * 3 + 2 := by
      have : Q * 3 + 2 = 3*Q+2 := by omega
      rw [this]; exact h2
    exact (Nat.dvd_add_right h3).mp h2'
  have h5 := Nat.le_of_dvd (by decide) h4
  have h6 : 0 < Nat.gcd Q (3*Q+2) := Nat.gcd_pos_of_pos_left _ (by omega)
  rcases (by omega : Nat.gcd Q (3*Q+2) = 1 ∨ Nat.gcd Q (3*Q+2) = 2) with h | h
  · exact h
  · rw [h] at h1; omega

/-- Odd `c = 2^(s+1) - 1` with `s ≥ 2`, written with `Q = 2^s - 1 ≡ 3 (mod 4)`:
the basis element `Q(3Q+2)` is never a square. -/
theorem minus_case {Q a : Nat} (hQ : Q % 4 = 3) (h : Q * (3*Q+2) = a * a) : False := by
  obtain ⟨u, hu⟩ := coprime_mul_sq (gcd_minus (by omega)) h
  have := sq_mod_four u
  omega

/-- `Q = 2^s - 1` is `3` modulo `4` when `s ≥ 2`. -/
theorem two_pow_sub_one_mod_four {s : Nat} (hs : 2 ≤ s) : (2 ^ s - 1) % 4 = 3 := by
  obtain ⟨j, hj⟩ := four_dvd_two_pow hs
  have := Nat.pow_pos (n := s) (show 0 < 2 by decide)
  omega

/-- The two surviving cases really are squares. -/
theorem survivors :
    (2 ^ 3 + 1) * (3 * 2 ^ 3 + 1) = 15 * 15 ∧ 4 ^ 3 = 8 * 8 ∧ 2 ^ (3+1) + 1 = 17 := by decide

/-! ## Theorem 5.1: the three families satisfy `(c^2 - 1) ∣ (ab)^2` -/

/-- Family I: consecutive legs. -/
theorem family_I {a c : Nat} (h : a * a + (a+1) * (a+1) = c * c) :
    (c * c - 1) ∣ (a * (a+1)) * (a * (a+1)) := by
  have e : c * c - 1 = 2 * (a * (a+1)) := by
    have : c * c = 2 * (a * (a+1)) + 1 := by grind
    omega
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
    exact ⟨m * (2*m+1), by grind⟩
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    exact ⟨(2*m+1) * (m+1), by grind⟩

/-- Family II: `c = 2b + 1` with `4 ∣ b`. -/
theorem family_II {a b : Nat} (h4 : 4 ∣ b) (h : a * a + b * b = (2*b+1) * (2*b+1)) :
    ((2*b+1) * (2*b+1) - 1) ∣ (a * b) * (a * b) := by
  obtain ⟨j, rfl⟩ := h4
  have ha : a * a = (4*j+1) * (12*j+1) := by
    have h' : a * a + (4*j) * (4*j) = (4*j+1) * (12*j+1) + (4*j) * (4*j) := by grind
    omega
  have e : (2*(4*j)+1) * (2*(4*j)+1) - 1 = 16 * j * (4*j+1) := by
    have : (2*(4*j)+1) * (2*(4*j)+1) = 16 * j * (4*j+1) + 1 := by grind
    omega
  rw [e]
  refine ⟨j * (12*j+1), ?_⟩
  have : a * (4*j) * (a * (4*j)) = (a * a) * (16 * (j * j)) := by grind
  rw [this, ha]; grind

/-- Family III: `c = 2a - 1` with `a ≡ 3 (mod 4)`, written with `a = 4i + 3`, `c = 8i + 5`. -/
theorem family_III {i b : Nat} (h : (4*i+3) * (4*i+3) + b * b = (8*i+5) * (8*i+5)) :
    ((8*i+5) * (8*i+5) - 1) ∣ ((4*i+3) * b) * ((4*i+3) * b) := by
  have hb : b * b = (4*i+2) * (12*i+8) := by
    have h' : (4*i+3) * (4*i+3) + b * b = (4*i+3) * (4*i+3) + (4*i+2) * (12*i+8) := by grind
    omega
  have e : (8*i+5) * (8*i+5) - 1 = 8 * (4*i+3) * (2*i+1) := by
    have : (8*i+5) * (8*i+5) = 8 * (4*i+3) * (2*i+1) + 1 := by grind
    omega
  rw [e]
  refine ⟨(4*i+3) * (3*i+2), ?_⟩
  have : (4*i+3) * b * ((4*i+3) * b) = (4*i+3) * (4*i+3) * (b * b) := by grind
  rw [this, hb]; grind

theorem family_examples :
    (20 * 20 + 21 * 21 = 29 * 29 ∧ (20 * 21) * (20 * 21) % (29 * 29 - 1) = 0) ∧
    (209 * 209 + 120 * 120 = 241 * 241 ∧ (209 * 120) * (209 * 120) % (241 * 241 - 1) = 0) ∧
    (451 * 451 + 780 * 780 = 901 * 901 ∧ (451 * 780) * (451 * 780) % (901 * 901 - 1) = 0) := by
  decide

/-! ## Section 6: three prime factors -/

/-- Lemma 6.1(a): consecutive squares are complementary modulo `2t(t+1)`. -/
theorem consecutive_squares (t : Nat) :
    Complementary (2 * t * (t+1)) (t * t) ((t+1) * (t+1)) := by
  refine ⟨by grind, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m := ⟨t / 2, by omega⟩
    exact ⟨m * (2*m+1), by grind⟩
  · obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m + 1 := ⟨t / 2, by omega⟩
    exact ⟨(2*m+1) * (m+1), by grind⟩

/-- The spectral basis of `2400 = 32 * 3 * 25` is `{15^2, 40^2, 24^2}`, with sum `49^2`. -/
theorem basis2400 :
    (225 % 32 = 1 ∧ 225 % 75 = 0) ∧ (1600 % 3 = 1 ∧ 1600 % 800 = 0) ∧ (576 % 25 = 1 ∧ 576 % 96 = 0) ∧
    225 = 15 * 15 ∧ 1600 = 40 * 40 ∧ 576 = 24 * 24 ∧ 225 + 1600 + 576 = 2400 + 1 := by decide

/-- The spectral basis of `9408 = 64 * 3 * 49` is `{63^2, 56^2, 48^2}`, with sum `97^2`. -/
theorem basis9408 :
    (3969 % 64 = 1 ∧ 3969 % 147 = 0) ∧ (3136 % 3 = 1 ∧ 3136 % 3136 = 0) ∧ (2304 % 49 = 1 ∧ 2304 % 192 = 0) ∧
    3969 = 63 * 63 ∧ 3136 = 56 * 56 ∧ 2304 = 48 * 48 ∧ 3969 + 3136 + 2304 = 9408 + 1 := by decide

/-- The spectral basis of `4704 = 32 * 3 * 49` is the same set, and the sum is `2 * 4704 + 1 = 97^2`. -/
theorem basis4704 :
    (3969 % 32 = 1 ∧ 3969 % 147 = 0) ∧ (3136 % 3 = 1 ∧ 3136 % 1568 = 0) ∧ (2304 % 49 = 1 ∧ 2304 % 96 = 0) ∧
    3969 + 3136 + 2304 = 2 * 4704 + 1 ∧ 2 * 4704 + 1 = 97 * 97 := by decide

end SpectralSquare
