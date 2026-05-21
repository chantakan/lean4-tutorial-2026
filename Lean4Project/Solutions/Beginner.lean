-- 入門:解答。
import Mathlib

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example (x z k : ℝ) (h0 : 0 ≤ k) (hxz : x ≤ z) :
    x ≤ (1 - k) * x + k * z := by
  nlinarith

theorem sqrt_two_irrational (p q : ℕ) (cop : Nat.Coprime p q) :
    p ^ 2 ≠ 2 * q ^ 2 := by
  intro h
  have hp2 : 2 ∣ p ^ 2 := ⟨q ^ 2, h⟩
  have hp : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hp2
  obtain ⟨a, rfl⟩ := hp
  have hq2 : 2 ∣ q ^ 2 := ⟨a ^ 2, by ring_nf at h ⊢; omega⟩
  have hq : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow hq2
  have hg : 2 ∣ Nat.gcd (2 * a) q := Nat.dvd_gcd ⟨a, rfl⟩ hq
  have cop' : Nat.gcd (2 * a) q = 1 := cop
  rw [cop'] at hg
  norm_num at hg
