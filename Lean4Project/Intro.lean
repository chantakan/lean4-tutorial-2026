-- 序論:手で証明する。そのままビルドできる。
import Mathlib

namespace Intro

-- 素数の無限性(ユークリッド):n! + 1 の最小素因数は n より大きい。
theorem infinitude_of_primes (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p := by
  have hm1 : Nat.factorial n + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : Nat.Prime (Nat.factorial n + 1).minFac := Nat.minFac_prime hm1
  refine ⟨(Nat.factorial n + 1).minFac, ?_, hp⟩
  by_contra hlt
  push_neg at hlt
  have hpn : (Nat.factorial n + 1).minFac ∣ Nat.factorial n :=
    Nat.dvd_factorial hp.pos (le_of_lt hlt)
  have hpm : (Nat.factorial n + 1).minFac ∣ Nat.factorial n + 1 := Nat.minFac_dvd _
  have hp1 : (Nat.factorial n + 1).minFac ∣ 1 := (Nat.dvd_add_right hpn).mp hpm
  exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)

-- ガウス和:2·(0+1+…+n) = n(n+1)。帰納法。
theorem gauss_sum (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

end Intro
