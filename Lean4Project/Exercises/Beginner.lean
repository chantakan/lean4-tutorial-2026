-- 入門:sorry を埋める。解答は Solutions/Beginner.lean。
import Mathlib

-- 準備運動 --

-- ring
example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  sorry

-- nlinarith(凸結合は事前値以上:k≥0 と x≤z だけで出る)
example (x z k : ℝ) (h0 : 0 ≤ k) (hxz : x ≤ z) :
    x ≤ (1 - k) * x + k * z := by
  sorry

-- 本題:√2 の無理数性(背理法)--
-- p, q が互いに素なら p² = 2q² は成り立たない、が核心。
-- 骨格は埋めてある。残り 2 つの sorry はどちらも
--   「2 は素数だから、2 が x² を割るなら 2 は x を割る」
-- 例:Nat.prime_two.dvd_of_dvd_pow _
theorem sqrt_two_irrational (p q : ℕ) (cop : Nat.Coprime p q) :
    p ^ 2 ≠ 2 * q ^ 2 := by
  intro h
  have hp2 : 2 ∣ p ^ 2 := ⟨q ^ 2, h⟩
  have hp : 2 ∣ p := by
    sorry
  obtain ⟨a, rfl⟩ := hp
  have hq2 : 2 ∣ q ^ 2 := ⟨a ^ 2, by ring_nf at h ⊢; omega⟩
  have hq : 2 ∣ q := by
    sorry
  have hg : 2 ∣ Nat.gcd (2 * a) q := Nat.dvd_gcd ⟨a, rfl⟩ hq
  have cop' : Nat.gcd (2 * a) q = 1 := cop
  rw [cop'] at hg
  norm_num at hg
