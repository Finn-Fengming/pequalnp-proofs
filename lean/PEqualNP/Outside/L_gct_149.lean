import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149_aux

theorem dsum_eq (m : ℕ) : (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
  by_cases hm : 0 < m
  · rw [Nat.digits_def' (by decide) hm, List.sum_cons]
  · have hz : m = 0 := by omega
    subst hz
    simp

theorem dsum_le_self : ∀ m : ℕ, (Nat.digits 2 m).sum ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hlt : m / 2 < m := by omega
      have hsub := ih (m / 2) hlt
      rw [dsum_eq m]
      omega

theorem dsum_mul_two (m : ℕ) : (Nat.digits 2 (m * 2)).sum = (Nat.digits 2 m).sum := by
  rw [dsum_eq (m * 2)]
  have h1 : m * 2 % 2 = 0 := by omega
  have h2 : m * 2 / 2 = m := by omega
  rw [h1, h2, zero_add]

theorem dsum_mul_pow (a k : ℕ) : (Nat.digits 2 (a * 2 ^ k)).sum ≤ a := by
  induction k with
  | zero => simpa using dsum_le_self a
  | succ k ih =>
    have heq : a * 2 ^ (k + 1) = a * 2 ^ k * 2 := by ring
    rw [heq, dsum_mul_two]
    exact ih

theorem dsum_add_aux : ∀ s a b : ℕ, a + b = s →
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    by_cases h0 : s = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    · rw [dsum_eq (a + b), dsum_eq a, dsum_eq b]
      by_cases hc : a % 2 + b % 2 < 2
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hlt : a / 2 + b / 2 < s := by omega
        have hsub := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        rw [hdiv]
        omega
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
        have hlt1 : a / 2 + b / 2 + 1 < s := by omega
        have hlt2 : a / 2 + b / 2 < s := by omega
        have hsub1 := ih (a / 2 + b / 2 + 1) hlt1 (a / 2 + b / 2) 1 rfl
        have hsub2 := ih (a / 2 + b / 2) hlt2 (a / 2) (b / 2) rfl
        have hd1 : (Nat.digits 2 1).sum = 1 := by decide
        rw [hdiv]
        omega

theorem dsum_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    (Nat.digits 2 (∑ i ∈ S, f i)).sum ≤ ∑ i ∈ S, (Nat.digits 2 (f i)).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact le_trans (dsum_add_aux _ _ _ rfl) (Nat.add_le_add_left ih _)

end PEqualNP.Outside.L_gct_149_aux

open PEqualNP.Outside.L_gct_149_aux in
theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) := by
  intro n α
  refine ⟨?_, ?_⟩
  · refine le_trans (dsum_finset_sum Finset.univ (fun j : Fin n => α j * 2 ^ (j : ℕ))) ?_
    exact Finset.sum_le_sum (fun j _ => dsum_mul_pow (α j) (j : ℕ))
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hpow : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) j.isLt
    have hmul : 2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by ring
    rw [hmul]
    exact Nat.mul_le_mul_left (α j) hpow
