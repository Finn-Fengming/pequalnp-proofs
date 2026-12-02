import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_137_aux

def f (x : ℝ) : ℝ := 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

theorem hf_cont : Continuous f := by
  unfold f
  continuity

theorem root_pos_neg {a b : ℝ} (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf_cont.continuousOn hmem
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hfx⟩
  · intro heq; rw [← heq] at hfx; linarith
  · intro heq; rw [heq] at hfx; linarith

theorem root_neg_pos {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf_cont.continuousOn hmem
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hfx⟩
  · intro heq; rw [← heq] at hfx; linarith
  · intro heq; rw [heq] at hfx; linarith

end PEqualNP.Outside.L_gct_137_aux

open PEqualNP.Outside.L_gct_137_aux in
theorem PEqualNP.Outside.L_gct_137 : (∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0) := by
  classical
  obtain ⟨r1, h1a, h1b, hr1⟩ := root_pos_neg (a := 0) (b := 1 / 2) (by norm_num)
    (by norm_num [f]) (by norm_num [f])
  obtain ⟨r2, h2a, h2b, hr2⟩ := root_neg_pos (a := 1 / 2) (b := 7 / 10) (by norm_num)
    (by norm_num [f]) (by norm_num [f])
  obtain ⟨r3, h3a, h3b, hr3⟩ := root_pos_neg (a := 7 / 10) (b := 9 / 10) (by norm_num)
    (by norm_num [f]) (by norm_num [f])
  obtain ⟨r4, h4a, h4b, hr4⟩ := root_neg_pos (a := 9 / 10) (b := 1) (by norm_num)
    (by norm_num [f]) (by norm_num [f])
  refine ⟨{r1, r2, r3, r4}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by linarith, by linarith, hr1⟩
    · exact ⟨by linarith, by linarith, hr2⟩
    · exact ⟨by linarith, by linarith, hr3⟩
    · exact ⟨by linarith, by linarith, hr4⟩
