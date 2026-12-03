import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7645 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x2 ≠ x4 ∧ x3 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (426 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
  · refine ⟨fun h => ?_, fun h => by cases h⟩
    exfalso
    rcases h with ⟨x2, x3, x4, x5, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rcases hf3 x2 with rfl | rfl | rfl
    ·
      exact absurd rfl h3
    ·
      exact absurd h0 (by decide)
    ·
      rcases hf3 x3 with rfl | rfl | rfl
      ·
        exact absurd rfl h6
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd rfl h4
        ·
          exact absurd rfl h9
        ·
          exact absurd h2 (by decide)
      ·
        exact absurd h1 (by decide)
  · exact ⟨fun _ => rfl, fun _ => ⟨2, 0, 0, 1, by decide⟩⟩
  · refine ⟨fun h => ?_, fun h => by cases h⟩
    exfalso
    rcases h with ⟨x2, x3, x4, x5, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rcases hf3 x2 with rfl | rfl | rfl
    ·
      exact absurd rfl h3
    ·
      exact absurd h0 (by decide)
    ·
      exact absurd rfl h5
  · exact ⟨fun _ => rfl, fun _ => ⟨2, 1, 1, 0, by decide⟩⟩
  · refine ⟨fun h => ?_, fun h => by cases h⟩
    exfalso
    rcases h with ⟨x2, x3, x4, x5, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rcases hf3 x3 with rfl | rfl | rfl
    ·
      rcases hf3 x5 with rfl | rfl | rfl
      ·
        exact absurd rfl h9
      ·
        exact absurd rfl h4
      ·
        exact absurd h2 (by decide)
    ·
      exact absurd rfl h6
    ·
      exact absurd h1 (by decide)
  · exact ⟨fun _ => rfl, fun _ => ⟨0, 1, 1, 0, by decide⟩⟩
  · refine ⟨fun h => ?_, fun h => by cases h⟩
    exfalso
    rcases h with ⟨x2, x3, x4, x5, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rcases hf3 x2 with rfl | rfl | rfl
    ·
      exact absurd rfl h5
    ·
      exact absurd h0 (by decide)
    ·
      exact absurd rfl h3
  · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 2, 1, by decide⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 1, 1, by decide⟩⟩
