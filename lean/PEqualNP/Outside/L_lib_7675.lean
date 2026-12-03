import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7675 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x5.val = true ∧ (6 : Nat).testBit x6.val = true ∧ a ≠ b ∧ a ≠ x4 ∧ a ≠ x5 ∧ a ≠ x6 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x6) ∧ x2 ≠ x3 ∧ x3 ≠ x4 ∧ x3 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (72 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (160 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd h0 (by decide)
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd h0 (by decide)
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd h0 (by decide)
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨1, 2, 0, 0, 2, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨1, 2, 0, 0, 2, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd rfl h5
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd rfl h5
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rcases hf3 x6 with rfl | rfl | rfl
      ·
        exact absurd h4 (by decide)
      ·
        exact absurd rfl h8
      ·
        rcases h10 with hk | hne
        · cases hk
        · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 1, 0, 0, 2, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rcases hf3 x6 with rfl | rfl | rfl
      ·
        exact absurd h4 (by decide)
      ·
        exact absurd rfl h8
      ·
        rcases h10 with hk | hne
        · cases hk
        · exact absurd rfl hne
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨1, 2, 0, 0, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨1, 2, 0, 0, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rcases hf3 x6 with rfl | rfl | rfl
      ·
        exact absurd h4 (by decide)
      ·
        rcases h10 with hk | hne
        · cases hk
        · exact absurd rfl hne
      ·
        exact absurd rfl h8
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 1, 0, 0, 1, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rcases hf3 x6 with rfl | rfl | rfl
      ·
        exact absurd h4 (by decide)
      ·
        rcases h10 with hk | hne
        · cases hk
        · exact absurd rfl hne
      ·
        exact absurd rfl h8
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd rfl h5
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact absurd rfl h5
