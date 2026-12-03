import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7713 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x5.val = true ∧ (3 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x3 ∧ a ≠ x5 ∧ a ≠ x6 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x3 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (206 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (273 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases h4 with hk | hne
      · cases hk
      · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨2, 2, 1, 1, 1, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases h4 with hk | hne
      · cases hk
      · exact absurd rfl hne
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 2, 0, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 2, 0, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 2, 0, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 2, 0, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨2, 2, 1, 0, 0, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨2, 2, 1, 0, 0, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases h4 with hk | hne
      · cases hk
      · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨2, 2, 0, 0, 0, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases h4 with hk | hne
      · cases hk
      · exact absurd rfl hne
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd rfl h10
        ·
          exact absurd rfl h6
        ·
          exact absurd h2 (by decide)
      ·
        exact absurd h0 (by decide)
      ·
        exact absurd rfl h8
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd rfl h10
        ·
          exact absurd rfl h6
        ·
          exact absurd h2 (by decide)
      ·
        exact absurd h0 (by decide)
      ·
        exact absurd rfl h8
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨2, 0, 1, 0, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨2, 0, 1, 0, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 2, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 2, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases h4 with hk | hne
      · cases hk
      · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 0, 1, 1, 1, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases h4 with hk | hne
      · cases hk
      · exact absurd rfl hne
