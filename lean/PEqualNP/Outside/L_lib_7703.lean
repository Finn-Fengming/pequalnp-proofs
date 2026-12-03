import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7703 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x4 ∧ b ≠ x5 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ x3 ≠ x4 ∧ x3 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (238 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (273 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases h2 with hk | hne
      · cases hk
      · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 0, 1, 1, 1, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases h2 with hk | hne
      · cases hk
      · exact absurd rfl hne
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 1, 2, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 1, 2, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 1, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 1, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 2, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 2, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases h2 with hk | hne
      · cases hk
      · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 0, 2, 2, 1, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases h2 with hk | hne
      · cases hk
      · exact absurd rfl hne
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 2, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 2, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 1, 1, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 1, 1, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 0, 1, 2, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 0, 1, 2, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases h2 with hk | hne
      · cases hk
      · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 0, 1, 1, 1, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases h2 with hk | hne
      · cases hk
      · exact absurd rfl hne
