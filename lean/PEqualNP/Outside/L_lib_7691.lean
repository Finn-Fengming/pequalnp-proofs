import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7691 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x5 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x3 ≠ x6 ∧ (keep = false ∨ x5 ≠ x6); ∀ a b : Fin 3, (fits true a b ↔ (73 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (146 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨1, 1, 0, 2, 0, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨1, 1, 0, 2, 0, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        exact absurd rfl h3
      ·
        exact absurd rfl h4
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd h1 (by decide)
        ·
          exact absurd rfl h6
        ·
          rcases hf3 x3 with rfl | rfl | rfl
          ·
            rcases hf3 x6 with rfl | rfl | rfl
            ·
              exact absurd rfl h10
            ·
              exact absurd h2 (by decide)
            ·
              rcases h11 with hk | hne
              · cases hk
              · exact absurd rfl hne
          ·
            exact absurd rfl h5
          ·
            exact absurd rfl h9
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨2, 0, 1, 2, 2, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        exact absurd rfl h3
      ·
        exact absurd rfl h4
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd h1 (by decide)
        ·
          exact absurd rfl h6
        ·
          rcases hf3 x3 with rfl | rfl | rfl
          ·
            rcases hf3 x6 with rfl | rfl | rfl
            ·
              exact absurd rfl h10
            ·
              exact absurd h2 (by decide)
            ·
              rcases h11 with hk | hne
              · cases hk
              · exact absurd rfl hne
          ·
            exact absurd rfl h5
          ·
            exact absurd rfl h9
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact absurd h0 (by decide)
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨2, 1, 0, 2, 0, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨2, 1, 0, 2, 0, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hf3 x5 with rfl | rfl | rfl
      ·
        exact absurd h1 (by decide)
      ·
        exact absurd rfl h6
      ·
        rcases hf3 x3 with rfl | rfl | rfl
        ·
          rcases hf3 x6 with rfl | rfl | rfl
          ·
            exact absurd rfl h10
          ·
            exact absurd h2 (by decide)
          ·
            rcases h11 with hk | hne
            · cases hk
            · exact absurd rfl hne
        ·
          exact absurd rfl h5
        ·
          exact absurd rfl h9
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 0, 1, 2, 2, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hf3 x5 with rfl | rfl | rfl
      ·
        exact absurd h1 (by decide)
      ·
        exact absurd rfl h6
      ·
        rcases hf3 x3 with rfl | rfl | rfl
        ·
          rcases hf3 x6 with rfl | rfl | rfl
          ·
            exact absurd rfl h10
          ·
            exact absurd h2 (by decide)
          ·
            rcases h11 with hk | hne
            · cases hk
            · exact absurd rfl hne
        ·
          exact absurd rfl h5
        ·
          exact absurd rfl h9
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact absurd h0 (by decide)
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨1, 1, 0, 2, 0, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨1, 1, 0, 2, 0, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd h1 (by decide)
        ·
          exact absurd rfl h6
        ·
          rcases hf3 x3 with rfl | rfl | rfl
          ·
            rcases hf3 x6 with rfl | rfl | rfl
            ·
              exact absurd rfl h10
            ·
              exact absurd h2 (by decide)
            ·
              rcases h11 with hk | hne
              · cases hk
              · exact absurd rfl hne
          ·
            exact absurd rfl h5
          ·
            exact absurd rfl h9
      ·
        exact absurd rfl h4
      ·
        exact absurd rfl h3
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨0, 0, 1, 2, 2, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        rcases hf3 x5 with rfl | rfl | rfl
        ·
          exact absurd h1 (by decide)
        ·
          exact absurd rfl h6
        ·
          rcases hf3 x3 with rfl | rfl | rfl
          ·
            rcases hf3 x6 with rfl | rfl | rfl
            ·
              exact absurd rfl h10
            ·
              exact absurd h2 (by decide)
            ·
              rcases h11 with hk | hne
              · cases hk
              · exact absurd rfl hne
          ·
            exact absurd rfl h5
          ·
            exact absurd rfl h9
      ·
        exact absurd rfl h4
      ·
        exact absurd rfl h3
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, x4, x5, x6, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact absurd h0 (by decide)
