import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7814 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (!keep || (b.val != ((code / 1) % 3))) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([3, 2, 1, 3, 6, 3, 1, 2, 3] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([3, 3, 3, 6, 6, 6, 3, 3, 3] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl <;> decide
