import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_168

lemma not_mem_nonunits_of_mul_eq_one {K : Type} [Field K] (O : ValuationSubring K)
    {x y : K} (hxy : x * y = 1) (hy : y ∈ O) : x ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  rintro (rfl | hinv)
  · simp at hxy
  · exact hinv (inv_eq_of_mul_eq_one_right hxy ▸ hy)

end PEqualNP.Outside.L_gct_168

theorem PEqualNP.Outside.L_gct_168 : (∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O)) := by
  intro K _ O a b c habc hnon
  by_contra hall
  have ha : a ∈ O := by tauto
  have hb : b ∈ O := by tauto
  have hc : c ∈ O := by tauto
  rcases hnon with ha_non | hb_non | hc_non
  · exact PEqualNP.Outside.L_gct_168.not_mem_nonunits_of_mul_eq_one O
      (by linear_combination habc : a * (b * c) = 1) (mul_mem hb hc) ha_non
  · exact PEqualNP.Outside.L_gct_168.not_mem_nonunits_of_mul_eq_one O
      (by linear_combination habc : b * (a * c) = 1) (mul_mem ha hc) hb_non
  · exact PEqualNP.Outside.L_gct_168.not_mem_nonunits_of_mul_eq_one O
      (by linear_combination habc : c * (a * b) = 1) (mul_mem ha hb) hc_non
