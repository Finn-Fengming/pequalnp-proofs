import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125417__k14.Foudress


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < (64 : ℕ))), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 12940497438
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (pool : List ℕ) (M : ℕ) : Finset ℕ := (pool.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (pool : List ℕ) (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM pool M)

lemma subRefute_cap_k (pool : List ℕ) {M k nu : ℕ} (h : SubRefute pool M k k) : SubRefute pool M k nu :=
  fun hb => h (build_cap_k hb)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (pool : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (pool.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (pool : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  pool.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (pool.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat (pool : List ℕ) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode pool M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute pool p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true ∨
      ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List ℕ,
        liveTrace (bopM M) (uopM M) target nu zs (l.map W.tt).toFinset → zs.length ≤ K → False) :
    SubRefute pool M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM pool p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM pool) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM pool (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  rcases hRoots with hRoots | hCut
  · have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
    change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
    rw [h1] at h2; exact Bool.noConfusion h2
  · exact hCut l hl_root zs htr' hzs_le

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (12940497438 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def poolFrom (code : ℕ) : List ℕ :=
  (INP_ALL.zipIdx.filter (fun p => code.testBit p.2)).map Prod.fst

def blockedPool (xs : List ℕ) : Prop :=
  ∀ zs : List ℕ, liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 13 zs xs.toFinset →
    zs.length ≤ 13 → False

theorem blockByRestriction (xs : List ℕ) (m k : ℕ)
    (hsub : m &&& CELL_FULL = m) (h0 : TARGET_FULL &&& m ≠ 0) (h1 : TARGET_FULL &&& m ≠ m)
    (hbudget : 13 ≤ k + (xs.toFinset.filter (fun w => isFlatOn m w = true)).card)
    (h : SubRefute xs m k 13) : blockedPool xs := by
  intro zs htr hlen
  have hav : ∀ w ∈ xs.toFinset, inAvailM m (avM xs m) (w &&& m) := by
    intro w hw
    by_cases z : w &&& m = 0
    · exact Or.inl z
    by_cases o : w &&& m = m
    · exact Or.inr (Or.inl o)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩), z, o⟩))
  obtain ⟨j, u, hj, hu, hb⟩ := liveTrace_proj_submat hsub h0 h1 zs xs.toFinset (avM xs m) htr hav
  exact h (build_mono_u (build_mono hb (by omega)) hu)

theorem tP (xs ys : List ℕ) (m k1 k2 : ℕ)
    (hsub : (ys.all (fun w => let wm := w &&& m; wm == 0 || wm == m || (xs.map (· &&& m)).contains wm)) = true)
    (hk : k2 ≤ k1) (hc : SubRefute xs m k1 13) : SubRefute ys m k2 13 := by
  intro hb
  have hs : avM ys m ⊆ avM xs m := by
    intro u hu
    obtain ⟨hy, h0, hm_eq⟩ := Finset.mem_filter.mp hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have hall := List.all_eq_true.mp hsub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hall
    rcases hall with (hz | hm) | hmem
    · exact absurd hz h0
    · exact absurd hm hm_eq
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, h0, hm_eq⟩
  exact hc (build_mono (build_subset hb hs) hk)

theorem aN2 {β : Type} (L : List β) (f : β → Bool) (s c s2 : ℕ) (hs : s + c = s2)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop s2).all f = true) :
    (L.drop s).all f = true := by
  subst hs; exact all_next L f s c h1 h2

theorem eR1 (cell target ngoal m60 guard k nu : ℕ) (fR fB fU : St → Bool) (L LB LU : List St)
    (hnu : Nat.beq nu 0 = false)
    (hfR : fR = fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws)
    (hfB : fB = fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)
    (hfU : fU = fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)
    (hLB : LB = L.flatMap (kidsLB cell m60 guard (k + 2)))
    (hLU : LU = L.flatMap (kidsLU cell m60 guard (k + 2)))
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : LB.all fB = true) (hU : LU.all fU = true) : L.all fR = true := by
  rw [hfR]
  apply expand_refute cell target ngoal m60 guard k nu L h1
  · rw [hnu]; simp only [Bool.false_eq_true, ↓reduceIte]; rwa [← hLB, ← hfB]
  · rw [hnu]; simp only [Bool.false_eq_true, ↓reduceIte]; rwa [← hLU, ← hfU]

theorem eR2 (cell target ngoal m60 guard k k2 k3 nu nu1 : ℕ) (fR fB fU : St → Bool) (L LB LU : List St)
    (hk2 : k + 2 = k2) (hk3 : k + 3 = k3) (hnu1 : Nat.sub nu 1 = nu1) (hnu : Nat.beq nu 0 = false)
    (hfR : fR = fun s => !noptF cell target ngoal m60 guard k3 nu s.ls s.pz s.ws)
    (hfB : fB = fun s => !noptF cell target ngoal m60 guard k2 nu s.ls s.pz s.ws)
    (hfU : fU = fun s => !noptF cell target ngoal m60 guard k2 nu1 s.ls s.pz s.ws)
    (hLB : LB = L.flatMap (kidsLB cell m60 guard k2))
    (hLU : LU = L.flatMap (kidsLU cell m60 guard k2))
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : LB.all fB = true) (hU : LU.all fU = true) : L.all fR = true := by
  subst hk2; subst hk3; subst hnu1
  exact eR1 cell target ngoal m60 guard k nu fR fB fU L LB LU hnu hfR hfB hfU hLB hLU h1 hB hU

theorem uFR {L : List St} {f g : St → Bool} (hfg : f = g) (h : L.all f = true) : L.all g = true := hfg ▸ h

theorem mAT {L1 L2 : List St} {f : St → Bool}
    (hsub : (L1.all (fun s => L2.contains s)) = true)
    (h2 : L2.all f = true) : L1.all f = true := by
  rw [List.all_eq_true] at hsub h2 ⊢
  intro s hs
  exact h2 s (List.contains_iff_mem.mp (hsub s hs))

theorem aCS {f : St → Bool} {a : St} {l : List St}
    (ha : ([a]).all f = true) (hl : l.all f = true) : (a :: l).all f = true := by
  have h1 : f a = true := by simpa using ha
  simp [List.all_cons, h1, hl]

theorem aNL (f : St → Bool) : ([] : List St).all f = true := rfl

theorem aF1 (L : List St) (f : St → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true :=
  all_first L f c h1 h2

theorem uN (code M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ))
    (hL : ∀ p ∈ lanes, SubRefute (poolFrom code) p.1 (p.2 - 1) 13)
    (h : (checkNode (poolFrom code) M target ngoal m60 guard binit K lanes (mkInpw (poolFrom code) M target lanes) &&
      (((mkInpw (poolFrom code) M target lanes).sublists.filter (okRoot m60 guard binit K)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
        (fun s => !noptF M target ngoal m60 guard K 13 s.ls s.pz s.ws)) = true) :
    SubRefute (poolFrom code) M K 13 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact prove_submat (poolFrom code) h1 hL (Or.inl h2)
theorem bN {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := ball_nil
theorem bC {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := ball_cons ha hl

abbrev pF := poolFrom
abbrev cN := checkNode
abbrev mI := mkInpw
abbrev oR := okRoot
abbrev nF := noptF
abbrev pS := prove_submat
abbrev bR := blockByRestriction

lemma p4095_0 : SubRefute (pF 4095) 0xb00b2c0 5 13 := uN 4095 0xb00b2c0 0x3001200 0x800a0c0 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4095_1 : SubRefute (pF 4095) 0xd00d340 5 13 := uN 4095 0xd00d340 0x1005200 0xc008140 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4095_2 : SubRefute (pF 4095) 0xe00e38e 5 13 := uN 4095 0xe00e38e 0x200420e 0xc00a180 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4095_3 : SubRefute (pF 4095) 0xf3cf 6 13 := uN 4095 0xf3cf 0x520e 0xa1c1 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4095_4 : SubRefute (pF 4095) 0xf0003cf 6 13 := uN 4095 0xf0003cf 0x300020e 0xc0001c1 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4095_5 : SubRefute (pF 4095) 0xf00f00f 6 13 := uN 4095 0xf00f00f 0x300500e 0xc00a001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4095_6 : SubRefute (pF 4095) 0xf00f3c0 6 13 := uN 4095 0xf00f3c0 0x3005200 0xc00a1c0 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4095_7 : SubRefute (pF 4095) 0x70071c7 6 13 := uN 4095 0x70071c7 0x3005006 0x40021c1 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4095_8 : SubRefute (pF 4095) 0xb00b2cb 7 13 := uN 4095 0xb00b2cb 0x300120a 0x800a0c1 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p4095_9 : SubRefute (pF 4095) 0xd00d34d 7 13 := uN 4095 0xd00d34d 0x100520c 0xc008141 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
def p4095_10_w0 : W := ⟨0xf,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0x41000000040000,0x0,0x41000000040000⟩
def p4095_10_w1 : W := ⟨0x3c0,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0x1000000,0x0,0x1000000⟩
def p4095_10_w2 : W := ⟨0xf000,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0x40000000,0x0,0x40000000⟩
def p4095_10_w3 : W := ⟨0xf000000,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0x1000000000,0x0,0x1000000000⟩
def p4095_10_w4 : W := ⟨0x1001041,0xff00ff00000000,0x303030303030303,0xfc00fc00000000,0x3fc03fc03030303,0x40000000000,0x0,0x40000000000⟩
def p4095_10_w5 : W := ⟨0x2002082,0xff000000000000ff,0x1414141414141414,0xeb000000000000eb,0xeb141414141414eb,0x1000000000001,0x0,0x1000000000001⟩
def p4095_10_w6 : W := ⟨0x4004104,0xff000000ff00,0x4848484848484848,0xb7000000b700,0x4848b7484848b748,0x40000000000040,0x0,0x40000000000040⟩
def p4095_10_w7 : W := ⟨0x8008208,0xffff0000,0xa0a0a0a0a0a0a0a0,0x5f5f0000,0xa0a0a0a05f5fa0a0,0x1000,0x0,0x1000⟩
def p4095_10_iw : List W := [p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6,p4095_10_w7]
lemma p4095_10_s : cN (pF 4095) 0xf00f3cf 0x300520e 0xc00a1c1 0xffffffffffffffff 0x820820820820820 0x8e38e28a28a2861 9 [(0xd00d34d,8),(0xb00b2cb,8),(0x70071c7,7),(0xf00f3c0,7),(0xf00f00f,7),(0xf0003cf,7),(0xf3cf,7),(0xe00e38e,6),(0xd00d340,6),(0xb00b2c0,6)] p4095_10_iw = true := by decide +kernel
def p4095_10_r : List St := (((p4095_10_iw).sublists.filter (oR 0xffffffffffffffff 0x820820820820820 0x8e38e28a28a2861 9)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a2861 (sumC l), l⟩))
def p4095_10_fr : St → Bool := fun s => !nF 0xf00f3cf 0x300520e 0xc00a1c1 0xffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p4095_10_st0 : St := ⟨0,0x8618a2861862820,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w4,p4095_10_w5,p4095_10_w6]⟩
def p4095_10_st1 : St := ⟨0,0x8618a18a1862820,[p4095_10_w0,p4095_10_w1,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6]⟩
def p4095_10_st2 : St := ⟨0,0x8618a1862862820,[p4095_10_w0,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6]⟩
def p4095_10_st3 : St := ⟨0,0x8a28a18618a2820,[p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6]⟩
def p4095_10_st4 : St := ⟨0,0x8618a1861862820,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6]⟩
def p4095_10_st5 : St := ⟨0,0x8a18a2861861860,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w4,p4095_10_w5,p4095_10_w7]⟩
def p4095_10_st6 : St := ⟨0,0x8a18a18a1861860,[p4095_10_w0,p4095_10_w1,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w7]⟩
def p4095_10_st7 : St := ⟨0,0x8a18a1862861860,[p4095_10_w0,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w7]⟩
def p4095_10_st8 : St := ⟨0,0x8e28a18618a1860,[p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w7]⟩
def p4095_10_st9 : St := ⟨0,0x8a18a1861861860,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w7]⟩
def p4095_10_st10 : St := ⟨0,0x8628a2861861821,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w4,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st11 : St := ⟨0,0x8628a18a1861821,[p4095_10_w0,p4095_10_w1,p4095_10_w3,p4095_10_w4,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st12 : St := ⟨0,0x8628a1862861821,[p4095_10_w0,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st13 : St := ⟨0,0x8a38a18618a1821,[p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st14 : St := ⟨0,0x8628a1861861821,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st15 : St := ⟨0,0x8618e2861861820,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st16 : St := ⟨0,0x8618e18a1861820,[p4095_10_w0,p4095_10_w1,p4095_10_w3,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st17 : St := ⟨0,0x8618e1862861820,[p4095_10_w0,p4095_10_w2,p4095_10_w3,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st18 : St := ⟨0,0x8a28e18618a1820,[p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st19 : St := ⟨0,0x8618e1861861820,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st20 : St := ⟨0,0x8618a2861861820,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w4,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st21 : St := ⟨0,0x8618a18a1861820,[p4095_10_w0,p4095_10_w1,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st22 : St := ⟨0,0x8618a1862861820,[p4095_10_w0,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st23 : St := ⟨0,0x8a28a18618a1820,[p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_st24 : St := ⟨0,0x8618a1861861820,[p4095_10_w0,p4095_10_w1,p4095_10_w2,p4095_10_w3,p4095_10_w4,p4095_10_w5,p4095_10_w6,p4095_10_w7]⟩
def p4095_10_rl : List St := [p4095_10_st0,p4095_10_st1,p4095_10_st2,p4095_10_st3,p4095_10_st4,p4095_10_st5,p4095_10_st6,p4095_10_st7,p4095_10_st8,p4095_10_st9,p4095_10_st10,p4095_10_st11,p4095_10_st12,p4095_10_st13,p4095_10_st14,p4095_10_st15,p4095_10_st16,p4095_10_st17,p4095_10_st18,p4095_10_st19,p4095_10_st20,p4095_10_st21,p4095_10_st22,p4095_10_st23,p4095_10_st24]
lemma p4095_10_sub : (p4095_10_r).all (fun s => (p4095_10_rl).contains s) = true := by decide +kernel
def p4095_10_fb : St → Bool := fun s => !nF 0xf00f3cf 0x300520e 0xc00a1c1 0xffffffffffffffff 0x820820820820820 8 13 s.ls s.pz s.ws
def p4095_10_fu : St → Bool := fun s => !nF 0xf00f3cf 0x300520e 0xc00a1c1 0xffffffffffffffff 0x820820820820820 8 12 s.ls s.pz s.ws
lemma p4095_10_rt0 : ([p4095_10_st0]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt1 : ([p4095_10_st1]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt2 : ([p4095_10_st2]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt3 : ([p4095_10_st3]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt4 : ([p4095_10_st4]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt5 : ([p4095_10_st5]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt6 : ([p4095_10_st6]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt7 : ([p4095_10_st7]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt8 : ([p4095_10_st8]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt9 : ([p4095_10_st9]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt10 : ([p4095_10_st10]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt11 : ([p4095_10_st11]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt12 : ([p4095_10_st12]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt13 : ([p4095_10_st13]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt14 : ([p4095_10_st14]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt15 : ([p4095_10_st15]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt16 : ([p4095_10_st16]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt17 : ([p4095_10_st17]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt18 : ([p4095_10_st18]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt19 : ([p4095_10_st19]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt20 : ([p4095_10_st20]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt21 : ([p4095_10_st21]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt22 : ([p4095_10_st22]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rt23 : ([p4095_10_st23]).all p4095_10_fr = true := by decide +kernel
lemma p4095_10_rg24 : ([p4095_10_st24]).all (fun s => !isGoalW 0x300520e s.ws) = true := by decide +kernel
def p4095_10_lb24 : List St := ([p4095_10_st24]).flatMap (kidsLB 0xf00f3cf 0xffffffffffffffff 0x820820820820820 8)
def p4095_10_lu24 : List St := ([p4095_10_st24]).flatMap (kidsLU 0xf00f3cf 0xffffffffffffffff 0x820820820820820 8)
lemma p4095_10_b24_0 : ((p4095_10_lb24).take 33).all p4095_10_fb = true := by decide +kernel
lemma p4095_10_b24_1 : ((p4095_10_lb24).drop 33).all p4095_10_fb = true := by decide +kernel
lemma p4095_10_u24_0 : (p4095_10_lu24).all p4095_10_fu = true := by decide +kernel
lemma p4095_10_rt24 : ([p4095_10_st24]).all p4095_10_fr = true := eR2 0xf00f3cf 0x300520e 0xc00a1c1 0xffffffffffffffff 0x820820820820820 6 8 9 13 12 p4095_10_fr p4095_10_fb p4095_10_fu [p4095_10_st24] p4095_10_lb24 p4095_10_lu24 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_10_rg24 (aF1 (p4095_10_lb24) p4095_10_fb 33 p4095_10_b24_0 p4095_10_b24_1) p4095_10_u24_0
lemma p4095_10 : SubRefute (pF 4095) 0xf00f3cf 9 13 := pS (pF 4095) p4095_10_s (bC p4095_9 (bC p4095_8 (bC p4095_7 (bC p4095_6 (bC p4095_5 (bC p4095_4 (bC p4095_3 (bC p4095_2 (bC p4095_1 (bC p4095_0 bN)))))))))) (Or.inl (uFR rfl (mAT p4095_10_sub (aCS p4095_10_rt0 (aCS p4095_10_rt1 (aCS p4095_10_rt2 (aCS p4095_10_rt3 (aCS p4095_10_rt4 (aCS p4095_10_rt5 (aCS p4095_10_rt6 (aCS p4095_10_rt7 (aCS p4095_10_rt8 (aCS p4095_10_rt9 (aCS p4095_10_rt10 (aCS p4095_10_rt11 (aCS p4095_10_rt12 (aCS p4095_10_rt13 (aCS p4095_10_rt14 (aCS p4095_10_rt15 (aCS p4095_10_rt16 (aCS p4095_10_rt17 (aCS p4095_10_rt18 (aCS p4095_10_rt19 (aCS p4095_10_rt20 (aCS p4095_10_rt21 (aCS p4095_10_rt22 (aCS p4095_10_rt23 (aCS p4095_10_rt24 (aNL p4095_10_fr)))))))))))))))))))))))))))))
lemma closed_4095 : blockedPool (pF 4095) := bR (pF 4095) 0xf00f3cf 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4095_10
lemma p4094_0 : SubRefute (pF 4094) 0x7007007 5 13 := uN 4094 0x7007007 0x3005006 0x4002001 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4094_1 : SubRefute (pF 4094) 0xb00b00b 6 13 := uN 4094 0xb00b00b 0x300100a 0x800a001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4094_2 : SubRefute (pF 4094) 0xd00d00d 6 13 := uN 4094 0xd00d00d 0x100500c 0xc008001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
def p4094_3_w0 : W := ⟨0xf000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0x0,0x0,0x0⟩
def p4094_3_w1 : W := ⟨0xf000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩
def p4094_3_w2 : W := ⟨0x1001001,0x3e0f8000,0x42108421,0x3c0f0000,0x7c1f0421,0x0,0x0,0x0⟩
def p4094_3_w3 : W := ⟨0x2002002,0x7c000001f,0x84210842,0x74000001d,0x74421085d,0x1,0x0,0x1⟩
def p4094_3_w4 : W := ⟨0x4004004,0x1f003e0,0x210842108,0x17002e0,0x2117422e8,0x40,0x0,0x40⟩
def p4094_3_w5 : W := ⟨0x8008008,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0x1000,0x0,0x1000⟩
def p4094_3_iw : List W := [p4094_3_w0,p4094_3_w1,p4094_3_w2,p4094_3_w3,p4094_3_w4,p4094_3_w5]
lemma p4094_3_s : cN (pF 4094) 0xf00f00f 0x300500e 0xc00a001 0x7ffffffff 0x20820 0x22861 8 [(0xd00d00d,7),(0xb00b00b,7),(0x7007007,6)] p4094_3_iw = true := by decide +kernel
def p4094_3_r : List St := (((p4094_3_iw).sublists.filter (oR 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩))
def p4094_3_fr : St → Bool := fun s => !nF 0xf00f00f 0x300500e 0xc00a001 0x7ffffffff 0x20820 8 13 s.ls s.pz s.ws
def p4094_3_st0 : St := ⟨0,0x22820,[p4094_3_w0,p4094_3_w1,p4094_3_w2,p4094_3_w3,p4094_3_w4]⟩
def p4094_3_st1 : St := ⟨0,0x21860,[p4094_3_w0,p4094_3_w1,p4094_3_w2,p4094_3_w3,p4094_3_w5]⟩
def p4094_3_st2 : St := ⟨0,0x21821,[p4094_3_w0,p4094_3_w1,p4094_3_w2,p4094_3_w4,p4094_3_w5]⟩
def p4094_3_st3 : St := ⟨0,0x21820,[p4094_3_w0,p4094_3_w1,p4094_3_w3,p4094_3_w4,p4094_3_w5]⟩
def p4094_3_st4 : St := ⟨0,0x21820,[p4094_3_w0,p4094_3_w1,p4094_3_w2,p4094_3_w3,p4094_3_w4,p4094_3_w5]⟩
def p4094_3_rl : List St := [p4094_3_st0,p4094_3_st1,p4094_3_st2,p4094_3_st3,p4094_3_st4]
lemma p4094_3_sub : (p4094_3_r).all (fun s => (p4094_3_rl).contains s) = true := by decide +kernel
lemma p4094_3_rt0 : ([p4094_3_st0]).all p4094_3_fr = true := by decide +kernel
lemma p4094_3_rt1 : ([p4094_3_st1]).all p4094_3_fr = true := by decide +kernel
lemma p4094_3_rt2 : ([p4094_3_st2]).all p4094_3_fr = true := by decide +kernel
lemma p4094_3_rt3 : ([p4094_3_st3]).all p4094_3_fr = true := by decide +kernel
lemma p4094_3_rt4 : ([p4094_3_st4]).all p4094_3_fr = true := by decide +kernel
lemma p4094_3 : SubRefute (pF 4094) 0xf00f00f 8 13 := pS (pF 4094) p4094_3_s (bC p4094_2 (bC p4094_1 (bC p4094_0 bN))) (Or.inl (uFR rfl (mAT p4094_3_sub (aCS p4094_3_rt0 (aCS p4094_3_rt1 (aCS p4094_3_rt2 (aCS p4094_3_rt3 (aCS p4094_3_rt4 (aNL p4094_3_fr)))))))))
lemma closed_4094 : blockedPool (pF 4094) := bR (pF 4094) 0xf00f00f 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4094_3
lemma p4093_0 : SubRefute (pF 4093) 0x659640 5 13 := uN 4093 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4093_1 : SubRefute (pF 4093) 0x34d340 6 13 := uN 4093 0x34d340 0x105200 0x248140 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4093_2 : SubRefute (pF 4093) 0x71c700 6 13 := uN 4093 0x71c700 0x504200 0x218500 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
def p4093_3_w0 : W := ⟨0x1d000,0x1fff80,0x183060c18,0x19f380,0x18319f398,0x0,0x0,0x0⟩
def p4093_3_w1 : W := ⟨0x740000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0x0,0x0,0x0⟩
def p4093_3_w2 : W := ⟨0x41040,0x3f80,0x2142850a1,0x2f00,0x214286f21,0x1,0x0,0x1⟩
def p4093_3_w3 : W := ⟨0x104100,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0x1000,0x0,0x1000⟩
def p4093_3_w4 : W := ⟨0x208200,0x7f,0x489122448,0x37,0x489122437,0x0,0x0,0x0⟩
def p4093_3_w5 : W := ⟨0x410400,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,0x40,0x0,0x40⟩
def p4093_3_iw : List W := [p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w4,p4093_3_w5]
lemma p4093_3_s : cN (pF 4093) 0x75d740 0x505200 0x258540 0x7ffffffff 0x20820 0x22861 8 [(0x71c700,7),(0x34d340,7),(0x659640,6)] p4093_3_iw = true := by decide +kernel
def p4093_3_r : List St := (((p4093_3_iw).sublists.filter (oR 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩))
def p4093_3_fr : St → Bool := fun s => !nF 0x75d740 0x505200 0x258540 0x7ffffffff 0x20820 8 13 s.ls s.pz s.ws
def p4093_3_st0 : St := ⟨0,0x21860,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w4]⟩
def p4093_3_st1 : St := ⟨0,0x21820,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w5]⟩
def p4093_3_st2 : St := ⟨0,0x22820,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w4,p4093_3_w5]⟩
def p4093_3_st3 : St := ⟨0,0x21821,[p4093_3_w0,p4093_3_w1,p4093_3_w3,p4093_3_w4,p4093_3_w5]⟩
def p4093_3_st4 : St := ⟨0,0x21820,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w4,p4093_3_w5]⟩
def p4093_3_rl : List St := [p4093_3_st0,p4093_3_st1,p4093_3_st2,p4093_3_st3,p4093_3_st4]
lemma p4093_3_sub : (p4093_3_r).all (fun s => (p4093_3_rl).contains s) = true := by decide +kernel
lemma p4093_3_rt0 : ([p4093_3_st0]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt1 : ([p4093_3_st1]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt2 : ([p4093_3_st2]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt3 : ([p4093_3_st3]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt4 : ([p4093_3_st4]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3 : SubRefute (pF 4093) 0x75d740 8 13 := pS (pF 4093) p4093_3_s (bC p4093_2 (bC p4093_1 (bC p4093_0 bN))) (Or.inl (uFR rfl (mAT p4093_3_sub (aCS p4093_3_rt0 (aCS p4093_3_rt1 (aCS p4093_3_rt2 (aCS p4093_3_rt3 (aCS p4093_3_rt4 (aNL p4093_3_fr)))))))))
lemma closed_4093 : blockedPool (pF 4093) := bR (pF 4093) 0x75d740 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4093_3
lemma p4091_0 : SubRefute (pF 4091) 0x659640 5 13 := uN 4091 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4091_1 : SubRefute (pF 4091) 0x249249 5 13 := uN 4091 0x249249 0x1208 0x248041 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4091_2 : SubRefute (pF 4091) 0x451451 5 13 := uN 4091 0x451451 0x401010 0x50441 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4091_3 : SubRefute (pF 4091) 0x19659 6 13 := uN 4091 0x19659 0x1218 0x18441 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4091_4 : SubRefute (pF 4091) 0x659019 6 13 := uN 4091 0x659019 0x401018 0x258001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4091_5 : SubRefute (pF 4091) 0x659659 8 13 := uN 4091 0x659659 0x401218 0x258441 0x7ffffffff 0x20820820 0x228a2861 8 [(0x659019,7),(0x19659,7),(0x451451,6),(0x249249,6),(0x659640,6)] (bC p4091_4 (bC p4091_3 (bC p4091_2 (bC p4091_1 (bC p4091_0 bN))))) (by decide +kernel)
lemma closed_4091 : blockedPool (pF 4091) := bR (pF 4091) 0x659659 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4091_5
lemma p4087_0 : SubRefute (pF 4087) 0x5d7017 6 13 := uN 4087 0x5d7017 0x505016 0xd2001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_1 : SubRefute (pF 4087) 0x17017017 6 13 := uN 4087 0x17017017 0x3005016 0x14012001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_2 : SubRefute (pF 4087) 0x175c0017 6 13 := uN 4087 0x175c0017 0x3500016 0x140c0001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_3 : SubRefute (pF 4087) 0x134d3000 6 13 := uN 4087 0x134d3000 0x3401000 0x100d2000 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_4 : SubRefute (pF 4087) 0x15555000 6 13 := uN 4087 0x15555000 0x1505000 0x14050000 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_5 : SubRefute (pF 4087) 0x15555015 6 13 := uN 4087 0x15555015 0x1505014 0x14050001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_6 : SubRefute (pF 4087) 0x16596016 6 13 := uN 4087 0x16596016 0x2504016 0x14092000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4087_7 : SubRefute (pF 4087) 0x175d7000 7 13 := uN 4087 0x175d7000 0x3505000 0x140d2000 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p4087_8 : SubRefute (pF 4087) 0x71c7007 7 13 := uN 4087 0x71c7007 0x3105006 0x40c2001 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p4087_9 : SubRefute (pF 4087) 0x134d3013 7 13 := uN 4087 0x134d3013 0x3401012 0x100d2001 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
def p4087_10_w0 : W := ⟨0x17,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x1040001000,0x0,0x1040001000⟩
def p4087_10_w1 : W := ⟨0x17000,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0x40000000000,0x0,0x40000000000⟩
def p4087_10_w2 : W := ⟨0x17000000,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x40000000000000,0x0,0x40000000000000⟩
def p4087_10_w3 : W := ⟨0x1041001,0xfe00000fe00000,0x912244891224489,0xec00000ec00000,0x9ec24489ec24489,0x40000,0x0,0x40000⟩
def p4087_10_w4 : W := ⟨0x2082002,0x7f0000000000007f,0x1224489122448912,0x6d0000000000006d,0x6d2448912244896d,0x41000000,0x0,0x41000000⟩
def p4087_10_w5 : W := ⟨0x4104004,0x3fff0003f80,0x2040810204081020,0x2fdf0002f80,0x204082fdf4082fa0,0x1000000001,0x0,0x1000000001⟩
def p4087_10_w6 : W := ⟨0x10410010,0x1fc00001fc000,0x4489122448912244,0xec00000ec000,0x4488ee24488ee244,0x40,0x0,0x40⟩
def p4087_10_iw : List W := [p4087_10_w0,p4087_10_w1,p4087_10_w2,p4087_10_w3,p4087_10_w4,p4087_10_w5,p4087_10_w6]
lemma p4087_10_s : cN (pF 4087) 0x175d7017 0x3505016 0x140d2001 0x7fffffffffffffff 0x820820820820820 0x8a28a28a28a1861 9 [(0x134d3013,8),(0x71c7007,8),(0x175d7000,8),(0x16596016,7),(0x15555015,7),(0x15555000,7),(0x134d3000,7),(0x175c0017,7),(0x17017017,7),(0x5d7017,7)] p4087_10_iw = true := by decide +kernel
def p4087_10_r : List St := (((p4087_10_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820820 0x8a28a28a28a1861 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1861 (sumC l), l⟩))
def p4087_10_fr : St → Bool := fun s => !nF 0x175d7017 0x3505016 0x140d2001 0x7fffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p4087_10_st0 : St := ⟨0,0x862860821860860,[p4087_10_w0,p4087_10_w1,p4087_10_w2,p4087_10_w3,p4087_10_w4,p4087_10_w5]⟩
def p4087_10_st1 : St := ⟨0,0x862861821860821,[p4087_10_w0,p4087_10_w1,p4087_10_w2,p4087_10_w3,p4087_10_w4,p4087_10_w6]⟩
def p4087_10_st2 : St := ⟨0,0x862860862860820,[p4087_10_w0,p4087_10_w1,p4087_10_w2,p4087_10_w3,p4087_10_w5,p4087_10_w6]⟩
def p4087_10_st3 : St := ⟨0,0x8628608218a0820,[p4087_10_w0,p4087_10_w1,p4087_10_w2,p4087_10_w4,p4087_10_w5,p4087_10_w6]⟩
def p4087_10_st4 : St := ⟨0,0x862860821860820,[p4087_10_w0,p4087_10_w1,p4087_10_w2,p4087_10_w3,p4087_10_w4,p4087_10_w5,p4087_10_w6]⟩
def p4087_10_rl : List St := [p4087_10_st0,p4087_10_st1,p4087_10_st2,p4087_10_st3,p4087_10_st4]
lemma p4087_10_sub : (p4087_10_r).all (fun s => (p4087_10_rl).contains s) = true := by decide +kernel
lemma p4087_10_rt0 : ([p4087_10_st0]).all p4087_10_fr = true := by decide +kernel
lemma p4087_10_rt1 : ([p4087_10_st1]).all p4087_10_fr = true := by decide +kernel
lemma p4087_10_rt2 : ([p4087_10_st2]).all p4087_10_fr = true := by decide +kernel
lemma p4087_10_rt3 : ([p4087_10_st3]).all p4087_10_fr = true := by decide +kernel
lemma p4087_10_rt4 : ([p4087_10_st4]).all p4087_10_fr = true := by decide +kernel
lemma p4087_10 : SubRefute (pF 4087) 0x175d7017 9 13 := pS (pF 4087) p4087_10_s (bC p4087_9 (bC p4087_8 (bC p4087_7 (bC p4087_6 (bC p4087_5 (bC p4087_4 (bC p4087_3 (bC p4087_2 (bC p4087_1 (bC p4087_0 bN)))))))))) (Or.inl (uFR rfl (mAT p4087_10_sub (aCS p4087_10_rt0 (aCS p4087_10_rt1 (aCS p4087_10_rt2 (aCS p4087_10_rt3 (aCS p4087_10_rt4 (aNL p4087_10_fr)))))))))
lemma closed_4087 : blockedPool (pF 4087) := bR (pF 4087) 0x175d7017 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4087_10
lemma p4079_0 : SubRefute (pF 4079) 0xf3cf 6 13 := tP (pF 4095) (pF 4079) 0xf3cf 6 6 (by decide +kernel) (by decide +kernel) p4095_3
lemma p4079_1 : SubRefute (pF 4079) 0xb0002cb 6 13 := uN 4079 0xb0002cb 0x300020a 0x80000c1 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4079_2 : SubRefute (pF 4079) 0xd00034d 6 13 := uN 4079 0xd00034d 0x100020c 0xc000141 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4079_3 : SubRefute (pF 4079) 0xf00f00f 6 13 := tP (pF 4095) (pF 4079) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p4079_4 : SubRefute (pF 4079) 0xf00f3c0 6 13 := tP (pF 4095) (pF 4079) 0xf00f3c0 6 6 (by decide +kernel) (by decide +kernel) p4095_6
lemma p4079_5 : SubRefute (pF 4079) 0x70071c7 6 13 := tP (pF 4095) (pF 4079) 0x70071c7 6 6 (by decide +kernel) (by decide +kernel) p4095_7
lemma p4079_6 : SubRefute (pF 4079) 0xe00e38e 6 13 := uN 4079 0xe00e38e 0x200420e 0xc00a180 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4079_7 : SubRefute (pF 4079) 0xf0003cf 7 13 := uN 4079 0xf0003cf 0x300020e 0xc0001c1 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p4079_8 : SubRefute (pF 4079) 0xb00b2cb 7 13 := tP (pF 4095) (pF 4079) 0xb00b2cb 7 7 (by decide +kernel) (by decide +kernel) p4095_8
lemma p4079_9 : SubRefute (pF 4079) 0xd00d34d 7 13 := tP (pF 4095) (pF 4079) 0xd00d34d 7 7 (by decide +kernel) (by decide +kernel) p4095_9
lemma p4079_10 : SubRefute (pF 4079) 0xf00f3cf 9 13 := tP (pF 4095) (pF 4079) 0xf00f3cf 9 9 (by decide +kernel) (by decide +kernel) p4095_10
lemma closed_4079 : blockedPool (pF 4079) := bR (pF 4079) 0xf00f3cf 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4079_10
lemma p4063_0 : SubRefute (pF 4063) 0xf00f00f 6 13 := tP (pF 4095) (pF 4063) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p4063_1 : SubRefute (pF 4063) 0x3c000f00f 6 13 := uN 4063 0x3c000f00f 0x30000500e 0xc000a001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4063_2 : SubRefute (pF 4063) 0x3cf00000f 6 13 := uN 4063 0x3cf00000f 0x30300000e 0xcc000001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4063_3 : SubRefute (pF 4063) 0x2cb00b000 6 13 := uN 4063 0x2cb00b000 0x203001000 0xc800a000 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4063_4 : SubRefute (pF 4063) 0x34d00d000 6 13 := uN 4063 0x34d00d000 0x301005000 0x4c008000 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4063_5 : SubRefute (pF 4063) 0x34d00d00d 6 13 := uN 4063 0x34d00d00d 0x30100500c 0x4c008001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4063_6 : SubRefute (pF 4063) 0x38e00e00e 6 13 := uN 4063 0x38e00e00e 0x30200400e 0x8c00a000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4063_7 : SubRefute (pF 4063) 0x3cf00f000 7 13 := uN 4063 0x3cf00f000 0x303005000 0xcc00a000 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p4063_8 : SubRefute (pF 4063) 0x1c7007007 7 13 := uN 4063 0x1c7007007 0x103005006 0xc4002001 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p4063_9 : SubRefute (pF 4063) 0x2cb00b00b 7 13 := uN 4063 0x2cb00b00b 0x20300100a 0xc800a001 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
def p4063_10_w0 : W := ⟨0xf,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x1040001000,0x0,0x1040001000⟩
def p4063_10_w1 : W := ⟨0xf000,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0x40000000000,0x0,0x40000000000⟩
def p4063_10_w2 : W := ⟨0xf000000,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0x1000000000000,0x0,0x1000000000000⟩
def p4063_10_w3 : W := ⟨0x41001001,0x3f80fe00000,0x2142850a142850a1,0x2f00bc00000,0x214286f21bc850a1,0x40000,0x0,0x40000⟩
def p4063_10_w4 : W := ⟨0x82002002,0x1fc000000007f,0x42850a142850a142,0xf4000000003d,0x4284f6142850a13d,0x41000000,0x0,0x41000000⟩
def p4063_10_w5 : W := ⟨0x104004004,0xfe0007f0003f80,0x810204081020408,0xee000770003b80,0x8ee204771023b88,0x1000000001,0x0,0x1000000001⟩
def p4063_10_w6 : W := ⟨0x208008008,0x7f000000001fc000,0x142850a142850a14,0x6b000000001ac000,0x6b2850a1429aca14,0x40,0x0,0x40⟩
def p4063_10_iw : List W := [p4063_10_w0,p4063_10_w1,p4063_10_w2,p4063_10_w3,p4063_10_w4,p4063_10_w5,p4063_10_w6]
lemma p4063_10_s : cN (pF 4063) 0x3cf00f00f 0x30300500e 0xcc00a001 0x7fffffffffffffff 0x820820820820820 0x8a28a28a28a1861 9 [(0x2cb00b00b,8),(0x1c7007007,8),(0x3cf00f000,8),(0x38e00e00e,7),(0x34d00d00d,7),(0x34d00d000,7),(0x2cb00b000,7),(0x3cf00000f,7),(0x3c000f00f,7),(0xf00f00f,7)] p4063_10_iw = true := by decide +kernel
def p4063_10_r : List St := (((p4063_10_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820820 0x8a28a28a28a1861 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1861 (sumC l), l⟩))
def p4063_10_fr : St → Bool := fun s => !nF 0x3cf00f00f 0x30300500e 0xcc00a001 0x7fffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p4063_10_st0 : St := ⟨0,0x8a1860821860860,[p4063_10_w0,p4063_10_w1,p4063_10_w2,p4063_10_w3,p4063_10_w4,p4063_10_w5]⟩
def p4063_10_st1 : St := ⟨0,0x8a1861821860821,[p4063_10_w0,p4063_10_w1,p4063_10_w2,p4063_10_w3,p4063_10_w4,p4063_10_w6]⟩
def p4063_10_st2 : St := ⟨0,0x8a1860862860820,[p4063_10_w0,p4063_10_w1,p4063_10_w2,p4063_10_w3,p4063_10_w5,p4063_10_w6]⟩
def p4063_10_st3 : St := ⟨0,0x8a18608218a0820,[p4063_10_w0,p4063_10_w1,p4063_10_w2,p4063_10_w4,p4063_10_w5,p4063_10_w6]⟩
def p4063_10_st4 : St := ⟨0,0x8a1860821860820,[p4063_10_w0,p4063_10_w1,p4063_10_w2,p4063_10_w3,p4063_10_w4,p4063_10_w5,p4063_10_w6]⟩
def p4063_10_rl : List St := [p4063_10_st0,p4063_10_st1,p4063_10_st2,p4063_10_st3,p4063_10_st4]
lemma p4063_10_sub : (p4063_10_r).all (fun s => (p4063_10_rl).contains s) = true := by decide +kernel
lemma p4063_10_rt0 : ([p4063_10_st0]).all p4063_10_fr = true := by decide +kernel
lemma p4063_10_rt1 : ([p4063_10_st1]).all p4063_10_fr = true := by decide +kernel
lemma p4063_10_rt2 : ([p4063_10_st2]).all p4063_10_fr = true := by decide +kernel
lemma p4063_10_rt3 : ([p4063_10_st3]).all p4063_10_fr = true := by decide +kernel
lemma p4063_10_rt4 : ([p4063_10_st4]).all p4063_10_fr = true := by decide +kernel
lemma p4063_10 : SubRefute (pF 4063) 0x3cf00f00f 9 13 := pS (pF 4063) p4063_10_s (bC p4063_9 (bC p4063_8 (bC p4063_7 (bC p4063_6 (bC p4063_5 (bC p4063_4 (bC p4063_3 (bC p4063_2 (bC p4063_1 (bC p4063_0 bN)))))))))) (Or.inl (uFR rfl (mAT p4063_10_sub (aCS p4063_10_rt0 (aCS p4063_10_rt1 (aCS p4063_10_rt2 (aCS p4063_10_rt3 (aCS p4063_10_rt4 (aNL p4063_10_fr)))))))))
lemma closed_4063 : blockedPool (pF 4063) := bR (pF 4063) 0x3cf00f00f 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4063_10
lemma p4031_0 : SubRefute (pF 4031) 0x659640 5 13 := uN 4031 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p4031_1 : SubRefute (pF 4031) 0x19659 6 13 := uN 4031 0x19659 0x1218 0x18441 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p4031_2 : SubRefute (pF 4031) 0x659019 6 13 := uN 4031 0x659019 0x401018 0x258001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
def p4031_3_w0 : W := ⟨0x19,0x3fff,0x10204081,0x3f7e,0x10207f7e,0x1000,0x0,0x1000⟩
def p4031_3_w1 : W := ⟨0x640,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0x1,0x0,0x1⟩
def p4031_3_w2 : W := ⟨0x19000,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0x0,0x0,0x0⟩
def p4031_3_w3 : W := ⟨0x640000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0x40,0x0,0x40⟩
def p4031_3_w4 : W := ⟨0x208208,0x1fc07f,0x489122448,0xdc037,0x4890de437,0x0,0x0,0x0⟩
def p4031_3_w5 : W := ⟨0x410410,0x7f0003f80,0x142850a14,0x6b0003580,0x6b2853594,0x0,0x0,0x0⟩
def p4031_3_iw : List W := [p4031_3_w0,p4031_3_w1,p4031_3_w2,p4031_3_w3,p4031_3_w4,p4031_3_w5]
lemma p4031_3_s : cN (pF 4031) 0x659659 0x401218 0x258441 0x7ffffffff 0x20820 0x22861 8 [(0x659019,7),(0x19659,7),(0x659640,6)] p4031_3_iw = true := by decide +kernel
def p4031_3_r : List St := (((p4031_3_iw).sublists.filter (oR 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩))
def p4031_3_fr : St → Bool := fun s => !nF 0x659659 0x401218 0x258441 0x7ffffffff 0x20820 8 13 s.ls s.pz s.ws
def p4031_3_st0 : St := ⟨0,0x21860,[p4031_3_w0,p4031_3_w1,p4031_3_w2,p4031_3_w4,p4031_3_w5]⟩
def p4031_3_st1 : St := ⟨0,0x21820,[p4031_3_w0,p4031_3_w1,p4031_3_w3,p4031_3_w4,p4031_3_w5]⟩
def p4031_3_st2 : St := ⟨0,0x21821,[p4031_3_w0,p4031_3_w2,p4031_3_w3,p4031_3_w4,p4031_3_w5]⟩
def p4031_3_st3 : St := ⟨0,0x22820,[p4031_3_w1,p4031_3_w2,p4031_3_w3,p4031_3_w4,p4031_3_w5]⟩
def p4031_3_st4 : St := ⟨0,0x21820,[p4031_3_w0,p4031_3_w1,p4031_3_w2,p4031_3_w3,p4031_3_w4,p4031_3_w5]⟩
def p4031_3_rl : List St := [p4031_3_st0,p4031_3_st1,p4031_3_st2,p4031_3_st3,p4031_3_st4]
lemma p4031_3_sub : (p4031_3_r).all (fun s => (p4031_3_rl).contains s) = true := by decide +kernel
lemma p4031_3_rt0 : ([p4031_3_st0]).all p4031_3_fr = true := by decide +kernel
lemma p4031_3_rt1 : ([p4031_3_st1]).all p4031_3_fr = true := by decide +kernel
lemma p4031_3_rt2 : ([p4031_3_st2]).all p4031_3_fr = true := by decide +kernel
lemma p4031_3_rt3 : ([p4031_3_st3]).all p4031_3_fr = true := by decide +kernel
lemma p4031_3_rt4 : ([p4031_3_st4]).all p4031_3_fr = true := by decide +kernel
lemma p4031_3 : SubRefute (pF 4031) 0x659659 8 13 := pS (pF 4031) p4031_3_s (bC p4031_2 (bC p4031_1 (bC p4031_0 bN))) (Or.inl (uFR rfl (mAT p4031_3_sub (aCS p4031_3_rt0 (aCS p4031_3_rt1 (aCS p4031_3_rt2 (aCS p4031_3_rt3 (aCS p4031_3_rt4 (aNL p4031_3_fr)))))))))
lemma closed_4031 : blockedPool (pF 4031) := bR (pF 4031) 0x659659 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4031_3
lemma p3967_0 : SubRefute (pF 3967) 0xd00d340 5 13 := tP (pF 4095) (pF 3967) 0xd00d340 5 5 (by decide +kernel) (by decide +kernel) p4095_1
lemma p3967_1 : SubRefute (pF 3967) 0xe00e380 5 13 := uN 3967 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3967_2 : SubRefute (pF 3967) 0xf3cf 6 13 := tP (pF 4095) (pF 3967) 0xf3cf 6 6 (by decide +kernel) (by decide +kernel) p4095_3
lemma p3967_3 : SubRefute (pF 3967) 0xf0003cf 6 13 := tP (pF 4095) (pF 3967) 0xf0003cf 6 6 (by decide +kernel) (by decide +kernel) p4095_4
lemma p3967_4 : SubRefute (pF 3967) 0xf00f00f 6 13 := tP (pF 4095) (pF 3967) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p3967_5 : SubRefute (pF 3967) 0xf00f3c0 6 13 := tP (pF 4095) (pF 3967) 0xf00f3c0 6 6 (by decide +kernel) (by decide +kernel) p4095_6
lemma p3967_6 : SubRefute (pF 3967) 0x70071c7 6 13 := tP (pF 4095) (pF 3967) 0x70071c7 6 6 (by decide +kernel) (by decide +kernel) p4095_7
lemma p3967_7 : SubRefute (pF 3967) 0xe00e38e 6 13 := uN 3967 0xe00e38e 0x200420e 0xc00a180 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3967_8 : SubRefute (pF 3967) 0xb00b2cb 7 13 := tP (pF 4095) (pF 3967) 0xb00b2cb 7 7 (by decide +kernel) (by decide +kernel) p4095_8
lemma p3967_9 : SubRefute (pF 3967) 0xd00d34d 7 13 := tP (pF 4095) (pF 3967) 0xd00d34d 7 7 (by decide +kernel) (by decide +kernel) p4095_9
lemma p3967_10 : SubRefute (pF 3967) 0xf00f3cf 9 13 := tP (pF 4095) (pF 3967) 0xf00f3cf 9 9 (by decide +kernel) (by decide +kernel) p4095_10
lemma closed_3967 : blockedPool (pF 3967) := bR (pF 3967) 0xf00f3cf 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3967_10
lemma p3839_0 : SubRefute (pF 3839) 0xd00d340 5 13 := tP (pF 4095) (pF 3839) 0xd00d340 5 5 (by decide +kernel) (by decide +kernel) p4095_1
lemma p3839_1 : SubRefute (pF 3839) 0xe00e380 5 13 := uN 3839 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3839_2 : SubRefute (pF 3839) 0xf3cf 6 13 := tP (pF 4095) (pF 3839) 0xf3cf 6 6 (by decide +kernel) (by decide +kernel) p4095_3
lemma p3839_3 : SubRefute (pF 3839) 0xf0003cf 6 13 := tP (pF 4095) (pF 3839) 0xf0003cf 6 6 (by decide +kernel) (by decide +kernel) p4095_4
lemma p3839_4 : SubRefute (pF 3839) 0xf00f00f 6 13 := tP (pF 4095) (pF 3839) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p3839_5 : SubRefute (pF 3839) 0xf00f3c0 6 13 := tP (pF 4095) (pF 3839) 0xf00f3c0 6 6 (by decide +kernel) (by decide +kernel) p4095_6
lemma p3839_6 : SubRefute (pF 3839) 0x70071c7 6 13 := tP (pF 4095) (pF 3839) 0x70071c7 6 6 (by decide +kernel) (by decide +kernel) p4095_7
lemma p3839_7 : SubRefute (pF 3839) 0xe00e38e 6 13 := uN 3839 0xe00e38e 0x200420e 0xc00a180 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3839_8 : SubRefute (pF 3839) 0xb00b2cb 7 13 := tP (pF 4095) (pF 3839) 0xb00b2cb 7 7 (by decide +kernel) (by decide +kernel) p4095_8
lemma p3839_9 : SubRefute (pF 3839) 0xd00d34d 7 13 := tP (pF 4095) (pF 3839) 0xd00d34d 7 7 (by decide +kernel) (by decide +kernel) p4095_9
lemma p3839_10 : SubRefute (pF 3839) 0xf00f3cf 9 13 := tP (pF 4095) (pF 3839) 0xf00f3cf 9 9 (by decide +kernel) (by decide +kernel) p4095_10
lemma closed_3839 : blockedPool (pF 3839) := bR (pF 3839) 0xf00f3cf 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3839_10
lemma p3583_0 : SubRefute (pF 3583) 0x1d740 5 13 := uN 3583 0x1d740 0x5200 0x18540 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3583_1 : SubRefute (pF 3583) 0x740740 5 13 := uN 3583 0x740740 0x500200 0x240540 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3583_2 : SubRefute (pF 3583) 0x659640 5 13 := uN 3583 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3583_3 : SubRefute (pF 3583) 0x34d340 6 13 := uN 3583 0x34d340 0x105200 0x248140 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3583_4 : SubRefute (pF 3583) 0x71c700 6 13 := uN 3583 0x71c700 0x504200 0x218500 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3583_5 : SubRefute (pF 3583) 0x75d740 8 13 := uN 3583 0x75d740 0x505200 0x258540 0x7ffffffff 0x20820820 0x228a2861 8 [(0x71c700,7),(0x34d340,7),(0x659640,6),(0x740740,6),(0x1d740,6)] (bC p3583_4 (bC p3583_3 (bC p3583_2 (bC p3583_1 (bC p3583_0 bN))))) (by decide +kernel)
lemma closed_3583 : blockedPool (pF 3583) := bR (pF 3583) 0x75d740 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3583_5
lemma p3071_0 : SubRefute (pF 3071) 0x1a680680 5 13 := uN 3071 0x1a680680 0x2400200 0x18280480 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3071_1 : SubRefute (pF 3071) 0x6c06db 6 13 := uN 3071 0x6c06db 0x40021a 0x2c04c1 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_2 : SubRefute (pF 3071) 0x1b0006db 6 13 := uN 3071 0x1b0006db 0x300021a 0x180004c1 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_3 : SubRefute (pF 3071) 0x134c0013 6 13 := uN 3071 0x134c0013 0x3400012 0x100c0001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_4 : SubRefute (pF 3071) 0x1b6c06c0 6 13 := uN 3071 0x1b6c06c0 0x3400200 0x182c04c0 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_5 : SubRefute (pF 3071) 0xb2c02cb 6 13 := uN 3071 0xb2c02cb 0x300020a 0x82c00c1 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_6 : SubRefute (pF 3071) 0x19640659 6 13 := uN 3071 0x19640659 0x1400218 0x18240441 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_7 : SubRefute (pF 3071) 0x1a68069a 6 13 := uN 3071 0x1a68069a 0x240021a 0x18280480 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3071_8 : SubRefute (pF 3071) 0x1b6c001b 7 13 := uN 3071 0x1b6c001b 0x340001a 0x182c0001 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p3071_9 : SubRefute (pF 3071) 0x134c04d3 7 13 := uN 3071 0x134c04d3 0x3400012 0x100c04c1 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
def p3071_10_w0 : W := ⟨0x1b,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0x40000040000000,0x0,0x40000040000000⟩
def p3071_10_w1 : W := ⟨0x6c0,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0x1000000040,0x0,0x1000000040⟩
def p3071_10_w2 : W := ⟨0x6c0000,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,0x40000000000,0x0,0x40000000000⟩
def p3071_10_w3 : W := ⟨0x1b000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x1000000000000,0x0,0x1000000000000⟩
def p3071_10_w4 : W := ⟨0x1040041,0x3fe00000000000,0x4c26130984c2613,0x3d800000000000,0x4fd8130984c2613,0x40000000001000,0x0,0x40000000001000⟩
def p3071_10_w5 : W := ⟨0x2080082,0x7fc00000000001ff,0x904824120904824,0x76c00000000001db,0x76c48241209049db,0x40000,0x0,0x40000⟩
def p3071_10_w6 : W := ⟨0x8200208,0xff803fe00,0x30180c06030180c0,0x9f8027e00,0x30180c09fb027ec0,0x1000000001,0x0,0x1000000001⟩
def p3071_10_iw : List W := [p3071_10_w0,p3071_10_w1,p3071_10_w2,p3071_10_w3,p3071_10_w4,p3071_10_w5,p3071_10_w6]
lemma p3071_10_s : cN (pF 3071) 0x1b6c06db 0x340021a 0x182c04c1 0x7fffffffffffffff 0x820820820820820 0x8e28a28a28a2861 9 [(0x134c04d3,8),(0x1b6c001b,8),(0x1a68069a,7),(0x19640659,7),(0xb2c02cb,7),(0x1b6c06c0,7),(0x134c0013,7),(0x1b0006db,7),(0x6c06db,7),(0x1a680680,6)] p3071_10_iw = true := by decide +kernel
def p3071_10_r : List St := (((p3071_10_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820820 0x8e28a28a28a2861 9)).map (fun l => ⟨0, Nat.sub 0x8e28a28a28a2861 (sumC l), l⟩))
def p3071_10_fr : St → Bool := fun s => !nF 0x1b6c06db 0x340021a 0x182c04c1 0x7fffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p3071_10_st0 : St := ⟨0,0x862860862861820,[p3071_10_w0,p3071_10_w1,p3071_10_w2,p3071_10_w4,p3071_10_w5,p3071_10_w6]⟩
def p3071_10_st1 : St := ⟨0,0x8618a0862861820,[p3071_10_w0,p3071_10_w1,p3071_10_w3,p3071_10_w4,p3071_10_w5,p3071_10_w6]⟩
def p3071_10_st2 : St := ⟨0,0x861861862861860,[p3071_10_w0,p3071_10_w2,p3071_10_w3,p3071_10_w4,p3071_10_w5,p3071_10_w6]⟩
def p3071_10_st3 : St := ⟨0,0x8a18608a2861820,[p3071_10_w1,p3071_10_w2,p3071_10_w3,p3071_10_w4,p3071_10_w5,p3071_10_w6]⟩
def p3071_10_st4 : St := ⟨0,0x861860862861820,[p3071_10_w0,p3071_10_w1,p3071_10_w2,p3071_10_w3,p3071_10_w4,p3071_10_w5,p3071_10_w6]⟩
def p3071_10_rl : List St := [p3071_10_st0,p3071_10_st1,p3071_10_st2,p3071_10_st3,p3071_10_st4]
lemma p3071_10_sub : (p3071_10_r).all (fun s => (p3071_10_rl).contains s) = true := by decide +kernel
lemma p3071_10_rt0 : ([p3071_10_st0]).all p3071_10_fr = true := by decide +kernel
lemma p3071_10_rt1 : ([p3071_10_st1]).all p3071_10_fr = true := by decide +kernel
lemma p3071_10_rt2 : ([p3071_10_st2]).all p3071_10_fr = true := by decide +kernel
lemma p3071_10_rt3 : ([p3071_10_st3]).all p3071_10_fr = true := by decide +kernel
lemma p3071_10_rt4 : ([p3071_10_st4]).all p3071_10_fr = true := by decide +kernel
lemma p3071_10 : SubRefute (pF 3071) 0x1b6c06db 9 13 := pS (pF 3071) p3071_10_s (bC p3071_9 (bC p3071_8 (bC p3071_7 (bC p3071_6 (bC p3071_5 (bC p3071_4 (bC p3071_3 (bC p3071_2 (bC p3071_1 (bC p3071_0 bN)))))))))) (Or.inl (uFR rfl (mAT p3071_10_sub (aCS p3071_10_rt0 (aCS p3071_10_rt1 (aCS p3071_10_rt2 (aCS p3071_10_rt3 (aCS p3071_10_rt4 (aNL p3071_10_fr)))))))))
lemma closed_3071 : blockedPool (pF 3071) := bR (pF 3071) 0x1b6c06db 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3071_10
lemma p2047_0 : SubRefute (pF 2047) 0xbae00002e 5 13 := uN 2047 0xbae00002e 0x30200000e 0x8ac000020 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_1 : SubRefute (pF 2047) 0xdb6000036 6 13 := uN 2047 0xdb6000036 0x102000016 0xcb4000020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_2 : SubRefute (pF 2047) 0xeba00003a 6 13 := uN 2047 0xeba00003a 0x20200001a 0xcb8000020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_3 : SubRefute (pF 2047) 0xfbe00003e 7 13 := uN 2047 0xfbe00003e 0x30200001e 0xcbc000020 0xffffffffffffff 0x20820 0x21820 7 [(0xeba00003a,7),(0xdb6000036,7),(0xbae00002e,6)] (bC p2047_2 (bC p2047_1 (bC p2047_0 bN))) (by decide +kernel)
lemma p2047_4 : SubRefute (pF 2047) 0x38e380000 5 13 := uN 2047 0x38e380000 0x302100000 0x8c280000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_5 : SubRefute (pF 2047) 0xbaeb80000 5 13 := uN 2047 0xbaeb80000 0x302100000 0x8aca80000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_6 : SubRefute (pF 2047) 0x2eb8002e 6 13 := uN 2047 0x2eb8002e 0x210000e 0x2ca80020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_7 : SubRefute (pF 2047) 0x38e38000e 6 13 := uN 2047 0x38e38000e 0x30210000e 0x8c280000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_8 : SubRefute (pF 2047) 0xbaeb8002e 7 13 := uN 2047 0xbaeb8002e 0x30210000e 0x8aca80020 0x7fffffffffffffff 0x20820820 0x21861820 7 [(0x38e38000e,7),(0x2eb8002e,7),(0xbaeb80000,6),(0x38e380000,6),(0xbae00002e,6)] (bC p2047_7 (bC p2047_6 (bC p2047_5 (bC p2047_4 (bC p2047_0 bN))))) (by decide +kernel)
lemma p2047_9 : SubRefute (pF 2047) 0x36d80036 5 13 := uN 2047 0x36d80036 0x2500016 0x34880020 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_10 : SubRefute (pF 2047) 0x596580000 5 13 := uN 2047 0x596580000 0x102500000 0x494080000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_11 : SubRefute (pF 2047) 0xdb6d80000 5 13 := uN 2047 0xdb6d80000 0x102500000 0xcb4880000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_12 : SubRefute (pF 2047) 0x596580016 6 13 := uN 2047 0x596580016 0x102500016 0x494080000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_13 : SubRefute (pF 2047) 0xdb6d80036 7 13 := uN 2047 0xdb6d80036 0x102500016 0xcb4880020 0x7fffffffffffffff 0x20820820 0x21861820 7 [(0x596580016,7),(0xdb6000036,7),(0xdb6d80000,6),(0x596580000,6),(0x36d80036,6)] (bC p2047_12 (bC p2047_1 (bC p2047_11 (bC p2047_10 (bC p2047_9 bN))))) (by decide +kernel)
lemma p2047_14 : SubRefute (pF 2047) 0x69a68001a 5 13 := uN 2047 0x69a68001a 0x20240001a 0x498280000 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_15 : SubRefute (pF 2047) 0x3ae8003a 6 13 := uN 2047 0x3ae8003a 0x240001a 0x38a80020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_16 : SubRefute (pF 2047) 0xe80e8003a 6 13 := uN 2047 0xe80e8003a 0x20040001a 0xc80a80020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_17 : SubRefute (pF 2047) 0xebae8003a 7 13 := uN 2047 0xebae8003a 0x20240001a 0xcb8a80020 0xfffffffffffffff 0x820820 0x860820 7 [(0xeba00003a,7),(0xe80e8003a,7),(0x3ae8003a,7),(0x69a68001a,6)] (bC p2047_2 (bC p2047_16 (bC p2047_15 (bC p2047_14 bN)))) (by decide +kernel)
lemma p2047_18 : SubRefute (pF 2047) 0x3ef8003e 7 13 := uN 2047 0x3ef8003e 0x250001e 0x3ca80020 0xffffffffffffff 0x20820 0x21820 7 [(0x3ae8003a,7),(0x2eb8002e,7),(0x36d80036,6)] (bC p2047_15 (bC p2047_6 (bC p2047_9 bN))) (by decide +kernel)
lemma p2047_19 : SubRefute (pF 2047) 0xf00f0003c 5 13 := uN 2047 0xf00f0003c 0x30050001c 0xc00a00020 0x7ffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_20 : SubRefute (pF 2047) 0xf80f8003e 7 13 := uN 2047 0xf80f8003e 0x30050001e 0xc80a80020 0xffffffffffffff 0x820 0x860 7 [(0xe80e8003a,7),(0xf00f0003c,6)] (bC p2047_16 (bC p2047_19 bN)) (by decide +kernel)
lemma p2047_21 : SubRefute (pF 2047) 0xfbe00003e 7 13 := tP (pF 2047) (pF 2047) 0xfbe00003e 7 7 (by decide +kernel) (by decide +kernel) p2047_3
lemma p2047_22 : SubRefute (pF 2047) 0xbaeb8002e 7 13 := tP (pF 2047) (pF 2047) 0xbaeb8002e 7 7 (by decide +kernel) (by decide +kernel) p2047_8
lemma p2047_23 : SubRefute (pF 2047) 0xdb6d80036 7 13 := tP (pF 2047) (pF 2047) 0xdb6d80036 7 7 (by decide +kernel) (by decide +kernel) p2047_13
lemma p2047_24 : SubRefute (pF 2047) 0xebae8003a 7 13 := tP (pF 2047) (pF 2047) 0xebae8003a 7 7 (by decide +kernel) (by decide +kernel) p2047_17
def p2047_25_w0 : W := ⟨0x3e,0xfffffffffff,0x10020040080100200400801,0xffdffbff7fe,0x100200400801ffdffbff7fe,0x0,0x0,0x0⟩
def p2047_25_w1 : W := ⟨0xf80000,0x3fffff00000000000,0xe01c0380700e01c0380700e,0x3f8ff100000000000,0xe01c03bf8ff101c0380700e,0x40000000040000,0x0,0x40000000040000⟩
def p2047_25_w2 : W := ⟨0x3e000000,0x1ffc0000000000000000,0xf01e03c0780f01e03c0780f0,0x1c3c0000000000000000,0xf01e1c3c780f01e03c0780f0,0x1000000,0x0,0x1000000⟩
def p2047_25_w3 : W := ⟨0xf80000000,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0x40000000,0x0,0x40000000⟩
def p2047_25_w4 : W := ⟨0x82080002,0x1ffc00000000000007ff,0x1022044088110220440881102,0x1bf400000000000006fd,0x102205bf481102204408816fd,0x0,0x0,0x0⟩
def p2047_25_w5 : W := ⟨0x104100004,0xffe000007ff000003ff800,0x100200400801002004008010,0xfde000007ef000003f7800,0x10fde040087ef020043f7810,0x1000000001,0x0,0x1000000001⟩
def p2047_25_w6 : W := ⟨0x208200008,0x7ff00000000000001ffc00000,0x240480901202404809012024,0x7db00000000000001f6c00000,0x7db04809012024049f6c12024,0x40000000040,0x0,0x40000000040⟩
def p2047_25_w7 : W := ⟨0x410400010,0x3ff800ffe00000000,0x2404809012024048090120240,0x2df800b7e00000000,0x240480902dfa40b7e90120240,0x1000000001000,0x0,0x1000000001000⟩
def p2047_25_iw : List W := [p2047_25_w0,p2047_25_w1,p2047_25_w2,p2047_25_w3,p2047_25_w4,p2047_25_w5,p2047_25_w6,p2047_25_w7]
lemma p2047_25_s : cN (pF 2047) 0xfbef8003e 0x30250001e 0xcbca80020 0x7ffffffffffffffffffffffff 0x820820820820820 0x861861861861861 9 [(0xebae8003a,8),(0xdb6d80036,8),(0xbaeb8002e,8),(0xfbe00003e,8),(0xf80f8003e,8),(0x3ef8003e,8),(0xebae8003a,8),(0xdb6d80036,8),(0xbaeb8002e,8),(0xfbe00003e,8)] p2047_25_iw = true := by decide +kernel
def p2047_25_r : List St := (((p2047_25_iw).sublists.filter (oR 0x7ffffffffffffffffffffffff 0x820820820820820 0x861861861861861 9)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_25_fr : St → Bool := fun s => !nF 0xfbef8003e 0x30250001e 0xcbca80020 0x7ffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_25_st0 : St := ⟨0,0x820820860820820,[p2047_25_w0,p2047_25_w1,p2047_25_w2,p2047_25_w4,p2047_25_w5,p2047_25_w6,p2047_25_w7]⟩
def p2047_25_st1 : St := ⟨0,0x820820821820820,[p2047_25_w0,p2047_25_w1,p2047_25_w3,p2047_25_w4,p2047_25_w5,p2047_25_w6,p2047_25_w7]⟩
def p2047_25_st2 : St := ⟨0,0x860820820860820,[p2047_25_w0,p2047_25_w2,p2047_25_w3,p2047_25_w4,p2047_25_w5,p2047_25_w6,p2047_25_w7]⟩
def p2047_25_st3 : St := ⟨0,0x820820820820820,[p2047_25_w1,p2047_25_w2,p2047_25_w3,p2047_25_w4,p2047_25_w5,p2047_25_w6,p2047_25_w7]⟩
def p2047_25_st4 : St := ⟨0,0x820820820820820,[p2047_25_w0,p2047_25_w1,p2047_25_w2,p2047_25_w3,p2047_25_w4,p2047_25_w5,p2047_25_w6,p2047_25_w7]⟩
def p2047_25_rl : List St := [p2047_25_st0,p2047_25_st1,p2047_25_st2,p2047_25_st3,p2047_25_st4]
lemma p2047_25_sub : (p2047_25_r).all (fun s => (p2047_25_rl).contains s) = true := by decide +kernel
lemma p2047_25_rt0 : ([p2047_25_st0]).all p2047_25_fr = true := by decide +kernel
lemma p2047_25_rt1 : ([p2047_25_st1]).all p2047_25_fr = true := by decide +kernel
lemma p2047_25_rt2 : ([p2047_25_st2]).all p2047_25_fr = true := by decide +kernel
lemma p2047_25_rt3 : ([p2047_25_st3]).all p2047_25_fr = true := by decide +kernel
lemma p2047_25_rt4 : ([p2047_25_st4]).all p2047_25_fr = true := by decide +kernel
lemma p2047_25 : SubRefute (pF 2047) 0xfbef8003e 9 13 := pS (pF 2047) p2047_25_s (bC p2047_24 (bC p2047_23 (bC p2047_22 (bC p2047_21 (bC p2047_20 (bC p2047_18 (bC p2047_17 (bC p2047_13 (bC p2047_8 (bC p2047_3 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_25_sub (aCS p2047_25_rt0 (aCS p2047_25_rt1 (aCS p2047_25_rt2 (aCS p2047_25_rt3 (aCS p2047_25_rt4 (aNL p2047_25_fr)))))))))
lemma p2047_26 : SubRefute (pF 2047) 0x16596000 5 13 := uN 2047 0x16596000 0x2504000 0x14092000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_27 : SubRefute (pF 2047) 0x36db6000 5 13 := uN 2047 0x36db6000 0x2504000 0x348b2000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_28 : SubRefute (pF 2047) 0x36036036 6 13 := uN 2047 0x36036036 0x2004016 0x34032020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_29 : SubRefute (pF 2047) 0x16596016 6 13 := uN 2047 0x16596016 0x2504016 0x14092000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_30 : SubRefute (pF 2047) 0x36db6036 7 13 := uN 2047 0x36db6036 0x2504016 0x348b2020 0x7fffffffffffffff 0x20820820 0x21861820 7 [(0x16596016,7),(0x36036036,7),(0x36db6000,6),(0x16596000,6),(0x36d80036,6)] (bC p2047_29 (bC p2047_28 (bC p2047_27 (bC p2047_26 (bC p2047_9 bN))))) (by decide +kernel)
lemma p2047_31 : SubRefute (pF 2047) 0x2e02e02e 6 13 := uN 2047 0x2e02e02e 0x200400e 0x2c02a020 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_32 : SubRefute (pF 2047) 0x3e03e03e 7 13 := uN 2047 0x3e03e03e 0x200401e 0x3c03a020 0x3fffffffffffff 0x820 0x820 7 [(0x36036036,7),(0x2e02e02e,7)] (bC p2047_28 (bC p2047_31 bN)) (by decide +kernel)
lemma p2047_33 : SubRefute (pF 2047) 0x3ef8003e 7 13 := tP (pF 2047) (pF 2047) 0x3ef8003e 7 7 (by decide +kernel) (by decide +kernel) p2047_18
lemma p2047_34 : SubRefute (pF 2047) 0x36db6036 7 13 := tP (pF 2047) (pF 2047) 0x36db6036 7 7 (by decide +kernel) (by decide +kernel) p2047_30
lemma p2047_35 : SubRefute (pF 2047) 0x3e03e03e 7 13 := tP (pF 2047) (pF 2047) 0x3e03e03e 7 7 (by decide +kernel) (by decide +kernel) p2047_32
lemma p2047_36 : SubRefute (pF 2047) 0x3ef8003e 7 13 := tP (pF 2047) (pF 2047) 0x3ef8003e 7 7 (by decide +kernel) (by decide +kernel) p2047_18
lemma p2047_37 : SubRefute (pF 2047) 0x36db6036 7 13 := tP (pF 2047) (pF 2047) 0x36db6036 7 7 (by decide +kernel) (by decide +kernel) p2047_30
lemma p2047_38 : SubRefute (pF 2047) 0x3e03e03e 7 13 := tP (pF 2047) (pF 2047) 0x3e03e03e 7 7 (by decide +kernel) (by decide +kernel) p2047_32
lemma p2047_39 : SubRefute (pF 2047) 0x36db6036 7 13 := tP (pF 2047) (pF 2047) 0x36db6036 7 7 (by decide +kernel) (by decide +kernel) p2047_30
def p2047_40_w0 : W := ⟨0x3e,0xffffffffffff,0x1001001001001001001001,0xffeffeffeffe,0x1001001001ffeffeffeffe,0x0,0x0,0x0⟩
def p2047_40_w1 : W := ⟨0x3e000,0xfff000000000000,0x1e01e01e01e01e01e01e01e,0xfe1000000000000,0x1e01e01efe101e01e01e01e,0x40001000040,0x0,0x40001000040⟩
def p2047_40_w2 : W := ⟨0xf80000,0xffffff000000000000000,0xe00e00e00e00e00e00e00e0,0xf1ff1f000000000000000,0xe0f1ff1f0e00e00e00e00e0,0x1000040001000,0x0,0x1000040001000⟩
def p2047_40_w3 : W := ⟨0x3e000000,0xfff000000000000000000000,0xf00f00f00f00f00f00f00f00,0xff000000000000000000000,0xfff00f00f00f00f00f00f00,0x0,0x0,0x0⟩
def p2047_40_w4 : W := ⟨0x2082002,0xfff000000000000000000fff,0x22022022022022022022022,0xfdd000000000000000000fdd,0xfdd022022022022022022fdd,0x0,0x0,0x0⟩
def p2047_40_w5 : W := ⟨0x4104004,0xffffff000000fff000,0x100100100100100100100100,0xeffeff000000eff000,0x100100effeff100100eff100,0x0,0x0,0x0⟩
def p2047_40_w6 : W := ⟨0x8208008,0xfff000000,0x244244244244244244244244,0xdbb000000,0x244244244244244dbb244244,0x40001000040001,0x0,0x40001000040001⟩
def p2047_40_w7 : W := ⟨0x10410010,0xfff000000fff000000000,0x408408408408408408408408,0xbf7000000bf7000000000,0x408bf7408408bf7408408408,0x0,0x0,0x0⟩
def p2047_40_iw : List W := [p2047_40_w0,p2047_40_w1,p2047_40_w2,p2047_40_w3,p2047_40_w4,p2047_40_w5,p2047_40_w6,p2047_40_w7]
lemma p2047_40_s : cN (pF 2047) 0x3efbe03e 0x250401e 0x3caba020 0xffffffffffffffffffffffff 0x820820820820820 0x861861861861861 9 [(0x36db6036,8),(0x3ef8003e,8),(0x3e03e03e,8),(0x36db6036,8),(0x3ef8003e,8),(0x3e03e03e,8),(0x36db6036,8),(0x3ef8003e,8),(0x3e03e03e,8),(0x36db6036,8)] p2047_40_iw = true := by decide +kernel
def p2047_40_r : List St := (((p2047_40_iw).sublists.filter (oR 0xffffffffffffffffffffffff 0x820820820820820 0x861861861861861 9)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_40_fr : St → Bool := fun s => !nF 0x3efbe03e 0x250401e 0x3caba020 0xffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_40_st0 : St := ⟨0,0x820820820820820,[p2047_40_w0,p2047_40_w1,p2047_40_w2,p2047_40_w4,p2047_40_w5,p2047_40_w6,p2047_40_w7]⟩
def p2047_40_st1 : St := ⟨0,0x821820860821820,[p2047_40_w0,p2047_40_w1,p2047_40_w3,p2047_40_w4,p2047_40_w5,p2047_40_w6,p2047_40_w7]⟩
def p2047_40_st2 : St := ⟨0,0x820860821820860,[p2047_40_w0,p2047_40_w2,p2047_40_w3,p2047_40_w4,p2047_40_w5,p2047_40_w6,p2047_40_w7]⟩
def p2047_40_st3 : St := ⟨0,0x820820820820820,[p2047_40_w1,p2047_40_w2,p2047_40_w3,p2047_40_w4,p2047_40_w5,p2047_40_w6,p2047_40_w7]⟩
def p2047_40_st4 : St := ⟨0,0x820820820820820,[p2047_40_w0,p2047_40_w1,p2047_40_w2,p2047_40_w3,p2047_40_w4,p2047_40_w5,p2047_40_w6,p2047_40_w7]⟩
def p2047_40_rl : List St := [p2047_40_st0,p2047_40_st1,p2047_40_st2,p2047_40_st3,p2047_40_st4]
lemma p2047_40_sub : (p2047_40_r).all (fun s => (p2047_40_rl).contains s) = true := by decide +kernel
def p2047_40_fb : St → Bool := fun s => !nF 0x3efbe03e 0x250401e 0x3caba020 0xffffffffffffffffffffffff 0x820820820820820 8 13 s.ls s.pz s.ws
def p2047_40_fu : St → Bool := fun s => !nF 0x3efbe03e 0x250401e 0x3caba020 0xffffffffffffffffffffffff 0x820820820820820 8 12 s.ls s.pz s.ws
lemma p2047_40_rt0 : ([p2047_40_st0]).all p2047_40_fr = true := by decide +kernel
lemma p2047_40_rt1 : ([p2047_40_st1]).all p2047_40_fr = true := by decide +kernel
lemma p2047_40_rg2 : ([p2047_40_st2]).all (fun s => !isGoalW 0x250401e s.ws) = true := by decide +kernel
def p2047_40_lb2 : List St := ([p2047_40_st2]).flatMap (kidsLB 0x3efbe03e 0xffffffffffffffffffffffff 0x820820820820820 8)
def p2047_40_lu2 : List St := ([p2047_40_st2]).flatMap (kidsLU 0x3efbe03e 0xffffffffffffffffffffffff 0x820820820820820 8)
lemma p2047_40_b2_0 : ((p2047_40_lb2).take 15).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_b2_1 : ((p2047_40_lb2).drop 15).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_u2_0 : (p2047_40_lu2).all p2047_40_fu = true := by decide +kernel
lemma p2047_40_rt2 : ([p2047_40_st2]).all p2047_40_fr = true := eR2 0x3efbe03e 0x250401e 0x3caba020 0xffffffffffffffffffffffff 0x820820820820820 6 8 9 13 12 p2047_40_fr p2047_40_fb p2047_40_fu [p2047_40_st2] p2047_40_lb2 p2047_40_lu2 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_40_rg2 (aF1 (p2047_40_lb2) p2047_40_fb 15 p2047_40_b2_0 p2047_40_b2_1) p2047_40_u2_0
lemma p2047_40_rt3 : ([p2047_40_st3]).all p2047_40_fr = true := by decide +kernel
lemma p2047_40_rg4 : ([p2047_40_st4]).all (fun s => !isGoalW 0x250401e s.ws) = true := by decide +kernel
def p2047_40_lb4 : List St := ([p2047_40_st4]).flatMap (kidsLB 0x3efbe03e 0xffffffffffffffffffffffff 0x820820820820820 8)
def p2047_40_lu4 : List St := ([p2047_40_st4]).flatMap (kidsLU 0x3efbe03e 0xffffffffffffffffffffffff 0x820820820820820 8)
lemma p2047_40_b4_0 : ((p2047_40_lb4).take 11).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_b4_1 : (((p2047_40_lb4).drop 11).take 11).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_b4_2 : (((p2047_40_lb4).drop 22).take 11).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_b4_3 : (((p2047_40_lb4).drop 33).take 11).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_b4_4 : ((p2047_40_lb4).drop 44).all p2047_40_fb = true := by decide +kernel
lemma p2047_40_u4_0 : ((p2047_40_lu4).take 4).all p2047_40_fu = true := by decide +kernel
lemma p2047_40_u4_1 : (((p2047_40_lu4).drop 4).take 4).all p2047_40_fu = true := by decide +kernel
lemma p2047_40_u4_2 : ((p2047_40_lu4).drop 8).all p2047_40_fu = true := by decide +kernel
lemma p2047_40_rt4 : ([p2047_40_st4]).all p2047_40_fr = true := eR2 0x3efbe03e 0x250401e 0x3caba020 0xffffffffffffffffffffffff 0x820820820820820 6 8 9 13 12 p2047_40_fr p2047_40_fb p2047_40_fu [p2047_40_st4] p2047_40_lb4 p2047_40_lu4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_40_rg4 (aF1 (p2047_40_lb4) p2047_40_fb 11 p2047_40_b4_0 (aN2 (p2047_40_lb4) p2047_40_fb 11 11 22 rfl p2047_40_b4_1 (aN2 (p2047_40_lb4) p2047_40_fb 22 11 33 rfl p2047_40_b4_2 (aN2 (p2047_40_lb4) p2047_40_fb 33 11 44 rfl p2047_40_b4_3 p2047_40_b4_4)))) (aF1 (p2047_40_lu4) p2047_40_fu 4 p2047_40_u4_0 (aN2 (p2047_40_lu4) p2047_40_fu 4 4 8 rfl p2047_40_u4_1 p2047_40_u4_2))
lemma p2047_40 : SubRefute (pF 2047) 0x3efbe03e 9 13 := pS (pF 2047) p2047_40_s (bC p2047_39 (bC p2047_18 (bC p2047_38 (bC p2047_37 (bC p2047_36 (bC p2047_35 (bC p2047_34 (bC p2047_33 (bC p2047_32 (bC p2047_30 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_40_sub (aCS p2047_40_rt0 (aCS p2047_40_rt1 (aCS p2047_40_rt2 (aCS p2047_40_rt3 (aCS p2047_40_rt4 (aNL p2047_40_fr)))))))))
lemma p2047_41 : SubRefute (pF 2047) 0x38e00e000 5 13 := uN 2047 0x38e00e000 0x302004000 0x8c00a000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_42 : SubRefute (pF 2047) 0xbae02e000 5 13 := uN 2047 0xbae02e000 0x302004000 0x8ac02a000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_43 : SubRefute (pF 2047) 0x38e00e00e 6 13 := uN 2047 0x38e00e00e 0x30200400e 0x8c00a000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_44 : SubRefute (pF 2047) 0xbae02e02e 7 13 := uN 2047 0xbae02e02e 0x30200400e 0x8ac02a020 0x7fffffffffffffff 0x20820820 0x21861820 7 [(0x38e00e00e,7),(0x2e02e02e,7),(0xbae02e000,6),(0x38e00e000,6),(0xbae00002e,6)] (bC p2047_43 (bC p2047_31 (bC p2047_42 (bC p2047_41 (bC p2047_0 bN))))) (by decide +kernel)
lemma p2047_45 : SubRefute (pF 2047) 0xfbe00003e 7 13 := tP (pF 2047) (pF 2047) 0xfbe00003e 7 7 (by decide +kernel) (by decide +kernel) p2047_3
lemma p2047_46 : SubRefute (pF 2047) 0xbae02e02e 7 13 := tP (pF 2047) (pF 2047) 0xbae02e02e 7 7 (by decide +kernel) (by decide +kernel) p2047_44
lemma p2047_47 : SubRefute (pF 2047) 0xbae02e02e 7 13 := tP (pF 2047) (pF 2047) 0xbae02e02e 7 7 (by decide +kernel) (by decide +kernel) p2047_44
lemma p2047_48 : SubRefute (pF 2047) 0xbae02e02e 7 13 := tP (pF 2047) (pF 2047) 0xbae02e02e 7 7 (by decide +kernel) (by decide +kernel) p2047_44
def p2047_49_w0 : W := ⟨0x3e,0xffffffffffff,0x1001001001001001001001,0xffeffeffeffe,0x1001001001ffeffeffeffe,0x0,0x0,0x0⟩
def p2047_49_w1 : W := ⟨0x3e000,0xfff000000000000,0x1e01e01e01e01e01e01e01e,0xfe1000000000000,0x1e01e01efe101e01e01e01e,0x40001000040,0x0,0x40001000040⟩
def p2047_49_w2 : W := ⟨0x3e000000,0xfff000000000000000,0x1e01e01e01e01e01e01e01e0,0xe1f000000000000000,0x1e01e0e1f1e01e01e01e01e0,0x0,0x0,0x0⟩
def p2047_49_w3 : W := ⟨0xf80000000,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0x1000040001000,0x0,0x1000040001000⟩
def p2047_49_w4 : W := ⟨0x82002002,0xfff000000000000fff,0x202202202202202202202202,0xdfd000000000000dfd,0x202202dfd202202202202dfd,0x0,0x0,0x0⟩
def p2047_49_w5 : W := ⟨0x104004004,0xfff000fff000000fff000,0x20020020020020020020020,0xfdf000fdf000000fdf000,0x20fdf020fdf020020fdf020,0x0,0x0,0x0⟩
def p2047_49_w6 : W := ⟨0x208008008,0xfff000000000000fff000000,0x44044044044044044044044,0xfbb000000000000fbb000000,0xfbb044044044044fbb044044,0x0,0x0,0x0⟩
def p2047_49_w7 : W := ⟨0x410010010,0xfff000000000,0x488488488488488488488488,0xb77000000000,0x488488488488b77488488488,0x40001000040001,0x0,0x40001000040001⟩
def p2047_49_iw : List W := [p2047_49_w0,p2047_49_w1,p2047_49_w2,p2047_49_w3,p2047_49_w4,p2047_49_w5,p2047_49_w6,p2047_49_w7]
lemma p2047_49_s : cN (pF 2047) 0xfbe03e03e 0x30200401e 0xcbc03a020 0xffffffffffffffffffffffff 0x820820820820820 0x861861861861861 9 [(0xbae02e02e,8),(0xfbe00003e,8),(0x3e03e03e,8),(0xbae02e02e,8),(0xfbe00003e,8),(0x3e03e03e,8),(0xbae02e02e,8),(0xfbe00003e,8),(0x3e03e03e,8),(0xbae02e02e,8)] p2047_49_iw = true := by decide +kernel
def p2047_49_r : List St := (((p2047_49_iw).sublists.filter (oR 0xffffffffffffffffffffffff 0x820820820820820 0x861861861861861 9)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_49_fr : St → Bool := fun s => !nF 0xfbe03e03e 0x30200401e 0xcbc03a020 0xffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_49_st0 : St := ⟨0,0x821820860821820,[p2047_49_w0,p2047_49_w1,p2047_49_w2,p2047_49_w4,p2047_49_w5,p2047_49_w6,p2047_49_w7]⟩
def p2047_49_st1 : St := ⟨0,0x820820820820820,[p2047_49_w0,p2047_49_w1,p2047_49_w3,p2047_49_w4,p2047_49_w5,p2047_49_w6,p2047_49_w7]⟩
def p2047_49_st2 : St := ⟨0,0x820860821820860,[p2047_49_w0,p2047_49_w2,p2047_49_w3,p2047_49_w4,p2047_49_w5,p2047_49_w6,p2047_49_w7]⟩
def p2047_49_st3 : St := ⟨0,0x820820820820820,[p2047_49_w1,p2047_49_w2,p2047_49_w3,p2047_49_w4,p2047_49_w5,p2047_49_w6,p2047_49_w7]⟩
def p2047_49_st4 : St := ⟨0,0x820820820820820,[p2047_49_w0,p2047_49_w1,p2047_49_w2,p2047_49_w3,p2047_49_w4,p2047_49_w5,p2047_49_w6,p2047_49_w7]⟩
def p2047_49_rl : List St := [p2047_49_st0,p2047_49_st1,p2047_49_st2,p2047_49_st3,p2047_49_st4]
lemma p2047_49_sub : (p2047_49_r).all (fun s => (p2047_49_rl).contains s) = true := by decide +kernel
def p2047_49_fb : St → Bool := fun s => !nF 0xfbe03e03e 0x30200401e 0xcbc03a020 0xffffffffffffffffffffffff 0x820820820820820 8 13 s.ls s.pz s.ws
def p2047_49_fu : St → Bool := fun s => !nF 0xfbe03e03e 0x30200401e 0xcbc03a020 0xffffffffffffffffffffffff 0x820820820820820 8 12 s.ls s.pz s.ws
lemma p2047_49_rt0 : ([p2047_49_st0]).all p2047_49_fr = true := by decide +kernel
lemma p2047_49_rt1 : ([p2047_49_st1]).all p2047_49_fr = true := by decide +kernel
lemma p2047_49_rg2 : ([p2047_49_st2]).all (fun s => !isGoalW 0x30200401e s.ws) = true := by decide +kernel
def p2047_49_lb2 : List St := ([p2047_49_st2]).flatMap (kidsLB 0xfbe03e03e 0xffffffffffffffffffffffff 0x820820820820820 8)
def p2047_49_lu2 : List St := ([p2047_49_st2]).flatMap (kidsLU 0xfbe03e03e 0xffffffffffffffffffffffff 0x820820820820820 8)
lemma p2047_49_b2_0 : ((p2047_49_lb2).take 15).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_b2_1 : ((p2047_49_lb2).drop 15).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_u2_0 : (p2047_49_lu2).all p2047_49_fu = true := by decide +kernel
lemma p2047_49_rt2 : ([p2047_49_st2]).all p2047_49_fr = true := eR2 0xfbe03e03e 0x30200401e 0xcbc03a020 0xffffffffffffffffffffffff 0x820820820820820 6 8 9 13 12 p2047_49_fr p2047_49_fb p2047_49_fu [p2047_49_st2] p2047_49_lb2 p2047_49_lu2 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_49_rg2 (aF1 (p2047_49_lb2) p2047_49_fb 15 p2047_49_b2_0 p2047_49_b2_1) p2047_49_u2_0
lemma p2047_49_rt3 : ([p2047_49_st3]).all p2047_49_fr = true := by decide +kernel
lemma p2047_49_rg4 : ([p2047_49_st4]).all (fun s => !isGoalW 0x30200401e s.ws) = true := by decide +kernel
def p2047_49_lb4 : List St := ([p2047_49_st4]).flatMap (kidsLB 0xfbe03e03e 0xffffffffffffffffffffffff 0x820820820820820 8)
def p2047_49_lu4 : List St := ([p2047_49_st4]).flatMap (kidsLU 0xfbe03e03e 0xffffffffffffffffffffffff 0x820820820820820 8)
lemma p2047_49_b4_0 : ((p2047_49_lb4).take 11).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_b4_1 : (((p2047_49_lb4).drop 11).take 11).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_b4_2 : (((p2047_49_lb4).drop 22).take 11).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_b4_3 : (((p2047_49_lb4).drop 33).take 11).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_b4_4 : ((p2047_49_lb4).drop 44).all p2047_49_fb = true := by decide +kernel
lemma p2047_49_u4_0 : ((p2047_49_lu4).take 4).all p2047_49_fu = true := by decide +kernel
lemma p2047_49_u4_1 : (((p2047_49_lu4).drop 4).take 4).all p2047_49_fu = true := by decide +kernel
lemma p2047_49_u4_2 : ((p2047_49_lu4).drop 8).all p2047_49_fu = true := by decide +kernel
lemma p2047_49_rt4 : ([p2047_49_st4]).all p2047_49_fr = true := eR2 0xfbe03e03e 0x30200401e 0xcbc03a020 0xffffffffffffffffffffffff 0x820820820820820 6 8 9 13 12 p2047_49_fr p2047_49_fb p2047_49_fu [p2047_49_st4] p2047_49_lb4 p2047_49_lu4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_49_rg4 (aF1 (p2047_49_lb4) p2047_49_fb 11 p2047_49_b4_0 (aN2 (p2047_49_lb4) p2047_49_fb 11 11 22 rfl p2047_49_b4_1 (aN2 (p2047_49_lb4) p2047_49_fb 22 11 33 rfl p2047_49_b4_2 (aN2 (p2047_49_lb4) p2047_49_fb 33 11 44 rfl p2047_49_b4_3 p2047_49_b4_4)))) (aF1 (p2047_49_lu4) p2047_49_fu 4 p2047_49_u4_0 (aN2 (p2047_49_lu4) p2047_49_fu 4 4 8 rfl p2047_49_u4_1 p2047_49_u4_2))
lemma p2047_49 : SubRefute (pF 2047) 0xfbe03e03e 9 13 := pS (pF 2047) p2047_49_s (bC p2047_48 (bC p2047_21 (bC p2047_38 (bC p2047_47 (bC p2047_3 (bC p2047_35 (bC p2047_46 (bC p2047_45 (bC p2047_32 (bC p2047_44 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_49_sub (aCS p2047_49_rt0 (aCS p2047_49_rt1 (aCS p2047_49_rt2 (aCS p2047_49_rt3 (aCS p2047_49_rt4 (aNL p2047_49_fr)))))))))
lemma p2047_50 : SubRefute (pF 2047) 0xfbef8003e 9 13 := tP (pF 2047) (pF 2047) 0xfbef8003e 9 9 (by decide +kernel) (by decide +kernel) p2047_25
lemma p2047_51 : SubRefute (pF 2047) 0x3efbe03e 9 13 := tP (pF 2047) (pF 2047) 0x3efbe03e 9 9 (by decide +kernel) (by decide +kernel) p2047_40
lemma p2047_52 : SubRefute (pF 2047) 0xfbe03e03e 9 13 := tP (pF 2047) (pF 2047) 0xfbe03e03e 9 9 (by decide +kernel) (by decide +kernel) p2047_49
lemma p2047_53 : SubRefute (pF 2047) 0xfbef8003e 9 13 := tP (pF 2047) (pF 2047) 0xfbef8003e 9 9 (by decide +kernel) (by decide +kernel) p2047_25
lemma p2047_54 : SubRefute (pF 2047) 0x3efbe03e 9 13 := tP (pF 2047) (pF 2047) 0x3efbe03e 9 9 (by decide +kernel) (by decide +kernel) p2047_40
lemma p2047_55 : SubRefute (pF 2047) 0xfbe03e03e 9 13 := tP (pF 2047) (pF 2047) 0xfbe03e03e 9 9 (by decide +kernel) (by decide +kernel) p2047_49
lemma p2047_56 : SubRefute (pF 2047) 0xfbef8003e 9 13 := tP (pF 2047) (pF 2047) 0xfbef8003e 9 9 (by decide +kernel) (by decide +kernel) p2047_25
lemma p2047_57 : SubRefute (pF 2047) 0xfbefbe03e 10 13 := uN 2047 0xfbefbe03e 0x30250401e 0xcbcaba020 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x820820820820820 10 [(0xfbef8003e,10),(0xfbe03e03e,10),(0x3efbe03e,10),(0xfbef8003e,10),(0xfbe03e03e,10),(0x3efbe03e,10),(0xfbef8003e,10),(0xfbe03e03e,10),(0x3efbe03e,10),(0xfbef8003e,10)] (bC p2047_56 (bC p2047_55 (bC p2047_54 (bC p2047_53 (bC p2047_52 (bC p2047_51 (bC p2047_50 (bC p2047_49 (bC p2047_40 (bC p2047_25 bN)))))))))) (by decide +kernel)
lemma p2047_58 : SubRefute (pF 2047) 0x7007007 5 13 := uN 2047 0x7007007 0x3005006 0x4002001 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_59 : SubRefute (pF 2047) 0xb00b00b 5 13 := uN 2047 0xb00b00b 0x300100a 0x800a001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_60 : SubRefute (pF 2047) 0xd00d00d 5 13 := uN 2047 0xd00d00d 0x100500c 0xc008001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_61 : SubRefute (pF 2047) 0xf00f00f 6 13 := tP (pF 4095) (pF 2047) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p2047_62 : SubRefute (pF 2047) 0x27027027 6 13 := uN 2047 0x27027027 0x3005006 0x24022021 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_63 : SubRefute (pF 2047) 0x2b02b02b 6 13 := uN 2047 0x2b02b02b 0x300100a 0x2802a021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_64 : SubRefute (pF 2047) 0x2d02d02d 6 13 := uN 2047 0x2d02d02d 0x100500c 0x2c028021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_65 : SubRefute (pF 2047) 0x2f02f02f 7 13 := uN 2047 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 0x861860820820 7 [(0x2e02e02e,7),(0x2d02d02d,7),(0x2b02b02b,7),(0x27027027,7),(0xf00f00f,7),(0xd00d00d,6),(0xb00b00b,6),(0x7007007,6)] (bC p2047_31 (bC p2047_64 (bC p2047_63 (bC p2047_62 (bC p2047_61 (bC p2047_60 (bC p2047_59 (bC p2047_58 bN)))))))) (by decide +kernel)
lemma p2047_66 : SubRefute (pF 2047) 0x13013013 5 13 := uN 2047 0x13013013 0x3001012 0x10012001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_67 : SubRefute (pF 2047) 0x15015015 5 13 := uN 2047 0x15015015 0x1005014 0x14010001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_68 : SubRefute (pF 2047) 0x17017017 6 13 := tP (pF 4087) (pF 2047) 0x17017017 6 6 (by decide +kernel) (by decide +kernel) p4087_1
lemma p2047_69 : SubRefute (pF 2047) 0x33033033 6 13 := uN 2047 0x33033033 0x3001012 0x30032021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_70 : SubRefute (pF 2047) 0x35035035 6 13 := uN 2047 0x35035035 0x1005014 0x34030021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_71 : SubRefute (pF 2047) 0x37037037 7 13 := uN 2047 0x37037037 0x3005016 0x34032021 0xffffffffffffff 0x820820820820 0x861860820820 7 [(0x36036036,7),(0x35035035,7),(0x33033033,7),(0x27027027,7),(0x17017017,7),(0x15015015,6),(0x13013013,6),(0x7007007,6)] (bC p2047_28 (bC p2047_70 (bC p2047_69 (bC p2047_62 (bC p2047_68 (bC p2047_67 (bC p2047_66 (bC p2047_58 bN)))))))) (by decide +kernel)
lemma p2047_72 : SubRefute (pF 2047) 0x1b01b01b 5 13 := uN 2047 0x1b01b01b 0x300101a 0x1801a001 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_73 : SubRefute (pF 2047) 0x3b03b03b 7 13 := uN 2047 0x3b03b03b 0x300101a 0x3803a021 0x3fffffffffffff 0x20820820 0x21861820 7 [(0x33033033,7),(0x2b02b02b,7),(0x1b01b01b,6),(0x13013013,6),(0xb00b00b,6)] (bC p2047_69 (bC p2047_63 (bC p2047_72 (bC p2047_66 (bC p2047_59 bN))))) (by decide +kernel)
lemma p2047_74 : SubRefute (pF 2047) 0x1d01d01d 5 13 := uN 2047 0x1d01d01d 0x100501c 0x1c018001 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_75 : SubRefute (pF 2047) 0x3d03d03d 7 13 := uN 2047 0x3d03d03d 0x100501c 0x3c038021 0x3fffffffffffff 0x20820820 0x21861820 7 [(0x35035035,7),(0x2d02d02d,7),(0x1d01d01d,6),(0x15015015,6),(0xd00d00d,6)] (bC p2047_70 (bC p2047_64 (bC p2047_74 (bC p2047_67 (bC p2047_60 bN))))) (by decide +kernel)
lemma p2047_76 : SubRefute (pF 2047) 0x2f02f02f 7 13 := tP (pF 2047) (pF 2047) 0x2f02f02f 7 7 (by decide +kernel) (by decide +kernel) p2047_65
lemma p2047_77 : SubRefute (pF 2047) 0x37037037 7 13 := tP (pF 2047) (pF 2047) 0x37037037 7 7 (by decide +kernel) (by decide +kernel) p2047_71
lemma p2047_78 : SubRefute (pF 2047) 0x3b03b03b 7 13 := tP (pF 2047) (pF 2047) 0x3b03b03b 7 7 (by decide +kernel) (by decide +kernel) p2047_73
lemma p2047_79 : SubRefute (pF 2047) 0x3d03d03d 7 13 := tP (pF 2047) (pF 2047) 0x3d03d03d 7 7 (by decide +kernel) (by decide +kernel) p2047_75
lemma p2047_80 : SubRefute (pF 2047) 0x3f03f03f 8 13 := uN 2047 0x3f03f03f 0x300501e 0x3c03a021 0xffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x3e03e03e,8),(0x3d03d03d,8),(0x3b03b03b,8),(0x37037037,8),(0x2f02f02f,8),(0x3e03e03e,8),(0x3d03d03d,8),(0x3b03b03b,8),(0x37037037,8),(0x2f02f02f,8)] (bC p2047_38 (bC p2047_79 (bC p2047_78 (bC p2047_77 (bC p2047_76 (bC p2047_35 (bC p2047_75 (bC p2047_73 (bC p2047_71 (bC p2047_65 bN)))))))))) (by decide +kernel)
lemma p2047_81 : SubRefute (pF 2047) 0x134c0013 5 13 := uN 2047 0x134c0013 0x3400012 0x100c0001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_82 : SubRefute (pF 2047) 0x19640019 5 13 := uN 2047 0x19640019 0x1400018 0x18240001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_83 : SubRefute (pF 2047) 0x39e40039 5 13 := uN 2047 0x39e40039 0x1400018 0x38a40021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_84 : SubRefute (pF 2047) 0x1b6c001b 6 13 := uN 2047 0x1b6c001b 0x340001a 0x182c0001 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_85 : SubRefute (pF 2047) 0x33cc0033 6 13 := uN 2047 0x33cc0033 0x3400012 0x308c0021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_86 : SubRefute (pF 2047) 0x3bec003b 7 13 := uN 2047 0x3bec003b 0x340001a 0x38ac0021 0x3fffffffffffff 0x820820820 0x861860820 7 [(0x3ae8003a,7),(0x33cc0033,7),(0x1b6c001b,7),(0x39e40039,6),(0x19640019,6),(0x134c0013,6)] (bC p2047_15 (bC p2047_85 (bC p2047_84 (bC p2047_83 (bC p2047_82 (bC p2047_81 bN)))))) (by decide +kernel)
lemma p2047_87 : SubRefute (pF 2047) 0x71c0007 5 13 := uN 2047 0x71c0007 0x3100006 0x40c0001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_88 : SubRefute (pF 2047) 0xd34000d 5 13 := uN 2047 0xd34000d 0x110000c 0xc240001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_89 : SubRefute (pF 2047) 0x2db4002d 5 13 := uN 2047 0x2db4002d 0x110000c 0x2ca40021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_90 : SubRefute (pF 2047) 0xf3c000f 6 13 := uN 2047 0xf3c000f 0x310000e 0xc2c0001 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_91 : SubRefute (pF 2047) 0x279c0027 6 13 := uN 2047 0x279c0027 0x3100006 0x248c0021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_92 : SubRefute (pF 2047) 0x2fbc002f 7 13 := uN 2047 0x2fbc002f 0x310000e 0x2cac0021 0x3fffffffffffff 0x820820820 0x861860820 7 [(0x2eb8002e,7),(0x279c0027,7),(0xf3c000f,7),(0x2db4002d,6),(0xd34000d,6),(0x71c0007,6)] (bC p2047_6 (bC p2047_91 (bC p2047_90 (bC p2047_89 (bC p2047_88 (bC p2047_87 bN)))))) (by decide +kernel)
lemma p2047_93 : SubRefute (pF 2047) 0x175c0017 6 13 := uN 2047 0x175c0017 0x3500016 0x140c0001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_94 : SubRefute (pF 2047) 0x37dc0037 7 13 := uN 2047 0x37dc0037 0x3500016 0x348c0021 0xffffffffffffff 0x820820820 0x861860820 7 [(0x33cc0033,7),(0x279c0027,7),(0x175c0017,7),(0x36d80036,6),(0x134c0013,6),(0x71c0007,6)] (bC p2047_85 (bC p2047_91 (bC p2047_93 (bC p2047_9 (bC p2047_81 (bC p2047_87 bN)))))) (by decide +kernel)
lemma p2047_95 : SubRefute (pF 2047) 0x3bec003b 7 13 := tP (pF 2047) (pF 2047) 0x3bec003b 7 7 (by decide +kernel) (by decide +kernel) p2047_86
lemma p2047_96 : SubRefute (pF 2047) 0x2fbc002f 7 13 := tP (pF 2047) (pF 2047) 0x2fbc002f 7 7 (by decide +kernel) (by decide +kernel) p2047_92
lemma p2047_97 : SubRefute (pF 2047) 0x37dc0037 7 13 := tP (pF 2047) (pF 2047) 0x37dc0037 7 7 (by decide +kernel) (by decide +kernel) p2047_94
lemma p2047_98 : SubRefute (pF 2047) 0x3bec003b 7 13 := tP (pF 2047) (pF 2047) 0x3bec003b 7 7 (by decide +kernel) (by decide +kernel) p2047_86
lemma p2047_99 : SubRefute (pF 2047) 0x3ffc003f 8 13 := uN 2047 0x3ffc003f 0x350001e 0x3cac0021 0xffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x3ef8003e,8),(0x3bec003b,8),(0x37dc0037,8),(0x2fbc002f,8),(0x3ef8003e,8),(0x3bec003b,8),(0x37dc0037,8),(0x2fbc002f,8),(0x3ef8003e,8),(0x3bec003b,8)] (bC p2047_18 (bC p2047_98 (bC p2047_97 (bC p2047_96 (bC p2047_36 (bC p2047_95 (bC p2047_94 (bC p2047_92 (bC p2047_33 (bC p2047_86 bN)))))))))) (by decide +kernel)
lemma p2047_100 : SubRefute (pF 2047) 0x71c7000 5 13 := uN 2047 0x71c7000 0x3105000 0x40c2000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_101 : SubRefute (pF 2047) 0x279e7000 6 13 := uN 2047 0x279e7000 0x3105000 0x248e2000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_102 : SubRefute (pF 2047) 0x71c7007 6 13 := uN 2047 0x71c7007 0x3105006 0x40c2001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_103 : SubRefute (pF 2047) 0x279e7027 7 13 := uN 2047 0x279e7027 0x3105006 0x248e2021 0x7fffffffffffffff 0x20820820820 0x21861820820 7 [(0x71c7007,7),(0x279e7000,7),(0x279c0027,7),(0x27027027,7),(0x71c7000,6),(0x71c0007,6),(0x7007007,6)] (bC p2047_102 (bC p2047_101 (bC p2047_91 (bC p2047_62 (bC p2047_100 (bC p2047_87 (bC p2047_58 bN))))))) (by decide +kernel)
lemma p2047_104 : SubRefute (pF 2047) 0x2f02f02f 7 13 := tP (pF 2047) (pF 2047) 0x2f02f02f 7 7 (by decide +kernel) (by decide +kernel) p2047_65
lemma p2047_105 : SubRefute (pF 2047) 0x2fbc002f 7 13 := tP (pF 2047) (pF 2047) 0x2fbc002f 7 7 (by decide +kernel) (by decide +kernel) p2047_92
lemma p2047_106 : SubRefute (pF 2047) 0x279e7027 7 13 := tP (pF 2047) (pF 2047) 0x279e7027 7 7 (by decide +kernel) (by decide +kernel) p2047_103
lemma p2047_107 : SubRefute (pF 2047) 0x279e7027 7 13 := tP (pF 2047) (pF 2047) 0x279e7027 7 7 (by decide +kernel) (by decide +kernel) p2047_103
lemma p2047_108 : SubRefute (pF 2047) 0x279e7027 7 13 := tP (pF 2047) (pF 2047) 0x279e7027 7 7 (by decide +kernel) (by decide +kernel) p2047_103
lemma p2047_109 : SubRefute (pF 2047) 0x2fbef02f 8 13 := uN 2047 0x2fbef02f 0x310500e 0x2caea021 0xffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x279e7027,8),(0x2fbc002f,8),(0x2f02f02f,8),(0x279e7027,8),(0x2fbc002f,8),(0x2f02f02f,8),(0x279e7027,8),(0x2fbc002f,8),(0x2f02f02f,8),(0x279e7027,8)] (bC p2047_108 (bC p2047_96 (bC p2047_76 (bC p2047_107 (bC p2047_92 (bC p2047_65 (bC p2047_106 (bC p2047_105 (bC p2047_104 (bC p2047_103 bN)))))))))) (by decide +kernel)
lemma p2047_110 : SubRefute (pF 2047) 0x4d3013 5 13 := uN 2047 0x4d3013 0x401012 0xd2001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_111 : SubRefute (pF 2047) 0xcf3033 5 13 := uN 2047 0xcf3033 0x401012 0x8f2021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_112 : SubRefute (pF 2047) 0x134d3000 5 13 := uN 2047 0x134d3000 0x3401000 0x100d2000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_113 : SubRefute (pF 2047) 0x33cf3000 5 13 := uN 2047 0x33cf3000 0x3401000 0x308f2000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_114 : SubRefute (pF 2047) 0x134d3013 7 13 := uN 2047 0x134d3013 0x3401012 0x100d2001 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2047_115 : SubRefute (pF 2047) 0x33cf3033 7 13 := uN 2047 0x33cf3033 0x3401012 0x308f2021 0xfffffffffffffff 0x20820820820820 0x2186186186081f 7 [(0x134d3013,8),(0x33cc0033,7),(0x33033033,7),(0x33cf3000,6),(0x134d3000,6),(0x134c0013,6),(0x13013013,6),(0xcf3033,6),(0x4d3013,6)] (bC p2047_114 (bC p2047_85 (bC p2047_69 (bC p2047_113 (bC p2047_112 (bC p2047_81 (bC p2047_66 (bC p2047_111 (bC p2047_110 bN))))))))) (by decide +kernel)
lemma p2047_116 : SubRefute (pF 2047) 0x15555000 5 13 := uN 2047 0x15555000 0x1505000 0x14050000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_117 : SubRefute (pF 2047) 0x35d75000 6 13 := uN 2047 0x35d75000 0x1505000 0x34870000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_118 : SubRefute (pF 2047) 0x15555015 6 13 := uN 2047 0x15555015 0x1505014 0x14050001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_119 : SubRefute (pF 2047) 0x35d75035 7 13 := uN 2047 0x35d75035 0x1505014 0x34870021 0x7fffffffffffffff 0x20820820 0x21860820 7 [(0x15555015,7),(0x35d75000,7),(0x35035035,7),(0x15555000,6),(0x15015015,6)] (bC p2047_118 (bC p2047_117 (bC p2047_70 (bC p2047_116 (bC p2047_67 bN))))) (by decide +kernel)
lemma p2047_120 : SubRefute (pF 2047) 0x175d7000 7 13 := uN 2047 0x175d7000 0x3505000 0x140d2000 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2047_121 : SubRefute (pF 2047) 0x37df7000 7 13 := uN 2047 0x37df7000 0x3505000 0x348f2000 0x3fffffffffffff 0x20820820820820 0x2186186186081f 7 [(0x175d7000,8),(0x35d75000,7),(0x279e7000,7),(0x36db6000,6),(0x33cf3000,6),(0x16596000,6),(0x15555000,6),(0x134d3000,6),(0x71c7000,6)] (bC p2047_120 (bC p2047_117 (bC p2047_101 (bC p2047_27 (bC p2047_113 (bC p2047_26 (bC p2047_116 (bC p2047_112 (bC p2047_100 bN))))))))) (by decide +kernel)
lemma p2047_122 : SubRefute (pF 2047) 0x33cf3033 7 13 := tP (pF 2047) (pF 2047) 0x33cf3033 7 7 (by decide +kernel) (by decide +kernel) p2047_115
lemma p2047_123 : SubRefute (pF 2047) 0x35d75035 7 13 := tP (pF 2047) (pF 2047) 0x35d75035 7 7 (by decide +kernel) (by decide +kernel) p2047_119
lemma p2047_124 : SubRefute (pF 2047) 0x37df7037 8 13 := uN 2047 0x37df7037 0x3505016 0x348f2021 0x7ffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x36db6036,8),(0x35d75035,8),(0x33cf3033,8),(0x279e7027,8),(0x37df7000,8),(0x37dc0037,8),(0x37037037,8),(0x36db6036,8),(0x35d75035,8),(0x33cf3033,8)] (bC p2047_39 (bC p2047_123 (bC p2047_122 (bC p2047_108 (bC p2047_121 (bC p2047_97 (bC p2047_77 (bC p2047_37 (bC p2047_119 (bC p2047_115 bN)))))))))) (by decide +kernel)
lemma p2047_125 : SubRefute (pF 2047) 0x33cf3033 7 13 := tP (pF 2047) (pF 2047) 0x33cf3033 7 7 (by decide +kernel) (by decide +kernel) p2047_115
lemma p2047_126 : SubRefute (pF 2047) 0x3b03b03b 7 13 := tP (pF 2047) (pF 2047) 0x3b03b03b 7 7 (by decide +kernel) (by decide +kernel) p2047_73
lemma p2047_127 : SubRefute (pF 2047) 0x33cf3033 7 13 := tP (pF 2047) (pF 2047) 0x33cf3033 7 7 (by decide +kernel) (by decide +kernel) p2047_115
lemma p2047_128 : SubRefute (pF 2047) 0x3befb03b 8 13 := uN 2047 0x3befb03b 0x340101a 0x38afa021 0x7ffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x33cf3033,8),(0x3bec003b,8),(0x3b03b03b,8),(0x33cf3033,8),(0x3bec003b,8),(0x3b03b03b,8),(0x33cf3033,8),(0x3bec003b,8),(0x3b03b03b,8),(0x33cf3033,8)] (bC p2047_122 (bC p2047_98 (bC p2047_78 (bC p2047_115 (bC p2047_95 (bC p2047_73 (bC p2047_127 (bC p2047_86 (bC p2047_126 (bC p2047_125 bN)))))))))) (by decide +kernel)
lemma p2047_129 : SubRefute (pF 2047) 0x3d03d03d 7 13 := tP (pF 2047) (pF 2047) 0x3d03d03d 7 7 (by decide +kernel) (by decide +kernel) p2047_75
lemma p2047_130 : SubRefute (pF 2047) 0x35d75035 7 13 := tP (pF 2047) (pF 2047) 0x35d75035 7 7 (by decide +kernel) (by decide +kernel) p2047_119
lemma p2047_131 : SubRefute (pF 2047) 0x3d03d03d 7 13 := tP (pF 2047) (pF 2047) 0x3d03d03d 7 7 (by decide +kernel) (by decide +kernel) p2047_75
lemma p2047_132 : SubRefute (pF 2047) 0x35d75035 7 13 := tP (pF 2047) (pF 2047) 0x35d75035 7 7 (by decide +kernel) (by decide +kernel) p2047_119
lemma p2047_133 : SubRefute (pF 2047) 0x3d03d03d 7 13 := tP (pF 2047) (pF 2047) 0x3d03d03d 7 7 (by decide +kernel) (by decide +kernel) p2047_75
lemma p2047_134 : SubRefute (pF 2047) 0x35d75035 7 13 := tP (pF 2047) (pF 2047) 0x35d75035 7 7 (by decide +kernel) (by decide +kernel) p2047_119
lemma p2047_135 : SubRefute (pF 2047) 0x3df7d03d 8 13 := uN 2047 0x3df7d03d 0x150501c 0x3ca78021 0xffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x35d75035,8),(0x3d03d03d,8),(0x35d75035,8),(0x3d03d03d,8),(0x35d75035,8),(0x3d03d03d,8),(0x35d75035,8),(0x3d03d03d,8),(0x35d75035,8),(0x3d03d03d,8)] (bC p2047_123 (bC p2047_79 (bC p2047_119 (bC p2047_75 (bC p2047_134 (bC p2047_133 (bC p2047_132 (bC p2047_131 (bC p2047_130 (bC p2047_129 bN)))))))))) (by decide +kernel)
lemma p2047_136 : SubRefute (pF 2047) 0x3efbe03e 9 13 := tP (pF 2047) (pF 2047) 0x3efbe03e 9 9 (by decide +kernel) (by decide +kernel) p2047_40
lemma p2047_137 : SubRefute (pF 2047) 0x3ffff03f 10 13 := uN 2047 0x3ffff03f 0x350501e 0x3cafa021 0xfffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861820820 10 [(0x3efbe03e,10),(0x3efbe03e,10),(0x3efbe03e,10),(0x3efbe03e,10),(0x3df7d03d,9),(0x3befb03b,9),(0x37df7037,9),(0x2fbef02f,9),(0x3ffc003f,9),(0x3f03f03f,9)] (bC p2047_54 (bC p2047_51 (bC p2047_40 (bC p2047_136 (bC p2047_135 (bC p2047_128 (bC p2047_124 (bC p2047_109 (bC p2047_99 (bC p2047_80 bN)))))))))) (by decide +kernel)
lemma p2047_138 : SubRefute (pF 2047) 0x2cb00000b 5 13 := uN 2047 0x2cb00000b 0x20300000a 0xc8000001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_139 : SubRefute (pF 2047) 0x659000019 5 13 := uN 2047 0x659000019 0x201000018 0x458000001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_140 : SubRefute (pF 2047) 0xe79000039 5 13 := uN 2047 0xe79000039 0x201000018 0xc78000021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_141 : SubRefute (pF 2047) 0x6db00001b 6 13 := uN 2047 0x6db00001b 0x20300001a 0x4d8000001 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_142 : SubRefute (pF 2047) 0xaeb00002b 6 13 := uN 2047 0xaeb00002b 0x20300000a 0x8e8000021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_143 : SubRefute (pF 2047) 0xefb00003b 7 13 := uN 2047 0xefb00003b 0x20300001a 0xcf8000021 0x3fffffffffffff 0x820820820 0x861860820 7 [(0xeba00003a,7),(0xaeb00002b,7),(0x6db00001b,7),(0xe79000039,6),(0x659000019,6),(0x2cb00000b,6)] (bC p2047_2 (bC p2047_142 (bC p2047_141 (bC p2047_140 (bC p2047_139 (bC p2047_138 bN)))))) (by decide +kernel)
lemma p2047_144 : SubRefute (pF 2047) 0x1c7000007 5 13 := uN 2047 0x1c7000007 0x103000006 0xc4000001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_145 : SubRefute (pF 2047) 0x3cf00000f 6 13 := uN 2047 0x3cf00000f 0x30300000e 0xcc000001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_146 : SubRefute (pF 2047) 0x9e7000027 6 13 := uN 2047 0x9e7000027 0x103000006 0x8e4000021 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_147 : SubRefute (pF 2047) 0xbef00002f 7 13 := uN 2047 0xbef00002f 0x30300000e 0x8ec000021 0xffffffffffffff 0x820820820 0x861860820 7 [(0xaeb00002b,7),(0x9e7000027,7),(0x3cf00000f,7),(0xbae00002e,6),(0x2cb00000b,6),(0x1c7000007,6)] (bC p2047_142 (bC p2047_146 (bC p2047_145 (bC p2047_0 (bC p2047_138 (bC p2047_144 bN)))))) (by decide +kernel)
lemma p2047_148 : SubRefute (pF 2047) 0x555000015 5 13 := uN 2047 0x555000015 0x101000014 0x454000001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_149 : SubRefute (pF 2047) 0xd75000035 5 13 := uN 2047 0xd75000035 0x101000014 0xc74000021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_150 : SubRefute (pF 2047) 0x5d7000017 6 13 := uN 2047 0x5d7000017 0x103000016 0x4d4000001 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_151 : SubRefute (pF 2047) 0xdf7000037 7 13 := uN 2047 0xdf7000037 0x103000016 0xcf4000021 0x3fffffffffffff 0x820820820 0x861860820 7 [(0xdb6000036,7),(0x9e7000027,7),(0x5d7000017,7),(0xd75000035,6),(0x555000015,6),(0x1c7000007,6)] (bC p2047_1 (bC p2047_146 (bC p2047_150 (bC p2047_149 (bC p2047_148 (bC p2047_144 bN)))))) (by decide +kernel)
lemma p2047_152 : SubRefute (pF 2047) 0xefb00003b 7 13 := tP (pF 2047) (pF 2047) 0xefb00003b 7 7 (by decide +kernel) (by decide +kernel) p2047_143
lemma p2047_153 : SubRefute (pF 2047) 0xbef00002f 7 13 := tP (pF 2047) (pF 2047) 0xbef00002f 7 7 (by decide +kernel) (by decide +kernel) p2047_147
lemma p2047_154 : SubRefute (pF 2047) 0xdf7000037 7 13 := tP (pF 2047) (pF 2047) 0xdf7000037 7 7 (by decide +kernel) (by decide +kernel) p2047_151
lemma p2047_155 : SubRefute (pF 2047) 0xefb00003b 7 13 := tP (pF 2047) (pF 2047) 0xefb00003b 7 7 (by decide +kernel) (by decide +kernel) p2047_143
lemma p2047_156 : SubRefute (pF 2047) 0xfff00003f 8 13 := uN 2047 0xfff00003f 0x30300001e 0xcfc000021 0xffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0xfbe00003e,8),(0xefb00003b,8),(0xdf7000037,8),(0xbef00002f,8),(0xfbe00003e,8),(0xefb00003b,8),(0xdf7000037,8),(0xbef00002f,8),(0xfbe00003e,8),(0xefb00003b,8)] (bC p2047_21 (bC p2047_155 (bC p2047_154 (bC p2047_153 (bC p2047_3 (bC p2047_152 (bC p2047_151 (bC p2047_147 (bC p2047_45 (bC p2047_143 bN)))))))))) (by decide +kernel)
lemma p2047_157 : SubRefute (pF 2047) 0x2c000b00b 5 13 := uN 2047 0x2c000b00b 0x20000100a 0xc000a001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_158 : SubRefute (pF 2047) 0xac002b02b 5 13 := uN 2047 0xac002b02b 0x20000100a 0x8c002a021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_159 : SubRefute (pF 2047) 0x2cb00b000 5 13 := uN 2047 0x2cb00b000 0x203001000 0xc800a000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_160 : SubRefute (pF 2047) 0xaeb02b000 5 13 := uN 2047 0xaeb02b000 0x203001000 0x8e802a000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_161 : SubRefute (pF 2047) 0x2cb00b00b 7 13 := uN 2047 0x2cb00b00b 0x20300100a 0xc800a001 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2047_162 : SubRefute (pF 2047) 0xaeb02b02b 7 13 := uN 2047 0xaeb02b02b 0x20300100a 0x8e802a021 0xfffffffffffffff 0x20820820820820 0x2186186186081f 7 [(0x2cb00b00b,8),(0xaeb00002b,7),(0x2b02b02b,7),(0xaeb02b000,6),(0x2cb00b000,6),(0x2cb00000b,6),(0xac002b02b,6),(0x2c000b00b,6),(0xb00b00b,6)] (bC p2047_161 (bC p2047_142 (bC p2047_63 (bC p2047_160 (bC p2047_159 (bC p2047_138 (bC p2047_158 (bC p2047_157 (bC p2047_59 bN))))))))) (by decide +kernel)
lemma p2047_163 : SubRefute (pF 2047) 0x34d00d000 5 13 := uN 2047 0x34d00d000 0x301005000 0x4c008000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_164 : SubRefute (pF 2047) 0xb6d02d000 6 13 := uN 2047 0xb6d02d000 0x301005000 0x86c028000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_165 : SubRefute (pF 2047) 0x34d00d00d 6 13 := uN 2047 0x34d00d00d 0x30100500c 0x4c008001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_166 : SubRefute (pF 2047) 0xb6d02d02d 7 13 := uN 2047 0xb6d02d02d 0x30100500c 0x86c028021 0x7fffffffffffffff 0x20820820 0x21860820 7 [(0x34d00d00d,7),(0xb6d02d000,7),(0x2d02d02d,7),(0x34d00d000,6),(0xd00d00d,6)] (bC p2047_165 (bC p2047_164 (bC p2047_64 (bC p2047_163 (bC p2047_60 bN))))) (by decide +kernel)
lemma p2047_167 : SubRefute (pF 2047) 0x1c7007000 5 13 := uN 2047 0x1c7007000 0x103005000 0xc4002000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_168 : SubRefute (pF 2047) 0x9e7027000 6 13 := uN 2047 0x9e7027000 0x103005000 0x8e4022000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_169 : SubRefute (pF 2047) 0x3cf00f000 7 13 := uN 2047 0x3cf00f000 0x303005000 0xcc00a000 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2047_170 : SubRefute (pF 2047) 0xbef02f000 7 13 := uN 2047 0xbef02f000 0x303005000 0x8ec02a000 0x3fffffffffffff 0x20820820820820 0x2186186186081f 7 [(0x3cf00f000,8),(0xb6d02d000,7),(0x9e7027000,7),(0xbae02e000,6),(0xaeb02b000,6),(0x38e00e000,6),(0x34d00d000,6),(0x2cb00b000,6),(0x1c7007000,6)] (bC p2047_169 (bC p2047_164 (bC p2047_168 (bC p2047_42 (bC p2047_160 (bC p2047_41 (bC p2047_163 (bC p2047_159 (bC p2047_167 bN))))))))) (by decide +kernel)
lemma p2047_171 : SubRefute (pF 2047) 0x1c7007007 6 13 := uN 2047 0x1c7007007 0x103005006 0xc4002001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_172 : SubRefute (pF 2047) 0x9e7027027 7 13 := uN 2047 0x9e7027027 0x103005006 0x8e4022021 0x7fffffffffffffff 0x20820820820 0x21861820820 7 [(0x1c7007007,7),(0x9e7027000,7),(0x9e7000027,7),(0x27027027,7),(0x1c7007000,6),(0x1c7000007,6),(0x7007007,6)] (bC p2047_171 (bC p2047_168 (bC p2047_146 (bC p2047_62 (bC p2047_167 (bC p2047_144 (bC p2047_58 bN))))))) (by decide +kernel)
lemma p2047_173 : SubRefute (pF 2047) 0xaeb02b02b 7 13 := tP (pF 2047) (pF 2047) 0xaeb02b02b 7 7 (by decide +kernel) (by decide +kernel) p2047_162
lemma p2047_174 : SubRefute (pF 2047) 0xb6d02d02d 7 13 := tP (pF 2047) (pF 2047) 0xb6d02d02d 7 7 (by decide +kernel) (by decide +kernel) p2047_166
lemma p2047_175 : SubRefute (pF 2047) 0xbef02f02f 8 13 := uN 2047 0xbef02f02f 0x30300500e 0x8ec02a021 0x7ffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0xbae02e02e,8),(0xb6d02d02d,8),(0xaeb02b02b,8),(0x9e7027027,8),(0xbef02f000,8),(0xbef00002f,8),(0x2f02f02f,8),(0xbae02e02e,8),(0xb6d02d02d,8),(0xaeb02b02b,8)] (bC p2047_48 (bC p2047_174 (bC p2047_173 (bC p2047_172 (bC p2047_170 (bC p2047_153 (bC p2047_76 (bC p2047_47 (bC p2047_166 (bC p2047_162 bN)))))))))) (by decide +kernel)
lemma p2047_176 : SubRefute (pF 2047) 0x9e7027027 7 13 := tP (pF 2047) (pF 2047) 0x9e7027027 7 7 (by decide +kernel) (by decide +kernel) p2047_172
lemma p2047_177 : SubRefute (pF 2047) 0x37037037 7 13 := tP (pF 2047) (pF 2047) 0x37037037 7 7 (by decide +kernel) (by decide +kernel) p2047_71
lemma p2047_178 : SubRefute (pF 2047) 0xdf7000037 7 13 := tP (pF 2047) (pF 2047) 0xdf7000037 7 7 (by decide +kernel) (by decide +kernel) p2047_151
lemma p2047_179 : SubRefute (pF 2047) 0x9e7027027 7 13 := tP (pF 2047) (pF 2047) 0x9e7027027 7 7 (by decide +kernel) (by decide +kernel) p2047_172
lemma p2047_180 : SubRefute (pF 2047) 0x9e7027027 7 13 := tP (pF 2047) (pF 2047) 0x9e7027027 7 7 (by decide +kernel) (by decide +kernel) p2047_172
lemma p2047_181 : SubRefute (pF 2047) 0xdf7037037 8 13 := uN 2047 0xdf7037037 0x103005016 0xcf4032021 0xffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0x9e7027027,8),(0xdf7000037,8),(0x37037037,8),(0x9e7027027,8),(0xdf7000037,8),(0x37037037,8),(0x9e7027027,8),(0xdf7000037,8),(0x37037037,8),(0x9e7027027,8)] (bC p2047_172 (bC p2047_154 (bC p2047_77 (bC p2047_180 (bC p2047_151 (bC p2047_71 (bC p2047_179 (bC p2047_178 (bC p2047_177 (bC p2047_176 bN)))))))))) (by decide +kernel)
lemma p2047_182 : SubRefute (pF 2047) 0xaeb02b02b 7 13 := tP (pF 2047) (pF 2047) 0xaeb02b02b 7 7 (by decide +kernel) (by decide +kernel) p2047_162
lemma p2047_183 : SubRefute (pF 2047) 0xaeb02b02b 7 13 := tP (pF 2047) (pF 2047) 0xaeb02b02b 7 7 (by decide +kernel) (by decide +kernel) p2047_162
lemma p2047_184 : SubRefute (pF 2047) 0xefb03b03b 8 13 := uN 2047 0xefb03b03b 0x20300101a 0xcf803a021 0x7ffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0xaeb02b02b,8),(0xefb00003b,8),(0x3b03b03b,8),(0xaeb02b02b,8),(0xefb00003b,8),(0x3b03b03b,8),(0xaeb02b02b,8),(0xefb00003b,8),(0x3b03b03b,8),(0xaeb02b02b,8)] (bC p2047_173 (bC p2047_155 (bC p2047_78 (bC p2047_162 (bC p2047_152 (bC p2047_73 (bC p2047_183 (bC p2047_143 (bC p2047_126 (bC p2047_182 bN)))))))))) (by decide +kernel)
lemma p2047_185 : SubRefute (pF 2047) 0xb6d02d02d 7 13 := tP (pF 2047) (pF 2047) 0xb6d02d02d 7 7 (by decide +kernel) (by decide +kernel) p2047_166
lemma p2047_186 : SubRefute (pF 2047) 0xb6d02d02d 7 13 := tP (pF 2047) (pF 2047) 0xb6d02d02d 7 7 (by decide +kernel) (by decide +kernel) p2047_166
lemma p2047_187 : SubRefute (pF 2047) 0xb6d02d02d 7 13 := tP (pF 2047) (pF 2047) 0xb6d02d02d 7 7 (by decide +kernel) (by decide +kernel) p2047_166
lemma p2047_188 : SubRefute (pF 2047) 0xf7d03d03d 8 13 := uN 2047 0xf7d03d03d 0x30100501c 0xc7c038021 0xffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0xb6d02d02d,8),(0x3d03d03d,8),(0xb6d02d02d,8),(0x3d03d03d,8),(0xb6d02d02d,8),(0x3d03d03d,8),(0xb6d02d02d,8),(0x3d03d03d,8),(0xb6d02d02d,8),(0x3d03d03d,8)] (bC p2047_174 (bC p2047_79 (bC p2047_166 (bC p2047_75 (bC p2047_187 (bC p2047_133 (bC p2047_186 (bC p2047_131 (bC p2047_185 (bC p2047_129 bN)))))))))) (by decide +kernel)
lemma p2047_189 : SubRefute (pF 2047) 0xfbe03e03e 9 13 := tP (pF 2047) (pF 2047) 0xfbe03e03e 9 9 (by decide +kernel) (by decide +kernel) p2047_49
lemma p2047_190 : SubRefute (pF 2047) 0xfff03f03f 10 13 := uN 2047 0xfff03f03f 0x30300501e 0xcfc03a021 0xfffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861820820 10 [(0xfbe03e03e,10),(0xfbe03e03e,10),(0xfbe03e03e,10),(0xfbe03e03e,10),(0xf7d03d03d,9),(0xefb03b03b,9),(0xdf7037037,9),(0xbef02f02f,9),(0xfff00003f,9),(0x3f03f03f,9)] (bC p2047_55 (bC p2047_52 (bC p2047_49 (bC p2047_189 (bC p2047_188 (bC p2047_184 (bC p2047_181 (bC p2047_175 (bC p2047_156 (bC p2047_80 bN)))))))))) (by decide +kernel)
lemma p2047_191 : SubRefute (pF 2047) 0x555540000 5 13 := uN 2047 0x555540000 0x101500000 0x454040000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_192 : SubRefute (pF 2047) 0xd75d40000 5 13 := uN 2047 0xd75d40000 0x101500000 0xc74840000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_193 : SubRefute (pF 2047) 0x555540015 5 13 := uN 2047 0x555540015 0x101500014 0x454040001 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_194 : SubRefute (pF 2047) 0xd75d40035 6 13 := uN 2047 0xd75d40035 0x101500014 0xc74840021 0xfffffffffffffff 0x20820820 0x20820820 6 [(0x555540015,6),(0xd75d40000,6),(0x555540000,6),(0xd75000035,6),(0x555000015,6)] (bC p2047_193 (bC p2047_192 (bC p2047_191 (bC p2047_149 (bC p2047_148 bN))))) (by decide +kernel)
lemma p2047_195 : SubRefute (pF 2047) 0x659640019 6 13 := uN 2047 0x659640019 0x201400018 0x458240001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_196 : SubRefute (pF 2047) 0xe79e40039 6 13 := uN 2047 0xe79e40039 0x201400018 0xc78a40021 0x7fffffffffffff 0x20820820 0x2082081f 6 [(0x659640019,7),(0xe79000039,6),(0x659000019,6),(0x39e40039,6),(0x19640019,6)] (bC p2047_195 (bC p2047_140 (bC p2047_139 (bC p2047_83 (bC p2047_82 bN))))) (by decide +kernel)
lemma p2047_197 : SubRefute (pF 2047) 0xf3cf0003c 6 13 := uN 2047 0xf3cf0003c 0x30050001c 0xc3ca00020 0x7fffffffffffffff 0x20 0x20 6 [(0xf00f0003c,6)] (bC p2047_19 bN) (by decide +kernel)
lemma p2047_198 : SubRefute (pF 2047) 0x1d74001d 5 13 := uN 2047 0x1d74001d 0x150001c 0x1c240001 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_199 : SubRefute (pF 2047) 0x3df4003d 6 13 := uN 2047 0x3df4003d 0x150001c 0x3ca40021 0x3fffffffffffff 0x20820820 0x20820820 6 [(0x39e40039,6),(0x2db4002d,6),(0x1d74001d,6),(0x19640019,6),(0xd34000d,6)] (bC p2047_83 (bC p2047_89 (bC p2047_198 (bC p2047_82 (bC p2047_88 bN))))) (by decide +kernel)
lemma p2047_200 : SubRefute (pF 2047) 0x75d00001d 5 13 := uN 2047 0x75d00001d 0x30100001c 0x45c000001 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_201 : SubRefute (pF 2047) 0xf7d00003d 6 13 := uN 2047 0xf7d00003d 0x30100001c 0xc7c000021 0x3fffffffffffff 0x20820820 0x20820820 6 [(0xe79000039,6),(0xd75000035,6),(0x75d00001d,6),(0x659000019,6),(0x555000015,6)] (bC p2047_140 (bC p2047_149 (bC p2047_200 (bC p2047_139 (bC p2047_148 bN))))) (by decide +kernel)
lemma p2047_202 : SubRefute (pF 2047) 0x34d340000 5 13 := uN 2047 0x34d340000 0x301100000 0x4c240000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_203 : SubRefute (pF 2047) 0xb6db40000 5 13 := uN 2047 0xb6db40000 0x301100000 0x86ca40000 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_204 : SubRefute (pF 2047) 0x75d740000 6 13 := uN 2047 0x75d740000 0x301500000 0x45c240000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_205 : SubRefute (pF 2047) 0xf7df40000 6 13 := uN 2047 0xf7df40000 0x301500000 0xc7ca40000 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x75d740000,7),(0xd75d40000,6),(0xb6db40000,6),(0x555540000,6),(0x34d340000,6)] (bC p2047_204 (bC p2047_192 (bC p2047_203 (bC p2047_191 (bC p2047_202 bN))))) (by decide +kernel)
lemma p2047_206 : SubRefute (pF 2047) 0x34d34000d 5 13 := uN 2047 0x34d34000d 0x30110000c 0x4c240001 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_207 : SubRefute (pF 2047) 0xb6db4002d 6 13 := uN 2047 0xb6db4002d 0x30110000c 0x86ca40021 0xfffffffffffffff 0x20820820 0x20820820 6 [(0x34d34000d,6),(0xb6db40000,6),(0x34d340000,6),(0x2db4002d,6),(0xd34000d,6)] (bC p2047_206 (bC p2047_203 (bC p2047_202 (bC p2047_89 (bC p2047_88 bN))))) (by decide +kernel)
lemma p2047_208 : SubRefute (pF 2047) 0xd75d40035 6 13 := tP (pF 2047) (pF 2047) 0xd75d40035 6 6 (by decide +kernel) (by decide +kernel) p2047_194
lemma p2047_209 : SubRefute (pF 2047) 0xe79e40039 6 13 := tP (pF 2047) (pF 2047) 0xe79e40039 6 6 (by decide +kernel) (by decide +kernel) p2047_196
lemma p2047_210 : SubRefute (pF 2047) 0xf3cf0003c 6 13 := tP (pF 2047) (pF 2047) 0xf3cf0003c 6 6 (by decide +kernel) (by decide +kernel) p2047_197
lemma p2047_211 : SubRefute (pF 2047) 0xf7df4003d 8 13 := uN 2047 0xf7df4003d 0x30150001c 0xc7ca40021 0xffffffffffffffffffffffff 0x820820820820820 0x861861861861861 8 [(0xf3cf0003c,7),(0xe79e40039,7),(0xd75d40035,7),(0xb6db4002d,7),(0xf7df40000,7),(0xf7d00003d,7),(0x3df4003d,7),(0xf3cf0003c,7),(0xe79e40039,7),(0xd75d40035,7)] (bC p2047_210 (bC p2047_209 (bC p2047_208 (bC p2047_207 (bC p2047_205 (bC p2047_201 (bC p2047_199 (bC p2047_197 (bC p2047_196 (bC p2047_194 bN)))))))))) (by decide +kernel)
lemma p2047_212 : SubRefute (pF 2047) 0xfbef8003e 9 13 := tP (pF 2047) (pF 2047) 0xfbef8003e 9 9 (by decide +kernel) (by decide +kernel) p2047_25
lemma p2047_213 : SubRefute (pF 2047) 0xebae8003a 7 13 := tP (pF 2047) (pF 2047) 0xebae8003a 7 7 (by decide +kernel) (by decide +kernel) p2047_17
lemma p2047_214 : SubRefute (pF 2047) 0xebae8003a 7 13 := tP (pF 2047) (pF 2047) 0xebae8003a 7 7 (by decide +kernel) (by decide +kernel) p2047_17
def p2047_215_w0 : W := ⟨0x3b,0x7fffffffff,0xc006003001800c006003,0x7ff3ff9ffc,0xc006003001fff3ff9ffc,0x0,0x0,0x0⟩
def p2047_215_w1 : W := ⟨0xec0000,0xfff8000000000,0xf007803c01e00f007803c,0xfe18000000000,0xf007803cfe180f007803c,0x40001000040,0x0,0x40001000040⟩
def p2047_215_w2 : W := ⟨0x3b000000,0x3ffffff0000000000000,0x7003801c00e007003801c0,0x3c7fe3f0000000000000,0x703c7fe3f0e007003801c0,0x0,0x0,0x0⟩
def p2047_215_w3 : W := ⟨0xec0000000,0x7ffc0000000000000000000,0x7803c01e00f007803c01e00,0x7fc0000000000000000000,0x7ffc01e00f007803c01e00,0x1000040001000,0x0,0x1000040001000⟩
def p2047_215_w4 : W := ⟨0x41040001,0x1fff0000000000000,0x81440a205102881440a205,0x1dfa0000000000000,0x81440bdfa102881440a205,0x40001000040001,0x0,0x40001000040001⟩
def p2047_215_w5 : W := ⟨0x82080002,0x3ffe0000000000001fff,0x10208104082041020810408,0x37ee0000000000001bf7,0x10237ee4082041020811bf7,0x0,0x0,0x0⟩
def p2047_215_w6 : W := ⟨0x208200008,0x7ffc0000000000003ffe000,0x1400a005002801400a0050,0x7ebc0000000000003f5e000,0x7ebc0a00500280143f5e050,0x0,0x0,0x0⟩
def p2047_215_w7 : W := ⟨0x410400010,0xffffffc000000,0x22011008804402201100880,0xbbfddfc000000,0x2201100880bbfddfd100880,0x0,0x0,0x0⟩
def p2047_215_iw : List W := [p2047_215_w0,p2047_215_w1,p2047_215_w2,p2047_215_w3,p2047_215_w4,p2047_215_w5,p2047_215_w6,p2047_215_w7]
lemma p2047_215_s : cN (pF 2047) 0xefbec003b 0x20340001a 0xcf8ac0021 0x7ffffffffffffffffffffff 0x820820820820820 0x861861861861861 9 [(0xebae8003a,8),(0xefb00003b,8),(0x3bec003b,8),(0xebae8003a,8),(0xefb00003b,8),(0x3bec003b,8),(0xebae8003a,8),(0xefb00003b,8),(0x3bec003b,8),(0xebae8003a,8)] p2047_215_iw = true := by decide +kernel
def p2047_215_r : List St := (((p2047_215_iw).sublists.filter (oR 0x7ffffffffffffffffffffff 0x820820820820820 0x861861861861861 9)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_215_fr : St → Bool := fun s => !nF 0xefbec003b 0x20340001a 0xcf8ac0021 0x7ffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_215_st0 : St := ⟨0,0x821820860821820,[p2047_215_w0,p2047_215_w1,p2047_215_w2,p2047_215_w4,p2047_215_w5,p2047_215_w6,p2047_215_w7]⟩
def p2047_215_st1 : St := ⟨0,0x820820820820820,[p2047_215_w0,p2047_215_w1,p2047_215_w3,p2047_215_w4,p2047_215_w5,p2047_215_w6,p2047_215_w7]⟩
def p2047_215_st2 : St := ⟨0,0x820860821820860,[p2047_215_w0,p2047_215_w2,p2047_215_w3,p2047_215_w4,p2047_215_w5,p2047_215_w6,p2047_215_w7]⟩
def p2047_215_st3 : St := ⟨0,0x820820820820820,[p2047_215_w1,p2047_215_w2,p2047_215_w3,p2047_215_w4,p2047_215_w5,p2047_215_w6,p2047_215_w7]⟩
def p2047_215_st4 : St := ⟨0,0x820820820820820,[p2047_215_w0,p2047_215_w1,p2047_215_w2,p2047_215_w3,p2047_215_w4,p2047_215_w5,p2047_215_w6,p2047_215_w7]⟩
def p2047_215_rl : List St := [p2047_215_st0,p2047_215_st1,p2047_215_st2,p2047_215_st3,p2047_215_st4]
lemma p2047_215_sub : (p2047_215_r).all (fun s => (p2047_215_rl).contains s) = true := by decide +kernel
def p2047_215_fb : St → Bool := fun s => !nF 0xefbec003b 0x20340001a 0xcf8ac0021 0x7ffffffffffffffffffffff 0x820820820820820 8 13 s.ls s.pz s.ws
def p2047_215_fu : St → Bool := fun s => !nF 0xefbec003b 0x20340001a 0xcf8ac0021 0x7ffffffffffffffffffffff 0x820820820820820 8 12 s.ls s.pz s.ws
lemma p2047_215_rt0 : ([p2047_215_st0]).all p2047_215_fr = true := by decide +kernel
lemma p2047_215_rt1 : ([p2047_215_st1]).all p2047_215_fr = true := by decide +kernel
lemma p2047_215_rt2 : ([p2047_215_st2]).all p2047_215_fr = true := by decide +kernel
lemma p2047_215_rt3 : ([p2047_215_st3]).all p2047_215_fr = true := by decide +kernel
lemma p2047_215_rg4 : ([p2047_215_st4]).all (fun s => !isGoalW 0x20340001a s.ws) = true := by decide +kernel
def p2047_215_lb4 : List St := ([p2047_215_st4]).flatMap (kidsLB 0xefbec003b 0x7ffffffffffffffffffffff 0x820820820820820 8)
def p2047_215_lu4 : List St := ([p2047_215_st4]).flatMap (kidsLU 0xefbec003b 0x7ffffffffffffffffffffff 0x820820820820820 8)
lemma p2047_215_b4_0 : ((p2047_215_lb4).take 11).all p2047_215_fb = true := by decide +kernel
lemma p2047_215_b4_1 : (((p2047_215_lb4).drop 11).take 11).all p2047_215_fb = true := by decide +kernel
lemma p2047_215_b4_2 : (((p2047_215_lb4).drop 22).take 11).all p2047_215_fb = true := by decide +kernel
lemma p2047_215_b4_3 : ((p2047_215_lb4).drop 33).all p2047_215_fb = true := by decide +kernel
lemma p2047_215_u4_0 : ((p2047_215_lu4).take 4).all p2047_215_fu = true := by decide +kernel
lemma p2047_215_u4_1 : (((p2047_215_lu4).drop 4).take 4).all p2047_215_fu = true := by decide +kernel
lemma p2047_215_u4_2 : ((p2047_215_lu4).drop 8).all p2047_215_fu = true := by decide +kernel
lemma p2047_215_rt4 : ([p2047_215_st4]).all p2047_215_fr = true := eR2 0xefbec003b 0x20340001a 0xcf8ac0021 0x7ffffffffffffffffffffff 0x820820820820820 6 8 9 13 12 p2047_215_fr p2047_215_fb p2047_215_fu [p2047_215_st4] p2047_215_lb4 p2047_215_lu4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_215_rg4 (aF1 (p2047_215_lb4) p2047_215_fb 11 p2047_215_b4_0 (aN2 (p2047_215_lb4) p2047_215_fb 11 11 22 rfl p2047_215_b4_1 (aN2 (p2047_215_lb4) p2047_215_fb 22 11 33 rfl p2047_215_b4_2 p2047_215_b4_3))) (aF1 (p2047_215_lu4) p2047_215_fu 4 p2047_215_u4_0 (aN2 (p2047_215_lu4) p2047_215_fu 4 4 8 rfl p2047_215_u4_1 p2047_215_u4_2))
lemma p2047_215 : SubRefute (pF 2047) 0xefbec003b 9 13 := pS (pF 2047) p2047_215_s (bC p2047_24 (bC p2047_155 (bC p2047_98 (bC p2047_17 (bC p2047_152 (bC p2047_95 (bC p2047_214 (bC p2047_143 (bC p2047_86 (bC p2047_213 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_215_sub (aCS p2047_215_rt0 (aCS p2047_215_rt1 (aCS p2047_215_rt2 (aCS p2047_215_rt3 (aCS p2047_215_rt4 (aNL p2047_215_fr)))))))))
lemma p2047_216 : SubRefute (pF 2047) 0xefbec003b 9 13 := tP (pF 2047) (pF 2047) 0xefbec003b 9 9 (by decide +kernel) (by decide +kernel) p2047_215
lemma p2047_217 : SubRefute (pF 2047) 0xefbec003b 9 13 := tP (pF 2047) (pF 2047) 0xefbec003b 9 9 (by decide +kernel) (by decide +kernel) p2047_215
lemma p2047_218 : SubRefute (pF 2047) 0xefbec003b 9 13 := tP (pF 2047) (pF 2047) 0xefbec003b 9 9 (by decide +kernel) (by decide +kernel) p2047_215
lemma p2047_219 : SubRefute (pF 2047) 0xffffc003f 10 13 := uN 2047 0xffffc003f 0x30350001e 0xcfcac0021 0xfffffffffffffffffffffffffffffffffff 0x820820820820820 0x860820820820820 10 [(0xfbef8003e,10),(0xefbec003b,10),(0xfbef8003e,10),(0xefbec003b,10),(0xfbef8003e,10),(0xefbec003b,10),(0xfbef8003e,10),(0xefbec003b,10),(0xfbef8003e,10),(0xf7df4003d,9)] (bC p2047_56 (bC p2047_218 (bC p2047_53 (bC p2047_217 (bC p2047_50 (bC p2047_216 (bC p2047_25 (bC p2047_215 (bC p2047_212 (bC p2047_211 bN)))))))))) (by decide +kernel)
lemma p2047_220 : SubRefute (pF 2047) 0xf7df40000 6 13 := tP (pF 2047) (pF 2047) 0xf7df40000 6 6 (by decide +kernel) (by decide +kernel) p2047_205
lemma p2047_221 : SubRefute (pF 2047) 0x34d34d000 6 13 := uN 2047 0x34d34d000 0x301105000 0x4c248000 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_222 : SubRefute (pF 2047) 0xb6db6d000 6 13 := uN 2047 0xb6db6d000 0x301105000 0x86ca68000 0xfffffffffffffff 0x20820820 0x208207df 6 [(0x34d34d000,7),(0xb6d02d000,7),(0xb6db40000,6),(0x34d340000,6),(0x34d00d000,6)] (bC p2047_221 (bC p2047_164 (bC p2047_203 (bC p2047_202 (bC p2047_163 bN))))) (by decide +kernel)
lemma p2047_223 : SubRefute (pF 2047) 0x555555000 6 13 := uN 2047 0x555555000 0x101505000 0x454050000 0xfffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_224 : SubRefute (pF 2047) 0xd75d75000 6 13 := uN 2047 0xd75d75000 0x101505000 0xc74870000 0xfffffffffffffff 0x20820820 0x208207df 6 [(0x555555000,7),(0x35d75000,7),(0xd75d40000,6),(0x555540000,6),(0x15555000,6)] (bC p2047_223 (bC p2047_117 (bC p2047_192 (bC p2047_191 (bC p2047_116 bN))))) (by decide +kernel)
lemma p2047_225 : SubRefute (pF 2047) 0x35d75000 6 13 := tP (pF 2047) (pF 2047) 0x35d75000 6 6 (by decide +kernel) (by decide +kernel) p2047_117
lemma p2047_226 : SubRefute (pF 2047) 0x1d75d000 6 13 := uN 2047 0x1d75d000 0x1505000 0x1c258000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_227 : SubRefute (pF 2047) 0x3df7d000 6 13 := uN 2047 0x3df7d000 0x1505000 0x3ca78000 0x3ffffffffffff 0x20820 0x207df 6 [(0x35d75000,7),(0x1d75d000,7),(0x15555000,6)] (bC p2047_117 (bC p2047_226 (bC p2047_116 bN))) (by decide +kernel)
lemma p2047_228 : SubRefute (pF 2047) 0xb6d02d000 6 13 := tP (pF 2047) (pF 2047) 0xb6d02d000 6 6 (by decide +kernel) (by decide +kernel) p2047_164
lemma p2047_229 : SubRefute (pF 2047) 0x75d01d000 6 13 := uN 2047 0x75d01d000 0x301005000 0x45c018000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_230 : SubRefute (pF 2047) 0xf7d03d000 6 13 := uN 2047 0xf7d03d000 0x301005000 0xc7c038000 0x3ffffffffffff 0x20820 0x207df 6 [(0xb6d02d000,7),(0x75d01d000,7),(0x34d00d000,6)] (bC p2047_164 (bC p2047_229 (bC p2047_163 bN))) (by decide +kernel)
lemma p2047_231 : SubRefute (pF 2047) 0xb6db6d000 6 13 := tP (pF 2047) (pF 2047) 0xb6db6d000 6 6 (by decide +kernel) (by decide +kernel) p2047_222
lemma p2047_232 : SubRefute (pF 2047) 0xd75d75000 6 13 := tP (pF 2047) (pF 2047) 0xd75d75000 6 6 (by decide +kernel) (by decide +kernel) p2047_224
lemma p2047_233 : SubRefute (pF 2047) 0xf7df7d000 8 13 := uN 2047 0xf7df7d000 0x301505000 0xc7ca78000 0x7ffffffffffffffffffffff 0x820820820820820 0x861861861861861 8 [(0xd75d75000,7),(0xb6db6d000,7),(0xf7df40000,7),(0xf7d03d000,7),(0xb6d02d000,7),(0x3df7d000,7),(0x35d75000,7),(0xd75d75000,7),(0xb6db6d000,7),(0xf7df40000,7)] (bC p2047_232 (bC p2047_231 (bC p2047_205 (bC p2047_230 (bC p2047_228 (bC p2047_227 (bC p2047_225 (bC p2047_224 (bC p2047_222 (bC p2047_220 bN)))))))))) (by decide +kernel)
lemma p2047_234 : SubRefute (pF 2047) 0x3cf3c0000 6 13 := uN 2047 0x3cf3c0000 0x303100000 0xcc2c0000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_235 : SubRefute (pF 2047) 0xbefbc0000 6 13 := uN 2047 0xbefbc0000 0x303100000 0x8ecac0000 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x3cf3c0000,7),(0xbaeb80000,6),(0xb6db40000,6),(0x38e380000,6),(0x34d340000,6)] (bC p2047_234 (bC p2047_5 (bC p2047_203 (bC p2047_4 (bC p2047_202 bN))))) (by decide +kernel)
lemma p2047_236 : SubRefute (pF 2047) 0x1c71c7000 5 13 := uN 2047 0x1c71c7000 0x103105000 0xc40c2000 0xfffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_237 : SubRefute (pF 2047) 0x9e79e7000 6 13 := uN 2047 0x9e79e7000 0x103105000 0x8e48e2000 0xfffffffffffffff 0x20820820 0x208207df 6 [(0x9e7027000,7),(0x279e7000,7),(0x1c71c7000,6),(0x1c7007000,6),(0x71c7000,6)] (bC p2047_168 (bC p2047_101 (bC p2047_236 (bC p2047_167 (bC p2047_100 bN))))) (by decide +kernel)
lemma p2047_238 : SubRefute (pF 2047) 0xbef02f000 7 13 := tP (pF 2047) (pF 2047) 0xbef02f000 7 7 (by decide +kernel) (by decide +kernel) p2047_170
lemma p2047_239 : SubRefute (pF 2047) 0xbef02f000 7 13 := tP (pF 2047) (pF 2047) 0xbef02f000 7 7 (by decide +kernel) (by decide +kernel) p2047_170
lemma p2047_240 : SubRefute (pF 2047) 0xbef02f000 7 13 := tP (pF 2047) (pF 2047) 0xbef02f000 7 7 (by decide +kernel) (by decide +kernel) p2047_170
lemma p2047_241 : SubRefute (pF 2047) 0xbef02f000 7 13 := tP (pF 2047) (pF 2047) 0xbef02f000 7 7 (by decide +kernel) (by decide +kernel) p2047_170
lemma p2047_242 : SubRefute (pF 2047) 0xbefbef000 8 13 := uN 2047 0xbefbef000 0x303105000 0x8ecaea000 0x7ffffffffffffffffffffff 0x820820820820820 0x861861820820820 8 [(0xbef02f000,8),(0xbef02f000,8),(0xbef02f000,8),(0xbef02f000,8),(0xbef02f000,8),(0x3cf00f000,8),(0xb6db6d000,7),(0x9e79e7000,7),(0xbefbc0000,7),(0xb6d02d000,7)] (bC p2047_170 (bC p2047_241 (bC p2047_240 (bC p2047_239 (bC p2047_238 (bC p2047_169 (bC p2047_231 (bC p2047_237 (bC p2047_235 (bC p2047_228 bN)))))))))) (by decide +kernel)
lemma p2047_243 : SubRefute (pF 2047) 0x5d7017000 6 13 := uN 2047 0x5d7017000 0x103005000 0x4d4012000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_244 : SubRefute (pF 2047) 0xdf7037000 6 13 := uN 2047 0xdf7037000 0x103005000 0xcf4032000 0x3ffffffffffff 0x20820 0x207df 6 [(0x9e7027000,7),(0x5d7017000,7),(0x1c7007000,6)] (bC p2047_168 (bC p2047_243 (bC p2047_167 bN))) (by decide +kernel)
lemma p2047_245 : SubRefute (pF 2047) 0x5d75c0000 6 13 := uN 2047 0x5d75c0000 0x103500000 0x4d40c0000 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_246 : SubRefute (pF 2047) 0xdf7dc0000 6 13 := uN 2047 0xdf7dc0000 0x103500000 0xcf48c0000 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x5d75c0000,7),(0xdb6d80000,6),(0xd75d40000,6),(0x596580000,6),(0x555540000,6)] (bC p2047_245 (bC p2047_11 (bC p2047_192 (bC p2047_10 (bC p2047_191 bN))))) (by decide +kernel)
lemma p2047_247 : SubRefute (pF 2047) 0x37df7000 7 13 := tP (pF 2047) (pF 2047) 0x37df7000 7 7 (by decide +kernel) (by decide +kernel) p2047_121
lemma p2047_248 : SubRefute (pF 2047) 0x37df7000 7 13 := tP (pF 2047) (pF 2047) 0x37df7000 7 7 (by decide +kernel) (by decide +kernel) p2047_121
lemma p2047_249 : SubRefute (pF 2047) 0x37df7000 7 13 := tP (pF 2047) (pF 2047) 0x37df7000 7 7 (by decide +kernel) (by decide +kernel) p2047_121
lemma p2047_250 : SubRefute (pF 2047) 0x37df7000 7 13 := tP (pF 2047) (pF 2047) 0x37df7000 7 7 (by decide +kernel) (by decide +kernel) p2047_121
lemma p2047_251 : SubRefute (pF 2047) 0xdf7df7000 8 13 := uN 2047 0xdf7df7000 0x103505000 0xcf48f2000 0x7ffffffffffffffffffffff 0x820820820820820 0x861861820820820 8 [(0x37df7000,8),(0x37df7000,8),(0x37df7000,8),(0x37df7000,8),(0x37df7000,8),(0x175d7000,8),(0xd75d75000,7),(0x9e79e7000,7),(0xdf7dc0000,7),(0xdf7037000,7)] (bC p2047_121 (bC p2047_250 (bC p2047_249 (bC p2047_248 (bC p2047_247 (bC p2047_120 (bC p2047_232 (bC p2047_237 (bC p2047_246 (bC p2047_244 bN)))))))))) (by decide +kernel)
lemma p2047_252 : SubRefute (pF 2047) 0xf7df7d000 8 13 := tP (pF 2047) (pF 2047) 0xf7df7d000 8 8 (by decide +kernel) (by decide +kernel) p2047_233
lemma p2047_253 : SubRefute (pF 2047) 0xbefbef000 8 13 := tP (pF 2047) (pF 2047) 0xbefbef000 8 8 (by decide +kernel) (by decide +kernel) p2047_242
lemma p2047_254 : SubRefute (pF 2047) 0xdf7df7000 8 13 := tP (pF 2047) (pF 2047) 0xdf7df7000 8 8 (by decide +kernel) (by decide +kernel) p2047_251
lemma p2047_255 : SubRefute (pF 2047) 0xf7df7d000 8 13 := tP (pF 2047) (pF 2047) 0xf7df7d000 8 8 (by decide +kernel) (by decide +kernel) p2047_233
lemma p2047_256 : SubRefute (pF 2047) 0xbefbef000 8 13 := tP (pF 2047) (pF 2047) 0xbefbef000 8 8 (by decide +kernel) (by decide +kernel) p2047_242
lemma p2047_257 : SubRefute (pF 2047) 0xdf7df7000 8 13 := tP (pF 2047) (pF 2047) 0xdf7df7000 8 8 (by decide +kernel) (by decide +kernel) p2047_251
lemma p2047_258 : SubRefute (pF 2047) 0xf7df7d000 8 13 := tP (pF 2047) (pF 2047) 0xf7df7d000 8 8 (by decide +kernel) (by decide +kernel) p2047_233
def p2047_259_w0 : W := ⟨0x3f000,0xffffffff,0xf000f000f000f000f000f000f000f,0xfff0fff0,0xf000f000f000f000f000ffff0fff0,0x0,0x0,0x0⟩
def p2047_259_w1 : W := ⟨0xfc0000,0xffffffff00000000,0xf000f000f000f000f000f000f000f0,0xff0fff0f00000000,0xf000f000f000f0ff0fff0f00f000f0,0x0,0x0,0x0⟩
def p2047_259_w2 : W := ⟨0x3f000000,0xffffffff0000000000000000,0xf000f000f000f000f000f000f000f00,0xf0fff0ff0000000000000000,0xf000f00f0fff0ff0f000f000f000f00,0x0,0x0,0x0⟩
def p2047_259_w3 : W := ⟨0xfc0000000,0xffffffff000000000000000000000000,0xf000f000f000f000f000f000f000f000,0xfff0fff000000000000000000000000,0xfff0ffff000f000f000f000f000f000,0x0,0x0,0x0⟩
def p2047_259_w4 : W := ⟨0x41041000,0xffff000000000000ffff,0x10101010101010101010101010101010,0xefef000000000000efef,0x101010101010efef101010101010efef,0x0,0x0,0x0⟩
def p2047_259_w5 : W := ⟨0x82082000,0xffff00000000000000000000,0x20212021202120212021202120212021,0xdfde00000000000000000000,0x20212021dfde20212021202120212021,0x40001000040001,0x0,0x40001000040001⟩
def p2047_259_w6 : W := ⟨0x104104000,0xffff000000000000ffffffff0000,0x1000100010001000100010001000100,0xfeff000000000000fefffeff0000,0x100feff010001000100fefffeff0100,0x0,0x0,0x0⟩
def p2047_259_w7 : W := ⟨0x208208000,0xffff0000000000000000000000000000,0x2420242024202420242024202420242,0xfdbd0000000000000000000000000000,0xfdbd0242024202420242024202420242,0x40001000040,0x0,0x40001000040⟩
def p2047_259_w8 : W := ⟨0x410410000,0xffff000000000000,0x44044404440444044404440444044404,0xbbfb000000000000,0x4404440444044404bbfb440444044404,0x1000040001000,0x0,0x1000040001000⟩
def p2047_259_iw : List W := [p2047_259_w0,p2047_259_w1,p2047_259_w2,p2047_259_w3,p2047_259_w4,p2047_259_w5,p2047_259_w6,p2047_259_w7,p2047_259_w8]
lemma p2047_259_s : cN (pF 2047) 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0xf7df7d000,9),(0xdf7df7000,9),(0xbefbef000,9),(0xf7df7d000,9),(0xdf7df7000,9),(0xbefbef000,9),(0xf7df7d000,9),(0xdf7df7000,9),(0xbefbef000,9),(0xf7df7d000,9)] p2047_259_iw = true := by decide +kernel
def p2047_259_r : List St := (((p2047_259_iw).sublists.filter (oR 0xffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_259_fr : St → Bool := fun s => !nF 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2047_259_st0 : St := ⟨0,0x820820820820820,[p2047_259_w0,p2047_259_w1,p2047_259_w2,p2047_259_w4,p2047_259_w5,p2047_259_w6,p2047_259_w7,p2047_259_w8]⟩
def p2047_259_st1 : St := ⟨0,0x820820820820820,[p2047_259_w0,p2047_259_w1,p2047_259_w3,p2047_259_w4,p2047_259_w5,p2047_259_w6,p2047_259_w7,p2047_259_w8]⟩
def p2047_259_st2 : St := ⟨0,0x820820820820820,[p2047_259_w0,p2047_259_w2,p2047_259_w3,p2047_259_w4,p2047_259_w5,p2047_259_w6,p2047_259_w7,p2047_259_w8]⟩
def p2047_259_st3 : St := ⟨0,0x820820820820820,[p2047_259_w1,p2047_259_w2,p2047_259_w3,p2047_259_w4,p2047_259_w5,p2047_259_w6,p2047_259_w7,p2047_259_w8]⟩
def p2047_259_st4 : St := ⟨0,0x820820820820820,[p2047_259_w0,p2047_259_w1,p2047_259_w2,p2047_259_w3,p2047_259_w4,p2047_259_w5,p2047_259_w6,p2047_259_w7,p2047_259_w8]⟩
def p2047_259_rl : List St := [p2047_259_st0,p2047_259_st1,p2047_259_st2,p2047_259_st3,p2047_259_st4]
lemma p2047_259_sub : (p2047_259_r).all (fun s => (p2047_259_rl).contains s) = true := by decide +kernel
def p2047_259_fb : St → Bool := fun s => !nF 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_259_fu : St → Bool := fun s => !nF 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
def p2047_259_fb2 : St → Bool := fun s => !nF 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 8 13 s.ls s.pz s.ws
def p2047_259_fu2 : St → Bool := fun s => !nF 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 8 12 s.ls s.pz s.ws
lemma p2047_259_rt0 : ([p2047_259_st0]).all p2047_259_fr = true := by decide +kernel
lemma p2047_259_rt1 : ([p2047_259_st1]).all p2047_259_fr = true := by decide +kernel
lemma p2047_259_rt2 : ([p2047_259_st2]).all p2047_259_fr = true := by decide +kernel
lemma p2047_259_rt3 : ([p2047_259_st3]).all p2047_259_fr = true := by decide +kernel
lemma p2047_259_rg4 : ([p2047_259_st4]).all (fun s => !isGoalW 0x303505000 s.ws) = true := by decide +kernel
def p2047_259_lb4 : List St := ([p2047_259_st4]).flatMap (kidsLB 0xffffff000 0xffffffffffffffffffffffffffffffff 0x820820820820820 9)
def p2047_259_lu4 : List St := ([p2047_259_st4]).flatMap (kidsLU 0xffffff000 0xffffffffffffffffffffffffffffffff 0x820820820820820 9)
set_option maxHeartbeats 0 in
lemma p2047_259_rg2_4 : (p2047_259_lb4).all (fun s => !isGoalW 0x303505000 s.ws) = true := by decide +kernel
def p2047_259_lb2_4 : List St := (p2047_259_lb4).flatMap (kidsLB 0xffffff000 0xffffffffffffffffffffffffffffffff 0x820820820820820 8)
def p2047_259_lu2_4 : List St := (p2047_259_lb4).flatMap (kidsLU 0xffffff000 0xffffffffffffffffffffffffffffffff 0x820820820820820 8)
lemma p2047_259_b4_0 : ((p2047_259_lb2_4).take 282).all p2047_259_fb2 = true := by decide +kernel
lemma p2047_259_b4_1 : (((p2047_259_lb2_4).drop 282).take 282).all p2047_259_fb2 = true := by decide +kernel
lemma p2047_259_b4_2 : ((p2047_259_lb2_4).drop 564).all p2047_259_fb2 = true := by decide +kernel
lemma p2047_259_v4_0 : (p2047_259_lu2_4).all p2047_259_fu2 = true := by decide +kernel
lemma p2047_259_u4_0 : ((p2047_259_lu4).take 3).all p2047_259_fu = true := by decide +kernel
lemma p2047_259_u4_1 : (((p2047_259_lu4).drop 3).take 3).all p2047_259_fu = true := by decide +kernel
lemma p2047_259_u4_2 : (((p2047_259_lu4).drop 6).take 3).all p2047_259_fu = true := by decide +kernel
lemma p2047_259_u4_3 : ((p2047_259_lu4).drop 9).all p2047_259_fu = true := by decide +kernel
lemma p2047_259_rt4 : ([p2047_259_st4]).all p2047_259_fr = true := eR2 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2047_259_fr p2047_259_fb p2047_259_fu [p2047_259_st4] p2047_259_lb4 p2047_259_lu4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_259_rg4 (eR2 0xffffff000 0x303505000 0xcfcafa000 0xffffffffffffffffffffffffffffffff 0x820820820820820 6 8 9 13 12 p2047_259_fb p2047_259_fb2 p2047_259_fu2 p2047_259_lb4 p2047_259_lb2_4 p2047_259_lu2_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_259_rg2_4 (aF1 (p2047_259_lb2_4) p2047_259_fb2 282 p2047_259_b4_0 (aN2 (p2047_259_lb2_4) p2047_259_fb2 282 282 564 rfl p2047_259_b4_1 p2047_259_b4_2)) p2047_259_v4_0) (aF1 (p2047_259_lu4) p2047_259_fu 3 p2047_259_u4_0 (aN2 (p2047_259_lu4) p2047_259_fu 3 3 6 rfl p2047_259_u4_1 (aN2 (p2047_259_lu4) p2047_259_fu 6 3 9 rfl p2047_259_u4_2 p2047_259_u4_3)))
lemma p2047_259 : SubRefute (pF 2047) 0xffffff000 10 13 := pS (pF 2047) p2047_259_s (bC p2047_258 (bC p2047_257 (bC p2047_256 (bC p2047_255 (bC p2047_254 (bC p2047_253 (bC p2047_252 (bC p2047_251 (bC p2047_242 (bC p2047_233 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_259_sub (aCS p2047_259_rt0 (aCS p2047_259_rt1 (aCS p2047_259_rt2 (aCS p2047_259_rt3 (aCS p2047_259_rt4 (aNL p2047_259_fr)))))))))
lemma p2047_260 : SubRefute (pF 2047) 0xbaeb8002e 7 13 := tP (pF 2047) (pF 2047) 0xbaeb8002e 7 7 (by decide +kernel) (by decide +kernel) p2047_8
lemma p2047_261 : SubRefute (pF 2047) 0xbef00002f 7 13 := tP (pF 2047) (pF 2047) 0xbef00002f 7 7 (by decide +kernel) (by decide +kernel) p2047_147
lemma p2047_262 : SubRefute (pF 2047) 0xbaeb8002e 7 13 := tP (pF 2047) (pF 2047) 0xbaeb8002e 7 7 (by decide +kernel) (by decide +kernel) p2047_8
lemma p2047_263 : SubRefute (pF 2047) 0xbefbc002f 8 13 := uN 2047 0xbefbc002f 0x30310000e 0x8ecac0021 0xffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0xbaeb8002e,8),(0xbef00002f,8),(0x2fbc002f,8),(0xbaeb8002e,8),(0xbef00002f,8),(0x2fbc002f,8),(0xbaeb8002e,8),(0xbef00002f,8),(0x2fbc002f,8),(0xbaeb8002e,8)] (bC p2047_22 (bC p2047_153 (bC p2047_96 (bC p2047_8 (bC p2047_147 (bC p2047_92 (bC p2047_262 (bC p2047_261 (bC p2047_105 (bC p2047_260 bN)))))))))) (by decide +kernel)
lemma p2047_264 : SubRefute (pF 2047) 0x2fbef02f 8 13 := tP (pF 2047) (pF 2047) 0x2fbef02f 8 8 (by decide +kernel) (by decide +kernel) p2047_109
lemma p2047_265 : SubRefute (pF 2047) 0xbef02f02f 8 13 := tP (pF 2047) (pF 2047) 0xbef02f02f 8 8 (by decide +kernel) (by decide +kernel) p2047_175
lemma p2047_266 : SubRefute (pF 2047) 0xbefbc002f 8 13 := tP (pF 2047) (pF 2047) 0xbefbc002f 8 8 (by decide +kernel) (by decide +kernel) p2047_263
lemma p2047_267 : SubRefute (pF 2047) 0xbefbc002f 8 13 := tP (pF 2047) (pF 2047) 0xbefbc002f 8 8 (by decide +kernel) (by decide +kernel) p2047_263
def p2047_268_w0 : W := ⟨0x2f,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,0x1000001000001,0x0,0x1000001000001⟩
def p2047_268_w1 : W := ⟨0x2f000,0x7ffffffe00000000000,0xe001c0038007000e001c0038007000e001c,0x7fe3ffc600000000000,0xe001c0038007000e7fe3ffc6007000e001c,0x40000040000040,0x0,0x40000040000040⟩
def p2047_268_w2 : W := ⟨0xbc0000,0x3fff8000000000000000000,0xf001e003c007800f001e003c007800f001e0,0x3f0f8000000000000000000,0xf001e003c00783f0f81e003c007800f001e0,0x1000001000,0x0,0x1000001000⟩
def p2047_268_w3 : W := ⟨0x2f000000,0xfffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000e00,0xe3ffc7fc0000000000000000000000,0x7000e00e3ffc7fc7000e001c0038007000e00,0x0,0x0,0x0⟩
def p2047_268_w4 : W := ⟨0xbc0000000,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0x40000040000,0x0,0x40000040000⟩
def p2047_268_w5 : W := ⟨0x41041001,0x1fffc0000000fffe00000000000,0x8109021204240848109021204240848109021,0x1bf780000000dfbc00000000000,0x81090212043bf788109021dfbc40848109021,0x0,0x0,0x0⟩
def p2047_268_w6 : W := ⟨0x82082002,0xfffe00000000000000000000007fff,0x10222044408881110222044408881110222044,0xbf7600000000000000000000005fbb,0x10222044bf7681110222044408881110225fbb,0x0,0x0,0x0⟩
def p2047_268_w7 : W := ⟨0x104104004,0x7fff00000003fffffff00000003fff8000,0x1000200040008001000200040008001000200,0x7dff00000003efffdff00000003eff8000,0x1007dff04000803efffdff04000803eff8200,0x0,0x0,0x0⟩
def p2047_268_w8 : W := ⟨0x208208008,0x3fff80000000000000000000001fffc0000000,0x2440488091012202440488091012202440488,0x3dbb80000000000000000000001eddc0000000,0x3dbb84880910122024404880911eddc2440488,0x0,0x0,0x0⟩
def p2047_268_iw : List W := [p2047_268_w0,p2047_268_w1,p2047_268_w2,p2047_268_w3,p2047_268_w4,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]
lemma p2047_268_s : cN (pF 2047) 0xbefbef02f 0x30310500e 0x8ecaea021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0xbefbef000,9),(0xbefbc002f,9),(0xbef02f02f,9),(0x2fbef02f,9),(0xbefbef000,9),(0xbefbc002f,9),(0xbef02f02f,9),(0x2fbef02f,9),(0xbefbef000,9),(0xbefbc002f,9)] p2047_268_iw = true := by decide +kernel
def p2047_268_r : List St := (((p2047_268_iw).sublists.filter (oR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_268_fr : St → Bool := fun s => !nF 0xbefbef02f 0x30310500e 0x8ecaea021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2047_268_st0 : St := ⟨0,0x820860820860820,[p2047_268_w0,p2047_268_w1,p2047_268_w2,p2047_268_w3,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]⟩
def p2047_268_st1 : St := ⟨0,0x820820820820820,[p2047_268_w0,p2047_268_w1,p2047_268_w2,p2047_268_w4,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]⟩
def p2047_268_st2 : St := ⟨0,0x820821820821820,[p2047_268_w0,p2047_268_w1,p2047_268_w3,p2047_268_w4,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]⟩
def p2047_268_st3 : St := ⟨0,0x860820860820860,[p2047_268_w0,p2047_268_w2,p2047_268_w3,p2047_268_w4,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]⟩
def p2047_268_st4 : St := ⟨0,0x821820821820821,[p2047_268_w1,p2047_268_w2,p2047_268_w3,p2047_268_w4,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]⟩
def p2047_268_st5 : St := ⟨0,0x820820820820820,[p2047_268_w0,p2047_268_w1,p2047_268_w2,p2047_268_w3,p2047_268_w4,p2047_268_w5,p2047_268_w6,p2047_268_w7,p2047_268_w8]⟩
def p2047_268_rl : List St := [p2047_268_st0,p2047_268_st1,p2047_268_st2,p2047_268_st3,p2047_268_st4,p2047_268_st5]
lemma p2047_268_sub : (p2047_268_r).all (fun s => (p2047_268_rl).contains s) = true := by decide +kernel
def p2047_268_fb : St → Bool := fun s => !nF 0xbefbef02f 0x30310500e 0x8ecaea021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_268_fu : St → Bool := fun s => !nF 0xbefbef02f 0x30310500e 0x8ecaea021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
lemma p2047_268_rt0 : ([p2047_268_st0]).all p2047_268_fr = true := by decide +kernel
lemma p2047_268_rt1 : ([p2047_268_st1]).all p2047_268_fr = true := by decide +kernel
lemma p2047_268_rg2 : ([p2047_268_st2]).all (fun s => !isGoalW 0x30310500e s.ws) = true := by decide +kernel
def p2047_268_lb2 : List St := ([p2047_268_st2]).flatMap (kidsLB 0xbefbef02f 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
def p2047_268_lu2 : List St := ([p2047_268_st2]).flatMap (kidsLU 0xbefbef02f 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
lemma p2047_268_b2_0 : ((p2047_268_lb2).take 13).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_b2_1 : (((p2047_268_lb2).drop 13).take 13).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_b2_2 : ((p2047_268_lb2).drop 26).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_u2_0 : ((p2047_268_lu2).take 2).all p2047_268_fu = true := by decide +kernel
lemma p2047_268_u2_1 : (((p2047_268_lu2).drop 2).take 2).all p2047_268_fu = true := by decide +kernel
lemma p2047_268_u2_2 : ((p2047_268_lu2).drop 4).all p2047_268_fu = true := by decide +kernel
lemma p2047_268_rt2 : ([p2047_268_st2]).all p2047_268_fr = true := eR2 0xbefbef02f 0x30310500e 0x8ecaea021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2047_268_fr p2047_268_fb p2047_268_fu [p2047_268_st2] p2047_268_lb2 p2047_268_lu2 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_268_rg2 (aF1 (p2047_268_lb2) p2047_268_fb 13 p2047_268_b2_0 (aN2 (p2047_268_lb2) p2047_268_fb 13 13 26 rfl p2047_268_b2_1 p2047_268_b2_2)) (aF1 (p2047_268_lu2) p2047_268_fu 2 p2047_268_u2_0 (aN2 (p2047_268_lu2) p2047_268_fu 2 2 4 rfl p2047_268_u2_1 p2047_268_u2_2))
lemma p2047_268_rt3 : ([p2047_268_st3]).all p2047_268_fr = true := by decide +kernel
lemma p2047_268_rt4 : ([p2047_268_st4]).all p2047_268_fr = true := by decide +kernel
lemma p2047_268_rg5 : ([p2047_268_st5]).all (fun s => !isGoalW 0x30310500e s.ws) = true := by decide +kernel
def p2047_268_lb5 : List St := ([p2047_268_st5]).flatMap (kidsLB 0xbefbef02f 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
def p2047_268_lu5 : List St := ([p2047_268_st5]).flatMap (kidsLU 0xbefbef02f 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
lemma p2047_268_b5_0 : ((p2047_268_lb5).take 12).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_b5_1 : (((p2047_268_lb5).drop 12).take 12).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_b5_2 : (((p2047_268_lb5).drop 24).take 12).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_b5_3 : ((p2047_268_lb5).drop 36).all p2047_268_fb = true := by decide +kernel
lemma p2047_268_u5_0 : ((p2047_268_lu5).take 4).all p2047_268_fu = true := by decide +kernel
lemma p2047_268_u5_1 : (((p2047_268_lu5).drop 4).take 4).all p2047_268_fu = true := by decide +kernel
lemma p2047_268_u5_2 : ((p2047_268_lu5).drop 8).all p2047_268_fu = true := by decide +kernel
lemma p2047_268_rt5 : ([p2047_268_st5]).all p2047_268_fr = true := eR2 0xbefbef02f 0x30310500e 0x8ecaea021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2047_268_fr p2047_268_fb p2047_268_fu [p2047_268_st5] p2047_268_lb5 p2047_268_lu5 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_268_rg5 (aF1 (p2047_268_lb5) p2047_268_fb 12 p2047_268_b5_0 (aN2 (p2047_268_lb5) p2047_268_fb 12 12 24 rfl p2047_268_b5_1 (aN2 (p2047_268_lb5) p2047_268_fb 24 12 36 rfl p2047_268_b5_2 p2047_268_b5_3))) (aF1 (p2047_268_lu5) p2047_268_fu 4 p2047_268_u5_0 (aN2 (p2047_268_lu5) p2047_268_fu 4 4 8 rfl p2047_268_u5_1 p2047_268_u5_2))
lemma p2047_268 : SubRefute (pF 2047) 0xbefbef02f 10 13 := pS (pF 2047) p2047_268_s (bC p2047_256 (bC p2047_267 (bC p2047_175 (bC p2047_109 (bC p2047_253 (bC p2047_266 (bC p2047_265 (bC p2047_264 (bC p2047_242 (bC p2047_263 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_268_sub (aCS p2047_268_rt0 (aCS p2047_268_rt1 (aCS p2047_268_rt2 (aCS p2047_268_rt3 (aCS p2047_268_rt4 (aCS p2047_268_rt5 (aNL p2047_268_fr))))))))))
lemma p2047_269 : SubRefute (pF 2047) 0xdb6d80036 7 13 := tP (pF 2047) (pF 2047) 0xdb6d80036 7 7 (by decide +kernel) (by decide +kernel) p2047_13
lemma p2047_270 : SubRefute (pF 2047) 0x37dc0037 7 13 := tP (pF 2047) (pF 2047) 0x37dc0037 7 7 (by decide +kernel) (by decide +kernel) p2047_94
lemma p2047_271 : SubRefute (pF 2047) 0xdb6d80036 7 13 := tP (pF 2047) (pF 2047) 0xdb6d80036 7 7 (by decide +kernel) (by decide +kernel) p2047_13
lemma p2047_272 : SubRefute (pF 2047) 0xdf7dc0037 8 13 := uN 2047 0xdf7dc0037 0x103500016 0xcf48c0021 0xffffffffffffffffffffffff 0x820820820820820 0x820820820820820 8 [(0xdb6d80036,8),(0xdf7000037,8),(0x37dc0037,8),(0xdb6d80036,8),(0xdf7000037,8),(0x37dc0037,8),(0xdb6d80036,8),(0xdf7000037,8),(0x37dc0037,8),(0xdb6d80036,8)] (bC p2047_23 (bC p2047_154 (bC p2047_97 (bC p2047_13 (bC p2047_151 (bC p2047_94 (bC p2047_271 (bC p2047_178 (bC p2047_270 (bC p2047_269 bN)))))))))) (by decide +kernel)
lemma p2047_273 : SubRefute (pF 2047) 0x37df7037 8 13 := tP (pF 2047) (pF 2047) 0x37df7037 8 8 (by decide +kernel) (by decide +kernel) p2047_124
lemma p2047_274 : SubRefute (pF 2047) 0xdf7037037 8 13 := tP (pF 2047) (pF 2047) 0xdf7037037 8 8 (by decide +kernel) (by decide +kernel) p2047_181
lemma p2047_275 : SubRefute (pF 2047) 0xdf7dc0037 8 13 := tP (pF 2047) (pF 2047) 0xdf7dc0037 8 8 (by decide +kernel) (by decide +kernel) p2047_272
lemma p2047_276 : SubRefute (pF 2047) 0xdf7dc0037 8 13 := tP (pF 2047) (pF 2047) 0xdf7dc0037 8 8 (by decide +kernel) (by decide +kernel) p2047_272
def p2047_277_w0 : W := ⟨0x37,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,0x1000001000001,0x0,0x1000001000001⟩
def p2047_277_w1 : W := ⟨0x37000,0x7ffffffe00000000000,0xe001c0038007000e001c0038007000e001c,0x7fe3ffc600000000000,0xe001c0038007000e7fe3ffc6007000e001c,0x40000040000040,0x0,0x40000040000040⟩
def p2047_277_w2 : W := ⟨0xdc0000,0x1fffffff8000000000000000000,0x7000e001c0038007000e001c0038007000e0,0x1fc7ff8f8000000000000000000,0x7000e001c1fc7ff8f80e001c0038007000e0,0x1000001000,0x0,0x1000001000⟩
def p2047_277_w3 : W := ⟨0x37000000,0x7ffffffe00000000000000000000000000,0x38007000e001c0038007000e001c003800700,0x78fff1fe00000000000000000000000000,0x38078fff1fe1c0038007000e001c003800700,0x0,0x0,0x0⟩
def p2047_277_w4 : W := ⟨0xdc0000000,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,0x40000040000,0x0,0x40000040000⟩
def p2047_277_w5 : W := ⟨0x41041001,0xfffe00000000000fffe00000000000,0x4108821104220844108821104220844108821,0xefbc00000000000efbc00000000000,0x4108821efbc20844108821efbc20844108821,0x0,0x0,0x0⟩
def p2047_277_w6 : W := ⟨0x82082002,0x7fff000000000000000000000000007fff,0x8221044208841108221044208841108221044,0x6fbb000000000000000000000000006fbb,0x8226fbb208841108221044208841108226fbb,0x0,0x0,0x0⟩
def p2047_277_w7 : W := ⟨0x104104004,0x3fff800000000003fffffff00000003fff8000,0x800100020004000800100020004000800100,0x3f7f800000000003f7ffeff00000003f7f8000,0x3f7f810002000403f7ffeff02000403f7f8100,0x0,0x0,0x0⟩
def p2047_277_w8 : W := ⟨0x410410010,0x1fffc00000000001fffc0000000,0x11042208441088211042208441088211042208,0x177dc0000000000177dc0000000,0x11042208441177dd1042208441177dd1042208,0x0,0x0,0x0⟩
def p2047_277_iw : List W := [p2047_277_w0,p2047_277_w1,p2047_277_w2,p2047_277_w3,p2047_277_w4,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]
lemma p2047_277_s : cN (pF 2047) 0xdf7df7037 0x103505016 0xcf48f2021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0xdf7df7000,9),(0xdf7dc0037,9),(0xdf7037037,9),(0x37df7037,9),(0xdf7df7000,9),(0xdf7dc0037,9),(0xdf7037037,9),(0x37df7037,9),(0xdf7df7000,9),(0xdf7dc0037,9)] p2047_277_iw = true := by decide +kernel
def p2047_277_r : List St := (((p2047_277_iw).sublists.filter (oR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_277_fr : St → Bool := fun s => !nF 0xdf7df7037 0x103505016 0xcf48f2021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2047_277_st0 : St := ⟨0,0x820860820860820,[p2047_277_w0,p2047_277_w1,p2047_277_w2,p2047_277_w3,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]⟩
def p2047_277_st1 : St := ⟨0,0x820820820820820,[p2047_277_w0,p2047_277_w1,p2047_277_w2,p2047_277_w4,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]⟩
def p2047_277_st2 : St := ⟨0,0x820821820821820,[p2047_277_w0,p2047_277_w1,p2047_277_w3,p2047_277_w4,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]⟩
def p2047_277_st3 : St := ⟨0,0x860820860820860,[p2047_277_w0,p2047_277_w2,p2047_277_w3,p2047_277_w4,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]⟩
def p2047_277_st4 : St := ⟨0,0x821820821820821,[p2047_277_w1,p2047_277_w2,p2047_277_w3,p2047_277_w4,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]⟩
def p2047_277_st5 : St := ⟨0,0x820820820820820,[p2047_277_w0,p2047_277_w1,p2047_277_w2,p2047_277_w3,p2047_277_w4,p2047_277_w5,p2047_277_w6,p2047_277_w7,p2047_277_w8]⟩
def p2047_277_rl : List St := [p2047_277_st0,p2047_277_st1,p2047_277_st2,p2047_277_st3,p2047_277_st4,p2047_277_st5]
lemma p2047_277_sub : (p2047_277_r).all (fun s => (p2047_277_rl).contains s) = true := by decide +kernel
def p2047_277_fb : St → Bool := fun s => !nF 0xdf7df7037 0x103505016 0xcf48f2021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_277_fu : St → Bool := fun s => !nF 0xdf7df7037 0x103505016 0xcf48f2021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
lemma p2047_277_rg0 : ([p2047_277_st0]).all (fun s => !isGoalW 0x103505016 s.ws) = true := by decide +kernel
def p2047_277_lb0 : List St := ([p2047_277_st0]).flatMap (kidsLB 0xdf7df7037 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
def p2047_277_lu0 : List St := ([p2047_277_st0]).flatMap (kidsLU 0xdf7df7037 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
lemma p2047_277_b0_0 : ((p2047_277_lb0).take 13).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_b0_1 : (((p2047_277_lb0).drop 13).take 13).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_b0_2 : ((p2047_277_lb0).drop 26).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_u0_0 : ((p2047_277_lu0).take 2).all p2047_277_fu = true := by decide +kernel
lemma p2047_277_u0_1 : (((p2047_277_lu0).drop 2).take 2).all p2047_277_fu = true := by decide +kernel
lemma p2047_277_u0_2 : ((p2047_277_lu0).drop 4).all p2047_277_fu = true := by decide +kernel
lemma p2047_277_rt0 : ([p2047_277_st0]).all p2047_277_fr = true := eR2 0xdf7df7037 0x103505016 0xcf48f2021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2047_277_fr p2047_277_fb p2047_277_fu [p2047_277_st0] p2047_277_lb0 p2047_277_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_277_rg0 (aF1 (p2047_277_lb0) p2047_277_fb 13 p2047_277_b0_0 (aN2 (p2047_277_lb0) p2047_277_fb 13 13 26 rfl p2047_277_b0_1 p2047_277_b0_2)) (aF1 (p2047_277_lu0) p2047_277_fu 2 p2047_277_u0_0 (aN2 (p2047_277_lu0) p2047_277_fu 2 2 4 rfl p2047_277_u0_1 p2047_277_u0_2))
lemma p2047_277_rt1 : ([p2047_277_st1]).all p2047_277_fr = true := by decide +kernel
lemma p2047_277_rt2 : ([p2047_277_st2]).all p2047_277_fr = true := by decide +kernel
lemma p2047_277_rt3 : ([p2047_277_st3]).all p2047_277_fr = true := by decide +kernel
lemma p2047_277_rt4 : ([p2047_277_st4]).all p2047_277_fr = true := by decide +kernel
lemma p2047_277_rg5 : ([p2047_277_st5]).all (fun s => !isGoalW 0x103505016 s.ws) = true := by decide +kernel
def p2047_277_lb5 : List St := ([p2047_277_st5]).flatMap (kidsLB 0xdf7df7037 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
def p2047_277_lu5 : List St := ([p2047_277_st5]).flatMap (kidsLU 0xdf7df7037 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
lemma p2047_277_b5_0 : ((p2047_277_lb5).take 12).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_b5_1 : (((p2047_277_lb5).drop 12).take 12).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_b5_2 : (((p2047_277_lb5).drop 24).take 12).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_b5_3 : ((p2047_277_lb5).drop 36).all p2047_277_fb = true := by decide +kernel
lemma p2047_277_u5_0 : ((p2047_277_lu5).take 4).all p2047_277_fu = true := by decide +kernel
lemma p2047_277_u5_1 : (((p2047_277_lu5).drop 4).take 4).all p2047_277_fu = true := by decide +kernel
lemma p2047_277_u5_2 : ((p2047_277_lu5).drop 8).all p2047_277_fu = true := by decide +kernel
lemma p2047_277_rt5 : ([p2047_277_st5]).all p2047_277_fr = true := eR2 0xdf7df7037 0x103505016 0xcf48f2021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2047_277_fr p2047_277_fb p2047_277_fu [p2047_277_st5] p2047_277_lb5 p2047_277_lu5 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_277_rg5 (aF1 (p2047_277_lb5) p2047_277_fb 12 p2047_277_b5_0 (aN2 (p2047_277_lb5) p2047_277_fb 12 12 24 rfl p2047_277_b5_1 (aN2 (p2047_277_lb5) p2047_277_fb 24 12 36 rfl p2047_277_b5_2 p2047_277_b5_3))) (aF1 (p2047_277_lu5) p2047_277_fu 4 p2047_277_u5_0 (aN2 (p2047_277_lu5) p2047_277_fu 4 4 8 rfl p2047_277_u5_1 p2047_277_u5_2))
lemma p2047_277 : SubRefute (pF 2047) 0xdf7df7037 10 13 := pS (pF 2047) p2047_277_s (bC p2047_257 (bC p2047_276 (bC p2047_181 (bC p2047_124 (bC p2047_254 (bC p2047_275 (bC p2047_274 (bC p2047_273 (bC p2047_251 (bC p2047_272 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_277_sub (aCS p2047_277_rt0 (aCS p2047_277_rt1 (aCS p2047_277_rt2 (aCS p2047_277_rt3 (aCS p2047_277_rt4 (aCS p2047_277_rt5 (aNL p2047_277_fr))))))))))
lemma p2047_278 : SubRefute (pF 2047) 0x3befb03b 8 13 := tP (pF 2047) (pF 2047) 0x3befb03b 8 8 (by decide +kernel) (by decide +kernel) p2047_128
lemma p2047_279 : SubRefute (pF 2047) 0x659019 5 13 := uN 2047 0x659019 0x401018 0x258001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_280 : SubRefute (pF 2047) 0x6db01b 5 13 := uN 2047 0x6db01b 0x40101a 0x2da001 0x7ffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_281 : SubRefute (pF 2047) 0xe79039 5 13 := uN 2047 0xe79039 0x401018 0xa78021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_282 : SubRefute (pF 2047) 0xefb03b 6 13 := uN 2047 0xefb03b 0x40101a 0xafa021 0x3ffffffffffff 0x20820820 0x20820820 6 [(0xe79039,6),(0xcf3033,6),(0x6db01b,6),(0x659019,6),(0x4d3013,6)] (bC p2047_281 (bC p2047_111 (bC p2047_280 (bC p2047_279 (bC p2047_110 bN))))) (by decide +kernel)
lemma p2047_283 : SubRefute (pF 2047) 0x640019019 5 13 := uN 2047 0x640019019 0x200001018 0x440018001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_284 : SubRefute (pF 2047) 0x6c001b01b 5 13 := uN 2047 0x6c001b01b 0x20000101a 0x4c001a001 0x7ffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_285 : SubRefute (pF 2047) 0xe40039039 5 13 := uN 2047 0xe40039039 0x200001018 0xc40038021 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_286 : SubRefute (pF 2047) 0xec003b03b 6 13 := uN 2047 0xec003b03b 0x20000101a 0xcc003a021 0x3ffffffffffff 0x20820820 0x20820820 6 [(0xe40039039,6),(0xac002b02b,6),(0x6c001b01b,6),(0x640019019,6),(0x2c000b00b,6)] (bC p2047_285 (bC p2047_158 (bC p2047_284 (bC p2047_283 (bC p2047_157 bN))))) (by decide +kernel)
lemma p2047_287 : SubRefute (pF 2047) 0x6c06c001b 5 13 := uN 2047 0x6c06c001b 0x20040001a 0x4c02c0001 0x7ffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2047_288 : SubRefute (pF 2047) 0xec0ec003b 6 13 := uN 2047 0xec0ec003b 0x20040001a 0xcc0ac0021 0x3ffffffffffff 0x820 0x81f 6 [(0xe80e8003a,7),(0x6c06c001b,6)] (bC p2047_16 (bC p2047_287 bN)) (by decide +kernel)
lemma p2047_289 : SubRefute (pF 2047) 0x640659019 6 13 := uN 2047 0x640659019 0x200401018 0x440258001 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2047_290 : SubRefute (pF 2047) 0xe40e79039 6 13 := uN 2047 0xe40e79039 0x200401018 0xc40a78021 0x7fffffffffffff 0x20820820 0x2082081f 6 [(0x640659019,7),(0xe40039039,6),(0x640019019,6),(0xe79039,6),(0x659019,6)] (bC p2047_289 (bC p2047_285 (bC p2047_283 (bC p2047_281 (bC p2047_279 bN))))) (by decide +kernel)
lemma p2047_291 : SubRefute (pF 2047) 0xe80eba03a 6 13 := uN 2047 0xe80eba03a 0x20040001a 0xc80aba020 0x7fffffffffffff 0x20 0x1f 6 [(0xe80e8003a,7)] (bC p2047_16 bN) (by decide +kernel)
lemma p2047_292 : SubRefute (pF 2047) 0xefb03b 6 13 := tP (pF 2047) (pF 2047) 0xefb03b 6 6 (by decide +kernel) (by decide +kernel) p2047_282
lemma p2047_293 : SubRefute (pF 2047) 0xec003b03b 6 13 := tP (pF 2047) (pF 2047) 0xec003b03b 6 6 (by decide +kernel) (by decide +kernel) p2047_286
lemma p2047_294 : SubRefute (pF 2047) 0xec0ec003b 6 13 := tP (pF 2047) (pF 2047) 0xec0ec003b 6 6 (by decide +kernel) (by decide +kernel) p2047_288
lemma p2047_295 : SubRefute (pF 2047) 0xe40e79039 6 13 := tP (pF 2047) (pF 2047) 0xe40e79039 6 6 (by decide +kernel) (by decide +kernel) p2047_290
lemma p2047_296 : SubRefute (pF 2047) 0xe80eba03a 6 13 := tP (pF 2047) (pF 2047) 0xe80eba03a 6 6 (by decide +kernel) (by decide +kernel) p2047_291
lemma p2047_297 : SubRefute (pF 2047) 0xec0efb03b 8 13 := uN 2047 0xec0efb03b 0x20040101a 0xcc0afa021 0xfffffffffffffffffffff 0x820820820820820 0x861861861861861 8 [(0xe80eba03a,7),(0xe40e79039,7),(0xec0ec003b,7),(0xec003b03b,7),(0xefb03b,7),(0xe80eba03a,7),(0xe40e79039,7),(0xec0ec003b,7),(0xec003b03b,7),(0xefb03b,7)] (bC p2047_296 (bC p2047_295 (bC p2047_294 (bC p2047_293 (bC p2047_292 (bC p2047_291 (bC p2047_290 (bC p2047_288 (bC p2047_286 (bC p2047_282 bN)))))))))) (by decide +kernel)
lemma p2047_298 : SubRefute (pF 2047) 0xefb03b03b 8 13 := tP (pF 2047) (pF 2047) 0xefb03b03b 8 8 (by decide +kernel) (by decide +kernel) p2047_184
lemma p2047_299 : SubRefute (pF 2047) 0xec0efb03b 8 13 := tP (pF 2047) (pF 2047) 0xec0efb03b 8 8 (by decide +kernel) (by decide +kernel) p2047_297
lemma p2047_300 : SubRefute (pF 2047) 0xefbefb03b 10 13 := uN 2047 0xefbefb03b 0x20340101a 0xcf8afa021 0xffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861820820 10 [(0xefbec003b,10),(0xefbec003b,10),(0xefbec003b,10),(0xefbec003b,10),(0xefb03b03b,9),(0xec0efb03b,9),(0x3befb03b,9),(0xefb03b03b,9),(0xec0efb03b,9),(0x3befb03b,9)] (bC p2047_218 (bC p2047_217 (bC p2047_216 (bC p2047_215 (bC p2047_184 (bC p2047_299 (bC p2047_128 (bC p2047_298 (bC p2047_297 (bC p2047_278 bN)))))))))) (by decide +kernel)
lemma p2047_301 : SubRefute (pF 2047) 0xf7df4003d 8 13 := tP (pF 2047) (pF 2047) 0xf7df4003d 8 8 (by decide +kernel) (by decide +kernel) p2047_211
lemma p2047_302 : SubRefute (pF 2047) 0x3df7d03d 8 13 := tP (pF 2047) (pF 2047) 0x3df7d03d 8 8 (by decide +kernel) (by decide +kernel) p2047_135
lemma p2047_303 : SubRefute (pF 2047) 0xf7d03d03d 8 13 := tP (pF 2047) (pF 2047) 0xf7d03d03d 8 8 (by decide +kernel) (by decide +kernel) p2047_188
lemma p2047_304 : SubRefute (pF 2047) 0xf7df4003d 8 13 := tP (pF 2047) (pF 2047) 0xf7df4003d 8 8 (by decide +kernel) (by decide +kernel) p2047_211
def p2047_305_w0 : W := ⟨0x3d,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,0x1000001000001,0x0,0x1000001000001⟩
def p2047_305_w1 : W := ⟨0x3d000,0x7ffffffe00000000000,0xe001c0038007000e001c0038007000e001c,0x7fe3ffc600000000000,0xe001c0038007000e7fe3ffc6007000e001c,0x40000040000040,0x0,0x40000040000040⟩
def p2047_305_w2 : W := ⟨0xf40000,0x1fffffff8000000000000000000,0x7000e001c0038007000e001c0038007000e0,0x1fc7ff8f8000000000000000000,0x7000e001c1fc7ff8f80e001c0038007000e0,0x1000001000,0x0,0x1000001000⟩
def p2047_305_w3 : W := ⟨0x3d000000,0xfffe00000000000000000000000000,0x7800f001e003c007800f001e003c007800f00,0xe1fe00000000000000000000000000,0x7800f00e1fe3c007800f001e003c007800f00,0x0,0x0,0x0⟩
def p2047_305_w4 : W := ⟨0xf40000000,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0x40000040000,0x0,0x40000040000⟩
def p2047_305_w5 : W := ⟨0x41041001,0xfffe00000000000fffe00000000000,0x8109021204240848109021204240848109021,0xdfbc00000000000dfbc00000000000,0x8109021dfbc40848109021dfbc40848109021,0x0,0x0,0x0⟩
def p2047_305_w6 : W := ⟨0x104104004,0x7fff00000003fffffff000000000007fff,0x800100020004000800100020004000800100,0x7eff00000003f7ffeff000000000007eff,0x807eff02000403f7ffeff020004000807eff,0x0,0x0,0x0⟩
def p2047_305_w7 : W := ⟨0x208208008,0x3fff800000000000000000000000003fff8000,0x1220244048809101220244048809101220244,0x3edd800000000000000000000000003edd8000,0x3edd824404880910122024404880913edd8244,0x0,0x0,0x0⟩
def p2047_305_w8 : W := ⟨0x410410010,0x1fffc00000000001fffc0000000,0x12042408481090212042408481090212042408,0x16fdc000000000016fdc0000000,0x1204240848116fdd204240848116fdd2042408,0x0,0x0,0x0⟩
def p2047_305_iw : List W := [p2047_305_w0,p2047_305_w1,p2047_305_w2,p2047_305_w3,p2047_305_w4,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]
lemma p2047_305_s : cN (pF 2047) 0xf7df7d03d 0x30150501c 0xc7ca78021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0xf7df7d000,9),(0xf7df4003d,9),(0xf7d03d03d,9),(0x3df7d03d,9),(0xf7df7d000,9),(0xf7df4003d,9),(0xf7d03d03d,9),(0x3df7d03d,9),(0xf7df7d000,9),(0xf7df4003d,9)] p2047_305_iw = true := by decide +kernel
def p2047_305_r : List St := (((p2047_305_iw).sublists.filter (oR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_305_fr : St → Bool := fun s => !nF 0xf7df7d03d 0x30150501c 0xc7ca78021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2047_305_st0 : St := ⟨0,0x820860820860820,[p2047_305_w0,p2047_305_w1,p2047_305_w2,p2047_305_w3,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]⟩
def p2047_305_st1 : St := ⟨0,0x820820820820820,[p2047_305_w0,p2047_305_w1,p2047_305_w2,p2047_305_w4,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]⟩
def p2047_305_st2 : St := ⟨0,0x820821820821820,[p2047_305_w0,p2047_305_w1,p2047_305_w3,p2047_305_w4,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]⟩
def p2047_305_st3 : St := ⟨0,0x860820860820860,[p2047_305_w0,p2047_305_w2,p2047_305_w3,p2047_305_w4,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]⟩
def p2047_305_st4 : St := ⟨0,0x821820821820821,[p2047_305_w1,p2047_305_w2,p2047_305_w3,p2047_305_w4,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]⟩
def p2047_305_st5 : St := ⟨0,0x820820820820820,[p2047_305_w0,p2047_305_w1,p2047_305_w2,p2047_305_w3,p2047_305_w4,p2047_305_w5,p2047_305_w6,p2047_305_w7,p2047_305_w8]⟩
def p2047_305_rl : List St := [p2047_305_st0,p2047_305_st1,p2047_305_st2,p2047_305_st3,p2047_305_st4,p2047_305_st5]
lemma p2047_305_sub : (p2047_305_r).all (fun s => (p2047_305_rl).contains s) = true := by decide +kernel
def p2047_305_fb : St → Bool := fun s => !nF 0xf7df7d03d 0x30150501c 0xc7ca78021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2047_305_fu : St → Bool := fun s => !nF 0xf7df7d03d 0x30150501c 0xc7ca78021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
lemma p2047_305_rt0 : ([p2047_305_st0]).all p2047_305_fr = true := by decide +kernel
lemma p2047_305_rt1 : ([p2047_305_st1]).all p2047_305_fr = true := by decide +kernel
lemma p2047_305_rt2 : ([p2047_305_st2]).all p2047_305_fr = true := by decide +kernel
lemma p2047_305_rt3 : ([p2047_305_st3]).all p2047_305_fr = true := by decide +kernel
lemma p2047_305_rt4 : ([p2047_305_st4]).all p2047_305_fr = true := by decide +kernel
lemma p2047_305_rg5 : ([p2047_305_st5]).all (fun s => !isGoalW 0x30150501c s.ws) = true := by decide +kernel
def p2047_305_lb5 : List St := ([p2047_305_st5]).flatMap (kidsLB 0xf7df7d03d 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
def p2047_305_lu5 : List St := ([p2047_305_st5]).flatMap (kidsLU 0xf7df7d03d 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
lemma p2047_305_b5_0 : ((p2047_305_lb5).take 14).all p2047_305_fb = true := by decide +kernel
lemma p2047_305_b5_1 : (((p2047_305_lb5).drop 14).take 14).all p2047_305_fb = true := by decide +kernel
lemma p2047_305_b5_2 : (((p2047_305_lb5).drop 28).take 14).all p2047_305_fb = true := by decide +kernel
lemma p2047_305_b5_3 : ((p2047_305_lb5).drop 42).all p2047_305_fb = true := by decide +kernel
lemma p2047_305_u5_0 : ((p2047_305_lu5).take 4).all p2047_305_fu = true := by decide +kernel
lemma p2047_305_u5_1 : (((p2047_305_lu5).drop 4).take 4).all p2047_305_fu = true := by decide +kernel
lemma p2047_305_u5_2 : ((p2047_305_lu5).drop 8).all p2047_305_fu = true := by decide +kernel
lemma p2047_305_rt5 : ([p2047_305_st5]).all p2047_305_fr = true := eR2 0xf7df7d03d 0x30150501c 0xc7ca78021 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2047_305_fr p2047_305_fb p2047_305_fu [p2047_305_st5] p2047_305_lb5 p2047_305_lu5 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_305_rg5 (aF1 (p2047_305_lb5) p2047_305_fb 14 p2047_305_b5_0 (aN2 (p2047_305_lb5) p2047_305_fb 14 14 28 rfl p2047_305_b5_1 (aN2 (p2047_305_lb5) p2047_305_fb 28 14 42 rfl p2047_305_b5_2 p2047_305_b5_3))) (aF1 (p2047_305_lu5) p2047_305_fu 4 p2047_305_u5_0 (aN2 (p2047_305_lu5) p2047_305_fu 4 4 8 rfl p2047_305_u5_1 p2047_305_u5_2))
lemma p2047_305 : SubRefute (pF 2047) 0xf7df7d03d 10 13 := pS (pF 2047) p2047_305_s (bC p2047_258 (bC p2047_211 (bC p2047_188 (bC p2047_135 (bC p2047_255 (bC p2047_304 (bC p2047_303 (bC p2047_302 (bC p2047_252 (bC p2047_301 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_305_sub (aCS p2047_305_rt0 (aCS p2047_305_rt1 (aCS p2047_305_rt2 (aCS p2047_305_rt3 (aCS p2047_305_rt4 (aCS p2047_305_rt5 (aNL p2047_305_fr))))))))))
lemma p2047_306 : SubRefute (pF 2047) 0xfbefbe03e 10 13 := tP (pF 2047) (pF 2047) 0xfbefbe03e 10 10 (by decide +kernel) (by decide +kernel) p2047_57
def p2047_307_w0 : W := ⟨0x3f,0xffffffffffffffffff,0xc00030000c00030000c00030000c00030000c00030000c0003,0xffff3fffcffff3fffc,0xc00030000c00030000c00030000c0003ffff3fffcffff3fffc,0x40000000,0x0,0x40000000⟩
def p2047_307_w1 : W := ⟨0x3f000,0xfffffffff000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c,0xfff0fffc3000000000000000000,0xf0003c000f0003c000f0003cfff0fffc3000f0003c000f0003c,0x1000000000,0x0,0x1000000000⟩
def p2047_307_w2 : W := ⟨0xfc0000,0xfffffffff000000000000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c0,0xff0fffc3f000000000000000000000000000,0xf0003c000f0003c0ff0fffc3f00f0003c000f0003c000f0003c0,0x40000000000,0x0,0x40000000000⟩
def p2047_307_w3 : W := ⟨0x3f000000,0xfffffffff000000000000000000000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c00,0xf0fffc3ff000000000000000000000000000000000000,0xf0003c00f0fffc3ff0f0003c000f0003c000f0003c000f0003c00,0x0,0x0,0x0⟩
def p2047_307_w4 : W := ⟨0xfc0000000,0xfffffffff000000000000000000000000000000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000,0xfffc3fff000000000000000000000000000000000000000000000,0xfffc3ffff0003c000f0003c000f0003c000f0003c000f0003c000,0x1000000000000,0x0,0x1000000000000⟩
def p2047_307_w5 : W := ⟨0x41041001,0x3ffff00000000000003ffff000000000000000000,0x101044041101044041101044041101044041101044041101044041,0x3bfbe00000000000003bfbe000000000000000000,0x10104404110107bfbe10104404110107bfbe101044041101044041,0x40000000000001,0x0,0x40000000000001⟩
def p2047_307_w6 : W := ⟨0x82082002,0xffffc000000000000000000000000000000000003ffff,0x202108084202108084202108084202108084202108084202108084,0xdfdec0000000000000000000000000000000000037f7b,0x202108084dfdec8084202108084202108084202108084202137f7b,0x40,0x0,0x40⟩
def p2047_307_w7 : W := ⟨0x104104004,0x3ffff00000000000003ffffffffc0000000000000ffffc0000,0x10000400010000400010000400010000400010000400010000400,0x3fbff00000000000003fbfffeffc0000000000000feffc0000,0x1003fbff01000040001003fbfffeffc0400010000400feffc0400,0x1000,0x0,0x1000⟩
def p2047_307_w8 : W := ⟨0x208208008,0xffffc000000000000000000000000000000000003ffff000000000,0x24200908024200908024200908024200908024200908024200908,0xfdbdc000000000000000000000000000000000003f6f7000000000,0xfdbdc090802420090802420090802420090802423f6f7024200908,0x40000,0x0,0x40000⟩
def p2047_307_w9 : W := ⟨0x410410010,0xffffc0000000000000ffffc0000000000000,0x440411010440411010440411010440411010440411010440411010,0xbbfbc0000000000000bbfbc0000000000000,0x440411010440411010bbfbd1010440411010bbfbd1010440411010,0x1000000,0x0,0x1000000⟩
def p2047_307_iw : List W := [p2047_307_w0,p2047_307_w1,p2047_307_w2,p2047_307_w3,p2047_307_w4,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]
lemma p2047_307_s : cN (pF 2047) 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 12 [(0xfbefbe03e,11),(0xf7df7d03d,11),(0xefbefb03b,11),(0xdf7df7037,11),(0xbefbef02f,11),(0xffffff000,11),(0xffffc003f,11),(0xfff03f03f,11),(0x3ffff03f,11),(0xfbefbe03e,11)] p2047_307_iw = true := by decide +kernel
def p2047_307_r : List St := (((p2047_307_iw).sublists.filter (oR 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x861861861861861 12)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2047_307_fr : St → Bool := fun s => !nF 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 12 13 s.ls s.pz s.ws
def p2047_307_st0 : St := ⟨0,0x821820820820820,[p2047_307_w0,p2047_307_w1,p2047_307_w2,p2047_307_w3,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]⟩
def p2047_307_st1 : St := ⟨0,0x820820820820820,[p2047_307_w0,p2047_307_w1,p2047_307_w2,p2047_307_w4,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]⟩
def p2047_307_st2 : St := ⟨0,0x820860820820820,[p2047_307_w0,p2047_307_w1,p2047_307_w3,p2047_307_w4,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]⟩
def p2047_307_st3 : St := ⟨0,0x820821820820820,[p2047_307_w0,p2047_307_w2,p2047_307_w3,p2047_307_w4,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]⟩
def p2047_307_st4 : St := ⟨0,0x820820860820820,[p2047_307_w1,p2047_307_w2,p2047_307_w3,p2047_307_w4,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]⟩
def p2047_307_st5 : St := ⟨0,0x820820820820820,[p2047_307_w0,p2047_307_w1,p2047_307_w2,p2047_307_w3,p2047_307_w4,p2047_307_w5,p2047_307_w6,p2047_307_w7,p2047_307_w8,p2047_307_w9]⟩
def p2047_307_rl : List St := [p2047_307_st0,p2047_307_st1,p2047_307_st2,p2047_307_st3,p2047_307_st4,p2047_307_st5]
lemma p2047_307_sub : (p2047_307_r).all (fun s => (p2047_307_rl).contains s) = true := by decide +kernel
def p2047_307_fb : St → Bool := fun s => !nF 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 13 s.ls s.pz s.ws
def p2047_307_fu : St → Bool := fun s => !nF 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11 12 s.ls s.pz s.ws
def p2047_307_fb2 : St → Bool := fun s => !nF 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2047_307_fu2 : St → Bool := fun s => !nF 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 10 12 s.ls s.pz s.ws
lemma p2047_307_rg0 : ([p2047_307_st0]).all (fun s => !isGoalW 0x30350501e s.ws) = true := by decide +kernel
def p2047_307_lb0 : List St := ([p2047_307_st0]).flatMap (kidsLB 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
def p2047_307_lu0 : List St := ([p2047_307_st0]).flatMap (kidsLU 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
lemma p2047_307_b0_0 : (p2047_307_lb0).all p2047_307_fb = true := by decide +kernel
lemma p2047_307_u0_0 : (p2047_307_lu0).all p2047_307_fu = true := by decide +kernel
lemma p2047_307_rt0 : ([p2047_307_st0]).all p2047_307_fr = true := eR2 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 9 11 12 13 12 p2047_307_fr p2047_307_fb p2047_307_fu [p2047_307_st0] p2047_307_lb0 p2047_307_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_307_rg0 p2047_307_b0_0 p2047_307_u0_0
lemma p2047_307_rt1 : ([p2047_307_st1]).all p2047_307_fr = true := by decide +kernel
lemma p2047_307_rg2 : ([p2047_307_st2]).all (fun s => !isGoalW 0x30350501e s.ws) = true := by decide +kernel
def p2047_307_lb2 : List St := ([p2047_307_st2]).flatMap (kidsLB 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
def p2047_307_lu2 : List St := ([p2047_307_st2]).flatMap (kidsLU 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
lemma p2047_307_b2_0 : ((p2047_307_lb2).take 6).all p2047_307_fb = true := by decide +kernel
lemma p2047_307_b2_1 : ((p2047_307_lb2).drop 6).all p2047_307_fb = true := by decide +kernel
lemma p2047_307_u2_0 : (p2047_307_lu2).all p2047_307_fu = true := by decide +kernel
lemma p2047_307_rt2 : ([p2047_307_st2]).all p2047_307_fr = true := eR2 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 9 11 12 13 12 p2047_307_fr p2047_307_fb p2047_307_fu [p2047_307_st2] p2047_307_lb2 p2047_307_lu2 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_307_rg2 (aF1 (p2047_307_lb2) p2047_307_fb 6 p2047_307_b2_0 p2047_307_b2_1) p2047_307_u2_0
lemma p2047_307_rt3 : ([p2047_307_st3]).all p2047_307_fr = true := by decide +kernel
lemma p2047_307_rt4 : ([p2047_307_st4]).all p2047_307_fr = true := by decide +kernel
lemma p2047_307_rg5 : ([p2047_307_st5]).all (fun s => !isGoalW 0x30350501e s.ws) = true := by decide +kernel
def p2047_307_lb5 : List St := ([p2047_307_st5]).flatMap (kidsLB 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
def p2047_307_lu5 : List St := ([p2047_307_st5]).flatMap (kidsLU 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
set_option maxHeartbeats 0 in
lemma p2047_307_rg2_5 : (p2047_307_lb5).all (fun s => !isGoalW 0x30350501e s.ws) = true := by decide +kernel
def p2047_307_lb2_5 : List St := (p2047_307_lb5).flatMap (kidsLB 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def p2047_307_lu2_5 : List St := (p2047_307_lb5).flatMap (kidsLU 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
lemma p2047_307_b5_0 : ((p2047_307_lb2_5).take 56).all p2047_307_fb2 = true := by decide +kernel
lemma p2047_307_b5_1 : (((p2047_307_lb2_5).drop 56).take 56).all p2047_307_fb2 = true := by decide +kernel
lemma p2047_307_b5_2 : (((p2047_307_lb2_5).drop 112).take 56).all p2047_307_fb2 = true := by decide +kernel
lemma p2047_307_b5_3 : ((p2047_307_lb2_5).drop 168).all p2047_307_fb2 = true := by decide +kernel
lemma p2047_307_v5_0 : (p2047_307_lu2_5).all p2047_307_fu2 = true := by decide +kernel
lemma p2047_307_u5_0 : ((p2047_307_lu5).take 1).all p2047_307_fu = true := by decide +kernel
lemma p2047_307_u5_1 : ((p2047_307_lu5).drop 1).all p2047_307_fu = true := by decide +kernel
lemma p2047_307_rt5 : ([p2047_307_st5]).all p2047_307_fr = true := eR2 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 9 11 12 13 12 p2047_307_fr p2047_307_fb p2047_307_fu [p2047_307_st5] p2047_307_lb5 p2047_307_lu5 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_307_rg5 (eR2 0xffffff03f 0x30350501e 0xcfcafa021 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 10 11 13 12 p2047_307_fb p2047_307_fb2 p2047_307_fu2 p2047_307_lb5 p2047_307_lb2_5 p2047_307_lu2_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_307_rg2_5 (aF1 (p2047_307_lb2_5) p2047_307_fb2 56 p2047_307_b5_0 (aN2 (p2047_307_lb2_5) p2047_307_fb2 56 56 112 rfl p2047_307_b5_1 (aN2 (p2047_307_lb2_5) p2047_307_fb2 112 56 168 rfl p2047_307_b5_2 p2047_307_b5_3))) p2047_307_v5_0) (aF1 (p2047_307_lu5) p2047_307_fu 1 p2047_307_u5_0 p2047_307_u5_1)
lemma p2047_307 : SubRefute (pF 2047) 0xffffff03f 12 13 := pS (pF 2047) p2047_307_s (bC p2047_306 (bC p2047_305 (bC p2047_300 (bC p2047_277 (bC p2047_268 (bC p2047_259 (bC p2047_219 (bC p2047_190 (bC p2047_137 (bC p2047_57 bN)))))))))) (Or.inl (uFR rfl (mAT p2047_307_sub (aCS p2047_307_rt0 (aCS p2047_307_rt1 (aCS p2047_307_rt2 (aCS p2047_307_rt3 (aCS p2047_307_rt4 (aCS p2047_307_rt5 (aNL p2047_307_fr))))))))))
lemma closed_2047 : blockedPool (pF 2047) := bR (pF 2047) 0xffffff03f 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2047_307
lemma p4030_0 : SubRefute (pF 4030) 0xb00b00b 7 13 := uN 4030 0xb00b00b 0x300100a 0x800a001 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_4030 : blockedPool (pF 4030) := bR (pF 4030) 0xb00b00b 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4030_0
lemma p4029_0 : SubRefute (pF 4029) 0x659640 7 13 := uN 4029 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_4029 : blockedPool (pF 4029) := bR (pF 4029) 0x659640 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4029_0
lemma p4027_0 : SubRefute (pF 4027) 0xb2cb 7 13 := uN 4027 0xb2cb 0x120a 0xa0c1 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_4027 : blockedPool (pF 4027) := bR (pF 4027) 0xb2cb 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4027_0
lemma p4023_0 : SubRefute (pF 4023) 0x659640 7 13 := uN 4023 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_4023 : blockedPool (pF 4023) := bR (pF 4023) 0x659640 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4023_0
lemma p4015_0 : SubRefute (pF 4015) 0xd00034d 7 13 := uN 4015 0xd00034d 0x100020c 0xc000141 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_4015 : blockedPool (pF 4015) := bR (pF 4015) 0xd00034d 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4015_0
lemma p3999_0 : SubRefute (pF 3999) 0x640659000 7 13 := uN 3999 0x640659000 0x200401000 0x440258000 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3999 : blockedPool (pF 3999) := bR (pF 3999) 0x640659000 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3999_0
lemma p3966_0 : SubRefute (pF 3966) 0x7007007 7 13 := uN 3966 0x7007007 0x3005006 0x4002001 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3966 : blockedPool (pF 3966) := bR (pF 3966) 0x7007007 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3966_0
lemma p3965_0 : SubRefute (pF 3965) 0xe00e380 7 13 := uN 3965 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3965 : blockedPool (pF 3965) := bR (pF 3965) 0xe00e380 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3965_0
lemma p3963_0 : SubRefute (pF 3963) 0xe00e380 7 13 := uN 3963 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3963 : blockedPool (pF 3963) := bR (pF 3963) 0xe00e380 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3963_0
lemma p3959_0 : SubRefute (pF 3959) 0xe380380 7 13 := uN 3959 0xe380380 0x2100200 0xc280180 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3959 : blockedPool (pF 3959) := bR (pF 3959) 0xe380380 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3959_0
lemma p3951_0 : SubRefute (pF 3951) 0x7007007 7 13 := uN 3951 0x7007007 0x3005006 0x4002001 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3951 : blockedPool (pF 3951) := bR (pF 3951) 0x7007007 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3951_0
lemma p3935_0 : SubRefute (pF 3935) 0x69a680000 7 13 := uN 3935 0x69a680000 0x202400000 0x498280000 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3935 : blockedPool (pF 3935) := bR (pF 3935) 0x69a680000 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3935_0
lemma p3838_0 : SubRefute (pF 3838) 0x7007007 7 13 := uN 3838 0x7007007 0x3005006 0x4002001 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3838 : blockedPool (pF 3838) := bR (pF 3838) 0x7007007 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3838_0
lemma p3837_0 : SubRefute (pF 3837) 0xe00e380 7 13 := uN 3837 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3837 : blockedPool (pF 3837) := bR (pF 3837) 0xe00e380 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3837_0
lemma p3835_0 : SubRefute (pF 3835) 0x7007007 7 13 := uN 3835 0x7007007 0x3005006 0x4002001 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3835 : blockedPool (pF 3835) := bR (pF 3835) 0x7007007 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3835_0
lemma p3831_0 : SubRefute (pF 3831) 0xf3c0000 5 13 := uN 3831 0xf3c0000 0x3100000 0xc2c0000 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3831_1 : SubRefute (pF 3831) 0xd34000d 5 13 := tP (pF 2047) (pF 3831) 0xd34000d 5 5 (by decide +kernel) (by decide +kernel) p2047_88
lemma p3831_2 : SubRefute (pF 3831) 0xe38000e 5 13 := uN 3831 0xe38000e 0x210000e 0xc280000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3831_3 : SubRefute (pF 3831) 0x71c0007 6 13 := uN 3831 0x71c0007 0x3100006 0x40c0001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3831_4 : SubRefute (pF 3831) 0xf3c000f 8 13 := uN 3831 0xf3c000f 0x310000e 0xc2c0001 0xfffffffff 0x820820 0x8a28a1 8 [(0x71c0007,7),(0xe38000e,6),(0xd34000d,6),(0xf3c0000,6)] (bC p3831_3 (bC p3831_2 (bC p3831_1 (bC p3831_0 bN)))) (by decide +kernel)
lemma closed_3831 : blockedPool (pF 3831) := bR (pF 3831) 0xf3c000f 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3831_4
lemma p3823_0 : SubRefute (pF 3823) 0xe00e380 7 13 := uN 3823 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3823 : blockedPool (pF 3823) := bR (pF 3823) 0xe00e380 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3823_0
lemma p3807_0 : SubRefute (pF 3807) 0x74001d000 5 13 := uN 3807 0x74001d000 0x300005000 0x440018000 0xffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3807_1 : SubRefute (pF 3807) 0x740740000 5 13 := uN 3807 0x740740000 0x300500000 0x440240000 0xffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3807_2 : SubRefute (pF 3807) 0x34034d000 5 13 := uN 3807 0x34034d000 0x300105000 0x40248000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3807_3 : SubRefute (pF 3807) 0x640659000 5 13 := uN 3807 0x640659000 0x200401000 0x440258000 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3807_4 : SubRefute (pF 3807) 0x70071c000 5 13 := uN 3807 0x70071c000 0x300504000 0x400218000 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3807_5 : SubRefute (pF 3807) 0x74075d000 8 13 := uN 3807 0x74075d000 0x300505000 0x440258000 0xfffffffff 0x20820820 0x228a28a2 8 [(0x70071c000,6),(0x640659000,6),(0x34034d000,6),(0x740740000,6),(0x74001d000,6)] (bC p3807_4 (bC p3807_3 (bC p3807_2 (bC p3807_1 (bC p3807_0 bN))))) (by decide +kernel)
lemma closed_3807 : blockedPool (pF 3807) := bR (pF 3807) 0x74075d000 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3807_5
lemma p3582_0 : SubRefute (pF 3582) 0x34034d 5 13 := uN 3582 0x34034d 0x10020c 0x240141 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3582_1 : SubRefute (pF 3582) 0x34d00d 5 13 := uN 3582 0x34d00d 0x10500c 0x248001 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3582_2 : SubRefute (pF 3582) 0x30c30c 5 13 := uN 3582 0x30c30c 0x10420c 0x208100 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p3582_3 : SubRefute (pF 3582) 0xd34d 6 13 := uN 3582 0xd34d 0x520c 0x8141 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3582_4 : SubRefute (pF 3582) 0x34d340 6 13 := tP (pF 3583) (pF 3582) 0x34d340 6 6 (by decide +kernel) (by decide +kernel) p3583_3
lemma p3582_5 : SubRefute (pF 3582) 0x34d34d 8 13 := uN 3582 0x34d34d 0x10520c 0x248141 0xfffffffff 0x20820820 0x228a2861 8 [(0x34d340,7),(0xd34d,7),(0x30c30c,6),(0x34d00d,6),(0x34034d,6)] (bC p3582_4 (bC p3582_3 (bC p3582_2 (bC p3582_1 (bC p3582_0 bN))))) (by decide +kernel)
lemma closed_3582 : blockedPool (pF 3582) := bR (pF 3582) 0x34d34d 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3582_5
lemma p3581_0 : SubRefute (pF 3581) 0x34d340 7 13 := uN 3581 0x34d340 0x105200 0x248140 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3581 : blockedPool (pF 3581) := bR (pF 3581) 0x34d340 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3581_0
lemma p3579_0 : SubRefute (pF 3579) 0xd34d 7 13 := uN 3579 0xd34d 0x520c 0x8141 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3579 : blockedPool (pF 3579) := bR (pF 3579) 0xd34d 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3579_0
lemma p3575_0 : SubRefute (pF 3575) 0x659640 7 13 := uN 3575 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3575 : blockedPool (pF 3575) := bR (pF 3575) 0x659640 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3575_0
lemma p3567_0 : SubRefute (pF 3567) 0xb0002cb 7 13 := uN 3567 0xb0002cb 0x300020a 0x80000c1 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3567 : blockedPool (pF 3567) := bR (pF 3567) 0xb0002cb 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3567_0
lemma p3551_0 : SubRefute (pF 3551) 0x2cb00b000 7 13 := uN 3551 0x2cb00b000 0x203001000 0xc800a000 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3551 : blockedPool (pF 3551) := bR (pF 3551) 0x2cb00b000 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3551_0
lemma p3070_0 : SubRefute (pF 3070) 0x7007007 5 13 := tP (pF 4094) (pF 3070) 0x7007007 5 5 (by decide +kernel) (by decide +kernel) p4094_0
lemma p3070_1 : SubRefute (pF 3070) 0x13013013 6 13 := uN 3070 0x13013013 0x3001012 0x10012001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3070_2 : SubRefute (pF 3070) 0x15015015 6 13 := uN 3070 0x15015015 0x1005014 0x14010001 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p3070_3 : SubRefute (pF 3070) 0x17017017 8 13 := uN 3070 0x17017017 0x3005016 0x14012001 0x7ffffffff 0x20820 0x22861 8 [(0x15015015,7),(0x13013013,7),(0x7007007,6)] (bC p3070_2 (bC p3070_1 (bC p3070_0 bN))) (by decide +kernel)
lemma closed_3070 : blockedPool (pF 3070) := bR (pF 3070) 0x17017017 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3070_3
lemma p3069_0 : SubRefute (pF 3069) 0x659640 7 13 := uN 3069 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3069 : blockedPool (pF 3069) := bR (pF 3069) 0x659640 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3069_0
lemma p3067_0 : SubRefute (pF 3067) 0x659640 7 13 := uN 3067 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3067 : blockedPool (pF 3067) := bR (pF 3067) 0x659640 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3067_0
lemma p3063_0 : SubRefute (pF 3063) 0x134d3000 7 13 := uN 3063 0x134d3000 0x3401000 0x100d2000 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3063 : blockedPool (pF 3063) := bR (pF 3063) 0x134d3000 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3063_0
lemma p3055_0 : SubRefute (pF 3055) 0x134c0013 7 13 := uN 3055 0x134c0013 0x3400012 0x100c0001 0xfffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3055 : blockedPool (pF 3055) := bR (pF 3055) 0x134c0013 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3055_0
lemma p3039_0 : SubRefute (pF 3039) 0x640659000 7 13 := uN 3039 0x640659000 0x200401000 0x440258000 0x3ffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma closed_3039 : blockedPool (pF 3039) := bR (pF 3039) 0x640659000 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3039_0
lemma p2046_0 : SubRefute (pF 2046) 0x7007007 5 13 := tP (pF 4094) (pF 2046) 0x7007007 5 5 (by decide +kernel) (by decide +kernel) p4094_0
lemma p2046_1 : SubRefute (pF 2046) 0xb00b00b 6 13 := tP (pF 4094) (pF 2046) 0xb00b00b 6 6 (by decide +kernel) (by decide +kernel) p4094_1
lemma p2046_2 : SubRefute (pF 2046) 0xd00d00d 6 13 := tP (pF 4094) (pF 2046) 0xd00d00d 6 6 (by decide +kernel) (by decide +kernel) p4094_2
lemma p2046_3 : SubRefute (pF 2046) 0x2e02e02e 6 13 := tP (pF 2047) (pF 2046) 0x2e02e02e 6 6 (by decide +kernel) (by decide +kernel) p2047_31
lemma p2046_4 : SubRefute (pF 2046) 0xf00f00f 7 13 := tP (pF 4094) (pF 2046) 0xf00f00f 8 7 (by decide +kernel) (by decide +kernel) p4094_3
lemma p2046_5 : SubRefute (pF 2046) 0x27027027 7 13 := uN 2046 0x27027027 0x3005006 0x24022021 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2046_6 : SubRefute (pF 2046) 0x2b02b02b 7 13 := uN 2046 0x2b02b02b 0x300100a 0x2802a021 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2046_7 : SubRefute (pF 2046) 0x2d02d02d 7 13 := uN 2046 0x2d02d02d 0x100500c 0x2c028021 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2046_8 : SubRefute (pF 2046) 0x2f02f02f 9 13 := uN 2046 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 0x8e28a2861861 9 [(0x2d02d02d,8),(0x2b02b02b,8),(0x27027027,8),(0xf00f00f,8),(0x2e02e02e,7),(0xd00d00d,7),(0xb00b00b,7),(0x7007007,6)] (bC p2046_7 (bC p2046_6 (bC p2046_5 (bC p2046_4 (bC p2046_3 (bC p2046_2 (bC p2046_1 (bC p2046_0 bN)))))))) (by decide +kernel)
lemma closed_2046 : blockedPool (pF 2046) := bR (pF 2046) 0x2f02f02f 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2046_8
lemma p2045_0 : SubRefute (pF 2045) 0xe00e380 5 13 := uN 2045 0xe00e380 0x2004200 0xc00a180 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2045_1 : SubRefute (pF 2045) 0xb00b2c0 6 13 := uN 2045 0xb00b2c0 0x3001200 0x800a0c0 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_2 : SubRefute (pF 2045) 0xd00d340 6 13 := uN 2045 0xd00d340 0x1005200 0xc008140 0xfffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_3 : SubRefute (pF 2045) 0x2b02bac0 6 13 := uN 2045 0x2b02bac0 0x3001200 0x2802a8c0 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_4 : SubRefute (pF 2045) 0x2d02db40 6 13 := uN 2045 0x2d02db40 0x1005200 0x2c028940 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_5 : SubRefute (pF 2045) 0x2e02eb80 6 13 := uN 2045 0x2e02eb80 0x2004200 0x2c02a980 0x7ffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_6 : SubRefute (pF 2045) 0xf00f3c0 7 13 := uN 2045 0xf00f3c0 0x3005200 0xc00a1c0 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2045_7 : SubRefute (pF 2045) 0x2f02fbc0 8 13 := uN 2045 0x2f02fbc0 0x3005200 0x2c02a9c0 0x3ffffffffffff 0x20820820820 0x22861861860 8 [(0xf00f3c0,8),(0x2e02eb80,7),(0x2d02db40,7),(0x2b02bac0,7),(0xd00d340,7),(0xb00b2c0,7),(0xe00e380,6)] (bC p2045_6 (bC p2045_5 (bC p2045_4 (bC p2045_3 (bC p2045_2 (bC p2045_1 (bC p2045_0 bN))))))) (by decide +kernel)
lemma p2045_8 : SubRefute (pF 2045) 0x9249240 5 13 := uN 2045 0x9249240 0x1001200 0x8248040 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2045_9 : SubRefute (pF 2045) 0xc30c300 5 13 := uN 2045 0xc30c300 0x104200 0xc208100 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2045_10 : SubRefute (pF 2045) 0x29a69a40 5 13 := uN 2045 0x29a69a40 0x1001200 0x28a68840 0x7ffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2045_11 : SubRefute (pF 2045) 0x2cb2cb00 5 13 := uN 2045 0x2cb2cb00 0x104200 0x2ca28900 0x7ffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2045_12 : SubRefute (pF 2045) 0x34d340 6 13 := tP (pF 4093) (pF 2045) 0x34d340 6 6 (by decide +kernel) (by decide +kernel) p4093_1
lemma p2045_13 : SubRefute (pF 2045) 0xb6db40 6 13 := uN 2045 0xb6db40 0x105200 0xa68940 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_14 : SubRefute (pF 2045) 0x2db40b40 6 13 := uN 2045 0x2db40b40 0x1100200 0x2ca40940 0x7ffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2045_15 : SubRefute (pF 2045) 0xd34d340 7 13 := uN 2045 0xd34d340 0x1105200 0xc248140 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2045_16 : SubRefute (pF 2045) 0x2db6db40 8 13 := uN 2045 0x2db6db40 0x1105200 0x2ca68940 0x7fffffffffffff 0x820820820820820 0x8a28a2861861860 8 [(0xd34d340,8),(0x2db40b40,7),(0x2d02db40,7),(0xd00d340,7),(0xb6db40,7),(0x34d340,7),(0x2cb2cb00,6),(0x29a69a40,6),(0xc30c300,6),(0x9249240,6)] (bC p2045_15 (bC p2045_14 (bC p2045_4 (bC p2045_2 (bC p2045_13 (bC p2045_12 (bC p2045_11 (bC p2045_10 (bC p2045_9 (bC p2045_8 bN)))))))))) (by decide +kernel)
lemma p2045_17 : SubRefute (pF 2045) 0x2f02fbc0 8 13 := tP (pF 2045) (pF 2045) 0x2f02fbc0 8 8 (by decide +kernel) (by decide +kernel) p2045_7
lemma p2045_18 : SubRefute (pF 2045) 0x2db6db40 8 13 := tP (pF 2045) (pF 2045) 0x2db6db40 8 8 (by decide +kernel) (by decide +kernel) p2045_16
lemma p2045_19 : SubRefute (pF 2045) 0x2f02fbc0 8 13 := tP (pF 2045) (pF 2045) 0x2f02fbc0 8 8 (by decide +kernel) (by decide +kernel) p2045_7
lemma p2045_20 : SubRefute (pF 2045) 0x2db6db40 8 13 := tP (pF 2045) (pF 2045) 0x2db6db40 8 8 (by decide +kernel) (by decide +kernel) p2045_16
lemma p2045_21 : SubRefute (pF 2045) 0x2f02fbc0 8 13 := tP (pF 2045) (pF 2045) 0x2f02fbc0 8 8 (by decide +kernel) (by decide +kernel) p2045_7
lemma p2045_22 : SubRefute (pF 2045) 0x2db6db40 8 13 := tP (pF 2045) (pF 2045) 0x2db6db40 8 8 (by decide +kernel) (by decide +kernel) p2045_16
lemma p2045_23 : SubRefute (pF 2045) 0x2f02fbc0 8 13 := tP (pF 2045) (pF 2045) 0x2f02fbc0 8 8 (by decide +kernel) (by decide +kernel) p2045_7
lemma p2045_24 : SubRefute (pF 2045) 0x2db6db40 8 13 := tP (pF 2045) (pF 2045) 0x2db6db40 8 8 (by decide +kernel) (by decide +kernel) p2045_16
def p2045_25_w0 : W := ⟨0x2f000,0x3ffffffc000,0x1c007001c007001c0070,0x3f8ffe3c000,0x1c007001c3f8ffe3c070,0x0,0x0,0x0⟩
def p2045_25_w1 : W := ⟨0xbc0000,0xfffc0000000000,0x1e007801e007801e00780,0xe1fc0000000000,0x1e00780e1fc7801e00780,0x40040040040040,0x0,0x40040040040040⟩
def p2045_25_w2 : W := ⟨0x2f000000,0xfffffff00000000000000,0xe003800e003800e003800,0x1ffc7ff00000000000000,0x1ffc7ffe003800e003800,0x0,0x0,0x0⟩
def p2045_25_w3 : W := ⟨0x1041040,0x3fff0000000fffc000,0x20408102040810204081,0x3f7e0000000fdf8000,0x207f7e0204081fdf8081,0x0,0x0,0x0⟩
def p2045_25_w4 : W := ⟨0x2082080,0xfffc00000000000000000,0x44811204481120448112,0xfbb400000000000000000,0xfbb411204481120448112,0x1001001001001,0x0,0x1001001001001⟩
def p2045_25_w5 : W := ⟨0x4104100,0xfffffff0000000,0x201080420108042010804,0xdfef7fb0000000,0x2010804dfef7fb2010804,0x0,0x0,0x0⟩
def p2045_25_w6 : W := ⟨0x8208200,0x3fff,0x488122048812204881220,0x2ddf,0x488122048812204882ddf,0x0,0x0,0x0⟩
def p2045_25_iw : List W := [p2045_25_w0,p2045_25_w1,p2045_25_w2,p2045_25_w3,p2045_25_w4,p2045_25_w5,p2045_25_w6]
lemma p2045_25_s : cN (pF 2045) 0x2fbefbc0 0x3105200 0x2caea9c0 0xfffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0x2db6db40,9),(0x2f02fbc0,9),(0x2db6db40,9),(0x2f02fbc0,9),(0x2db6db40,9),(0x2f02fbc0,9),(0x2db6db40,9),(0x2f02fbc0,9),(0x2db6db40,9),(0x2f02fbc0,9)] p2045_25_iw = true := by decide +kernel
def p2045_25_r : List St := (((p2045_25_iw).sublists.filter (oR 0xfffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2045_25_fr : St → Bool := fun s => !nF 0x2fbefbc0 0x3105200 0x2caea9c0 0xfffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2045_25_st0 : St := ⟨0,0x820820820820820,[p2045_25_w0,p2045_25_w1,p2045_25_w2,p2045_25_w3,p2045_25_w4,p2045_25_w5,p2045_25_w6]⟩
def p2045_25_rl : List St := [p2045_25_st0]
lemma p2045_25_sub : (p2045_25_r).all (fun s => (p2045_25_rl).contains s) = true := by decide +kernel
def p2045_25_fb : St → Bool := fun s => !nF 0x2fbefbc0 0x3105200 0x2caea9c0 0xfffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2045_25_fu : St → Bool := fun s => !nF 0x2fbefbc0 0x3105200 0x2caea9c0 0xfffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
lemma p2045_25_rg0 : ([p2045_25_st0]).all (fun s => !isGoalW 0x3105200 s.ws) = true := by decide +kernel
def p2045_25_lb0 : List St := ([p2045_25_st0]).flatMap (kidsLB 0x2fbefbc0 0xfffffffffffffffffffff 0x820820820820820 9)
def p2045_25_lu0 : List St := ([p2045_25_st0]).flatMap (kidsLU 0x2fbefbc0 0xfffffffffffffffffffff 0x820820820820820 9)
lemma p2045_25_b0_0 : ((p2045_25_lb0).take 13).all p2045_25_fb = true := by decide +kernel
lemma p2045_25_b0_1 : (((p2045_25_lb0).drop 13).take 13).all p2045_25_fb = true := by decide +kernel
lemma p2045_25_b0_2 : ((p2045_25_lb0).drop 26).all p2045_25_fb = true := by decide +kernel
lemma p2045_25_u0_0 : ((p2045_25_lu0).take 4).all p2045_25_fu = true := by decide +kernel
lemma p2045_25_u0_1 : (((p2045_25_lu0).drop 4).take 4).all p2045_25_fu = true := by decide +kernel
lemma p2045_25_u0_2 : ((p2045_25_lu0).drop 8).all p2045_25_fu = true := by decide +kernel
lemma p2045_25_rt0 : ([p2045_25_st0]).all p2045_25_fr = true := eR2 0x2fbefbc0 0x3105200 0x2caea9c0 0xfffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2045_25_fr p2045_25_fb p2045_25_fu [p2045_25_st0] p2045_25_lb0 p2045_25_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2045_25_rg0 (aF1 (p2045_25_lb0) p2045_25_fb 13 p2045_25_b0_0 (aN2 (p2045_25_lb0) p2045_25_fb 13 13 26 rfl p2045_25_b0_1 p2045_25_b0_2)) (aF1 (p2045_25_lu0) p2045_25_fu 4 p2045_25_u0_0 (aN2 (p2045_25_lu0) p2045_25_fu 4 4 8 rfl p2045_25_u0_1 p2045_25_u0_2))
lemma p2045_25 : SubRefute (pF 2045) 0x2fbefbc0 10 13 := pS (pF 2045) p2045_25_s (bC p2045_24 (bC p2045_23 (bC p2045_22 (bC p2045_21 (bC p2045_20 (bC p2045_19 (bC p2045_18 (bC p2045_17 (bC p2045_16 (bC p2045_7 bN)))))))))) (Or.inl (uFR rfl (mAT p2045_25_sub (aCS p2045_25_rt0 (aNL p2045_25_fr)))))
lemma closed_2045 : blockedPool (pF 2045) := bR (pF 2045) 0x2fbefbc0 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2045_25
lemma p2043_0 : SubRefute (pF 2043) 0x7007007 5 13 := tP (pF 2047) (pF 2043) 0x7007007 5 5 (by decide +kernel) (by decide +kernel) p2047_58
lemma p2043_1 : SubRefute (pF 2043) 0xb00b00b 5 13 := tP (pF 2047) (pF 2043) 0xb00b00b 5 5 (by decide +kernel) (by decide +kernel) p2047_59
lemma p2043_2 : SubRefute (pF 2043) 0xd00d00d 5 13 := tP (pF 2047) (pF 2043) 0xd00d00d 5 5 (by decide +kernel) (by decide +kernel) p2047_60
lemma p2043_3 : SubRefute (pF 2043) 0xf00f00f 6 13 := tP (pF 4095) (pF 2043) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p2043_4 : SubRefute (pF 2043) 0x2b02b02b 6 13 := tP (pF 2047) (pF 2043) 0x2b02b02b 6 6 (by decide +kernel) (by decide +kernel) p2047_63
lemma p2043_5 : SubRefute (pF 2043) 0x2d02d02d 6 13 := tP (pF 2047) (pF 2043) 0x2d02d02d 6 6 (by decide +kernel) (by decide +kernel) p2047_64
lemma p2043_6 : SubRefute (pF 2043) 0x2e02e02e 6 13 := tP (pF 2047) (pF 2043) 0x2e02e02e 6 6 (by decide +kernel) (by decide +kernel) p2047_31
lemma p2043_7 : SubRefute (pF 2043) 0x27027027 7 13 := uN 2043 0x27027027 0x3005006 0x24022021 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
def p2043_8_w0 : W := ⟨0x2f,0xffffff,0x3030303030303,0xfcfcfc,0x3030303fcfcfc,0x0,0x0,0x0⟩
def p2043_8_w1 : W := ⟨0x2f000000,0xffff0000000000,0xe0e0e0e0e0e0e0,0x1f1f0000000000,0x1f1fe0e0e0e0e0,0x0,0x0,0x0⟩
def p2043_8_w2 : W := ⟨0x1001001,0xff00ff000000,0x1010101010101,0xfe00fe000000,0x1fe01fe010101,0x40,0x0,0x40⟩
def p2043_8_w3 : W := ⟨0x2002002,0xff0000000000ff,0x4040404040404,0xfb0000000000fb,0xfb0404040404fb,0x40001000,0x0,0x40001000⟩
def p2043_8_w4 : W := ⟨0x4004004,0xff0000ff00,0x20202020202020,0xdf0000df00,0x2020df2020df20,0x1000040000,0x0,0x1000040000⟩
def p2043_8_w5 : W := ⟨0x8008008,0xff0000,0x48484848484848,0xb70000,0x48484848b74848,0x40000000001,0x0,0x40000000001⟩
def p2043_8_iw : List W := [p2043_8_w0,p2043_8_w1,p2043_8_w2,p2043_8_w3,p2043_8_w4,p2043_8_w5]
lemma p2043_8_s : cN (pF 2043) 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 0x8e38e28a28a1 9 [(0x27027027,8),(0x2e02e02e,7),(0x2d02d02d,7),(0x2b02b02b,7),(0xf00f00f,7),(0xd00d00d,6),(0xb00b00b,6),(0x7007007,6)] p2043_8_iw = true := by decide +kernel
def p2043_8_r : List St := (((p2043_8_iw).sublists.filter (oR 0xffffffffffffff 0x820820820820 0x8e38e28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a1 (sumC l), l⟩))
def p2043_8_fr : St → Bool := fun s => !nF 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p2043_8_st0 : St := ⟨0,0x8a28a2861860,[p2043_8_w0,p2043_8_w1,p2043_8_w2,p2043_8_w3,p2043_8_w4,p2043_8_w5]⟩
def p2043_8_rl : List St := [p2043_8_st0]
lemma p2043_8_sub : (p2043_8_r).all (fun s => (p2043_8_rl).contains s) = true := by decide +kernel
def p2043_8_fb : St → Bool := fun s => !nF 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p2043_8_fu : St → Bool := fun s => !nF 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 8 12 s.ls s.pz s.ws
lemma p2043_8_rg0 : ([p2043_8_st0]).all (fun s => !isGoalW 0x300500e s.ws) = true := by decide +kernel
def p2043_8_lb0 : List St := ([p2043_8_st0]).flatMap (kidsLB 0x2f02f02f 0xffffffffffffff 0x820820820820 8)
def p2043_8_lu0 : List St := ([p2043_8_st0]).flatMap (kidsLU 0x2f02f02f 0xffffffffffffff 0x820820820820 8)
lemma p2043_8_b0_0 : (p2043_8_lb0).all p2043_8_fb = true := by decide +kernel
lemma p2043_8_u0_0 : (p2043_8_lu0).all p2043_8_fu = true := by decide +kernel
lemma p2043_8_rt0 : ([p2043_8_st0]).all p2043_8_fr = true := eR2 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 6 8 9 13 12 p2043_8_fr p2043_8_fb p2043_8_fu [p2043_8_st0] p2043_8_lb0 p2043_8_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2043_8_rg0 p2043_8_b0_0 p2043_8_u0_0
lemma p2043_8 : SubRefute (pF 2043) 0x2f02f02f 9 13 := pS (pF 2043) p2043_8_s (bC p2043_7 (bC p2043_6 (bC p2043_5 (bC p2043_4 (bC p2043_3 (bC p2043_2 (bC p2043_1 (bC p2043_0 bN)))))))) (Or.inl (uFR rfl (mAT p2043_8_sub (aCS p2043_8_rt0 (aNL p2043_8_fr)))))
lemma closed_2043 : blockedPool (pF 2043) := bR (pF 2043) 0x2f02f02f 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2043_8
lemma p2039_0 : SubRefute (pF 2039) 0x34d340 5 13 := uN 2039 0x34d340 0x105200 0x248140 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_1 : SubRefute (pF 2039) 0x555540 5 13 := uN 2039 0x555540 0x505000 0x50540 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_2 : SubRefute (pF 2039) 0x659640 5 13 := uN 2039 0x659640 0x401200 0x258440 0x3ffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_3 : SubRefute (pF 2039) 0x71c700 5 13 := uN 2039 0x71c700 0x504200 0x218500 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_4 : SubRefute (pF 2039) 0xb6db40 5 13 := uN 2039 0xb6db40 0x105200 0xa68940 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_5 : SubRefute (pF 2039) 0x75d740 6 13 := uN 2039 0x75d740 0x505200 0x258540 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2039_6 : SubRefute (pF 2039) 0xd75d40 6 13 := uN 2039 0xd75d40 0x505000 0x870d40 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2039_7 : SubRefute (pF 2039) 0xe79e40 6 13 := uN 2039 0xe79e40 0x401200 0xa78c40 0x7ffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2039_8 : SubRefute (pF 2039) 0xf3cf00 6 13 := uN 2039 0xf3cf00 0x504200 0xa38d00 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2039_9 : SubRefute (pF 2039) 0xf7df40 8 13 := uN 2039 0xf7df40 0x505200 0xa78d40 0x3ffffffffffff 0x20820820820820 0x228a28a2861861 8 [(0xf3cf00,7),(0xe79e40,7),(0xd75d40,7),(0x75d740,7),(0xb6db40,6),(0x71c700,6),(0x659640,6),(0x555540,6),(0x34d340,6)] (bC p2039_8 (bC p2039_7 (bC p2039_6 (bC p2039_5 (bC p2039_4 (bC p2039_3 (bC p2039_2 (bC p2039_1 (bC p2039_0 bN))))))))) (by decide +kernel)
lemma p2039_10 : SubRefute (pF 2039) 0x35d40d40 5 13 := uN 2039 0x35d40d40 0x1500000 0x34840d40 0x7ffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_11 : SubRefute (pF 2039) 0x5145140 5 13 := uN 2039 0x5145140 0x1105000 0x4040140 0xffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_12 : SubRefute (pF 2039) 0x11451440 5 13 := uN 2039 0x11451440 0x1401000 0x10050440 0x7fff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_13 : SubRefute (pF 2039) 0x25965940 5 13 := uN 2039 0x25965940 0x1105000 0x24860940 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_14 : SubRefute (pF 2039) 0x31c71c40 5 13 := uN 2039 0x31c71c40 0x1401000 0x30870c40 0x7ffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_15 : SubRefute (pF 2039) 0x34d34d00 5 13 := uN 2039 0x34d34d00 0x504000 0x34830d00 0x7ffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2039_16 : SubRefute (pF 2039) 0x15555000 6 13 := tP (pF 4087) (pF 2039) 0x15555000 6 6 (by decide +kernel) (by decide +kernel) p4087_4
lemma p2039_17 : SubRefute (pF 2039) 0x35d75000 7 13 := uN 2039 0x35d75000 0x1505000 0x34870000 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2039_18 : SubRefute (pF 2039) 0x15555540 7 13 := uN 2039 0x15555540 0x1505000 0x14050540 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2039_19 : SubRefute (pF 2039) 0x35d75d40 8 13 := uN 2039 0x35d75d40 0x1505000 0x34870d40 0x7fffffffffffff 0x820820820820820 0x8a28a28a2861820 8 [(0x15555540,8),(0x35d75000,8),(0x15555000,7),(0xd75d40,7),(0x34d34d00,6),(0x31c71c40,6),(0x25965940,6),(0x11451440,6),(0x5145140,6),(0x35d40d40,6)] (bC p2039_18 (bC p2039_17 (bC p2039_16 (bC p2039_6 (bC p2039_15 (bC p2039_14 (bC p2039_13 (bC p2039_12 (bC p2039_11 (bC p2039_10 bN)))))))))) (by decide +kernel)
lemma p2039_20 : SubRefute (pF 2039) 0xf7df40 8 13 := tP (pF 2039) (pF 2039) 0xf7df40 8 8 (by decide +kernel) (by decide +kernel) p2039_9
lemma p2039_21 : SubRefute (pF 2039) 0x35d75d40 8 13 := tP (pF 2039) (pF 2039) 0x35d75d40 8 8 (by decide +kernel) (by decide +kernel) p2039_19
lemma p2039_22 : SubRefute (pF 2039) 0xf7df40 8 13 := tP (pF 2039) (pF 2039) 0xf7df40 8 8 (by decide +kernel) (by decide +kernel) p2039_9
lemma p2039_23 : SubRefute (pF 2039) 0x35d75d40 8 13 := tP (pF 2039) (pF 2039) 0x35d75d40 8 8 (by decide +kernel) (by decide +kernel) p2039_19
lemma p2039_24 : SubRefute (pF 2039) 0xf7df40 8 13 := tP (pF 2039) (pF 2039) 0xf7df40 8 8 (by decide +kernel) (by decide +kernel) p2039_9
lemma p2039_25 : SubRefute (pF 2039) 0x35d75d40 8 13 := tP (pF 2039) (pF 2039) 0x35d75d40 8 8 (by decide +kernel) (by decide +kernel) p2039_19
lemma p2039_26 : SubRefute (pF 2039) 0xf7df40 8 13 := tP (pF 2039) (pF 2039) 0xf7df40 8 8 (by decide +kernel) (by decide +kernel) p2039_9
lemma p2039_27 : SubRefute (pF 2039) 0x35d75d40 8 13 := tP (pF 2039) (pF 2039) 0x35d75d40 8 8 (by decide +kernel) (by decide +kernel) p2039_19
def p2039_28_w0 : W := ⟨0xf40,0x3fff,0x3c00f003c00f003c00f,0x3ff0,0x3c00f003c00f003fff0,0x0,0x0,0x0⟩
def p2039_28_w1 : W := ⟨0x3d000,0x3ffffffc000,0x1c007001c007001c0070,0x3f8ffe3c000,0x1c007001c3f8ffe3c070,0x0,0x0,0x0⟩
def p2039_28_w2 : W := ⟨0x3d000000,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0x40040040040040,0x0,0x40040040040040⟩
def p2039_28_w3 : W := ⟨0x1041040,0xfffc0000000000fffc000,0x20408102040810204081,0xfdf80000000000fdf8000,0xfdf80810204081fdf8081,0x0,0x0,0x0⟩
def p2039_28_w4 : W := ⟨0x4104100,0xfffffff0000000,0x100840210084021008402,0xeff7bfd0000000,0x1008402eff7bfd1008402,0x0,0x0,0x0⟩
def p2039_28_w5 : W := ⟨0x8208200,0x3fff,0x244091024409102440910,0x36ef,0x2440910244091024436ef,0x1001001001001,0x0,0x1001001001001⟩
def p2039_28_w6 : W := ⟨0x10410400,0x3fff00000000000000,0x409102440910244091024,0x2fdb00000000000000,0x4092fdb40910244091024,0x0,0x0,0x0⟩
def p2039_28_iw : List W := [p2039_28_w0,p2039_28_w1,p2039_28_w2,p2039_28_w3,p2039_28_w4,p2039_28_w5,p2039_28_w6]
lemma p2039_28_s : cN (pF 2039) 0x3df7df40 0x1505200 0x3ca78d40 0xfffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0x35d75d40,9),(0xf7df40,9),(0x35d75d40,9),(0xf7df40,9),(0x35d75d40,9),(0xf7df40,9),(0x35d75d40,9),(0xf7df40,9),(0x35d75d40,9),(0xf7df40,9)] p2039_28_iw = true := by decide +kernel
def p2039_28_r : List St := (((p2039_28_iw).sublists.filter (oR 0xfffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2039_28_fr : St → Bool := fun s => !nF 0x3df7df40 0x1505200 0x3ca78d40 0xfffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2039_28_st0 : St := ⟨0,0x820820820820820,[p2039_28_w0,p2039_28_w1,p2039_28_w2,p2039_28_w3,p2039_28_w4,p2039_28_w5,p2039_28_w6]⟩
def p2039_28_rl : List St := [p2039_28_st0]
lemma p2039_28_sub : (p2039_28_r).all (fun s => (p2039_28_rl).contains s) = true := by decide +kernel
def p2039_28_fb : St → Bool := fun s => !nF 0x3df7df40 0x1505200 0x3ca78d40 0xfffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2039_28_fu : St → Bool := fun s => !nF 0x3df7df40 0x1505200 0x3ca78d40 0xfffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
lemma p2039_28_rg0 : ([p2039_28_st0]).all (fun s => !isGoalW 0x1505200 s.ws) = true := by decide +kernel
def p2039_28_lb0 : List St := ([p2039_28_st0]).flatMap (kidsLB 0x3df7df40 0xfffffffffffffffffffff 0x820820820820820 9)
def p2039_28_lu0 : List St := ([p2039_28_st0]).flatMap (kidsLU 0x3df7df40 0xfffffffffffffffffffff 0x820820820820820 9)
lemma p2039_28_b0_0 : ((p2039_28_lb0).take 13).all p2039_28_fb = true := by decide +kernel
lemma p2039_28_b0_1 : (((p2039_28_lb0).drop 13).take 13).all p2039_28_fb = true := by decide +kernel
lemma p2039_28_b0_2 : ((p2039_28_lb0).drop 26).all p2039_28_fb = true := by decide +kernel
lemma p2039_28_u0_0 : ((p2039_28_lu0).take 4).all p2039_28_fu = true := by decide +kernel
lemma p2039_28_u0_1 : (((p2039_28_lu0).drop 4).take 4).all p2039_28_fu = true := by decide +kernel
lemma p2039_28_u0_2 : ((p2039_28_lu0).drop 8).all p2039_28_fu = true := by decide +kernel
lemma p2039_28_rt0 : ([p2039_28_st0]).all p2039_28_fr = true := eR2 0x3df7df40 0x1505200 0x3ca78d40 0xfffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2039_28_fr p2039_28_fb p2039_28_fu [p2039_28_st0] p2039_28_lb0 p2039_28_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2039_28_rg0 (aF1 (p2039_28_lb0) p2039_28_fb 13 p2039_28_b0_0 (aN2 (p2039_28_lb0) p2039_28_fb 13 13 26 rfl p2039_28_b0_1 p2039_28_b0_2)) (aF1 (p2039_28_lu0) p2039_28_fu 4 p2039_28_u0_0 (aN2 (p2039_28_lu0) p2039_28_fu 4 4 8 rfl p2039_28_u0_1 p2039_28_u0_2))
lemma p2039_28 : SubRefute (pF 2039) 0x3df7df40 10 13 := pS (pF 2039) p2039_28_s (bC p2039_27 (bC p2039_26 (bC p2039_25 (bC p2039_24 (bC p2039_23 (bC p2039_22 (bC p2039_21 (bC p2039_20 (bC p2039_19 (bC p2039_9 bN)))))))))) (Or.inl (uFR rfl (mAT p2039_28_sub (aCS p2039_28_rt0 (aNL p2039_28_fr)))))
lemma closed_2039 : blockedPool (pF 2039) := bR (pF 2039) 0x3df7df40 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2039_28
lemma p2031_0 : SubRefute (pF 2031) 0x7007007 5 13 := tP (pF 2047) (pF 2031) 0x7007007 5 5 (by decide +kernel) (by decide +kernel) p2047_58
lemma p2031_1 : SubRefute (pF 2031) 0xb00b00b 5 13 := tP (pF 2047) (pF 2031) 0xb00b00b 5 5 (by decide +kernel) (by decide +kernel) p2047_59
lemma p2031_2 : SubRefute (pF 2031) 0xd00d00d 5 13 := tP (pF 2047) (pF 2031) 0xd00d00d 5 5 (by decide +kernel) (by decide +kernel) p2047_60
lemma p2031_3 : SubRefute (pF 2031) 0xf00f00f 6 13 := tP (pF 4095) (pF 2031) 0xf00f00f 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p2031_4 : SubRefute (pF 2031) 0x2b02b02b 6 13 := tP (pF 2047) (pF 2031) 0x2b02b02b 6 6 (by decide +kernel) (by decide +kernel) p2047_63
lemma p2031_5 : SubRefute (pF 2031) 0x2d02d02d 6 13 := tP (pF 2047) (pF 2031) 0x2d02d02d 6 6 (by decide +kernel) (by decide +kernel) p2047_64
lemma p2031_6 : SubRefute (pF 2031) 0x2e02e02e 6 13 := tP (pF 2047) (pF 2031) 0x2e02e02e 6 6 (by decide +kernel) (by decide +kernel) p2047_31
lemma p2031_7 : SubRefute (pF 2031) 0x27027027 7 13 := uN 2031 0x27027027 0x3005006 0x24022021 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
def p2031_8_w0 : W := ⟨0x2f,0xffffff,0x3030303030303,0xfcfcfc,0x3030303fcfcfc,0x0,0x0,0x0⟩
def p2031_8_w1 : W := ⟨0x2f000,0xffff000000,0x1c1c1c1c1c1c1c,0xe3e3000000,0x1c1ce3e31c1c1c,0x0,0x0,0x0⟩
def p2031_8_w2 : W := ⟨0x1001001,0xff00ff000000,0x1010101010101,0xfe00fe000000,0x1fe01fe010101,0x40,0x0,0x40⟩
def p2031_8_w3 : W := ⟨0x2002002,0xff0000000000ff,0x4040404040404,0xfb0000000000fb,0xfb0404040404fb,0x40001000,0x0,0x40001000⟩
def p2031_8_w4 : W := ⟨0x4004004,0xff0000ff00,0x20202020202020,0xdf0000df00,0x2020df2020df20,0x1000040000,0x0,0x1000040000⟩
def p2031_8_w5 : W := ⟨0x8008008,0xff0000,0x48484848484848,0xb70000,0x48484848b74848,0x40000000001,0x0,0x40000000001⟩
def p2031_8_iw : List W := [p2031_8_w0,p2031_8_w1,p2031_8_w2,p2031_8_w3,p2031_8_w4,p2031_8_w5]
lemma p2031_8_s : cN (pF 2031) 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 0x8e38e28a28a1 9 [(0x27027027,8),(0x2e02e02e,7),(0x2d02d02d,7),(0x2b02b02b,7),(0xf00f00f,7),(0xd00d00d,6),(0xb00b00b,6),(0x7007007,6)] p2031_8_iw = true := by decide +kernel
def p2031_8_r : List St := (((p2031_8_iw).sublists.filter (oR 0xffffffffffffff 0x820820820820 0x8e38e28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a1 (sumC l), l⟩))
def p2031_8_fr : St → Bool := fun s => !nF 0x2f02f02f 0x300500e 0x2c02a021 0xffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p2031_8_st0 : St := ⟨0,0x8a28a2861860,[p2031_8_w0,p2031_8_w1,p2031_8_w2,p2031_8_w3,p2031_8_w4,p2031_8_w5]⟩
def p2031_8_rl : List St := [p2031_8_st0]
lemma p2031_8_sub : (p2031_8_r).all (fun s => (p2031_8_rl).contains s) = true := by decide +kernel
lemma p2031_8_rt0 : ([p2031_8_st0]).all p2031_8_fr = true := by decide +kernel
lemma p2031_8 : SubRefute (pF 2031) 0x2f02f02f 9 13 := pS (pF 2031) p2031_8_s (bC p2031_7 (bC p2031_6 (bC p2031_5 (bC p2031_4 (bC p2031_3 (bC p2031_2 (bC p2031_1 (bC p2031_0 bN)))))))) (Or.inl (uFR rfl (mAT p2031_8_sub (aCS p2031_8_rt0 (aNL p2031_8_fr)))))
lemma closed_2031 : blockedPool (pF 2031) := bR (pF 2031) 0x2f02f02f 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2031_8
lemma p2015_0 : SubRefute (pF 2015) 0x38e000380 5 13 := uN 2015 0x38e000380 0x302000200 0x8c000180 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2015_1 : SubRefute (pF 2015) 0x38e00e000 5 13 := tP (pF 2047) (pF 2015) 0x38e00e000 5 5 (by decide +kernel) (by decide +kernel) p2047_41
lemma p2015_2 : SubRefute (pF 2015) 0xbae000b80 6 13 := uN 2015 0xbae000b80 0x302000200 0x8ac000980 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2015_3 : SubRefute (pF 2015) 0xbae02e000 6 13 := uN 2015 0xbae02e000 0x302004000 0x8ac02a000 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2015_4 : SubRefute (pF 2015) 0xb2c02cb00 6 13 := uN 2015 0xb2c02cb00 0x300004200 0x82c028900 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2015_5 : SubRefute (pF 2015) 0x38e00e380 7 13 := uN 2015 0x38e00e380 0x302004200 0x8c00a180 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2015_6 : SubRefute (pF 2015) 0xbae02eb80 8 13 := uN 2015 0xbae02eb80 0x302004200 0x8ac02a980 0x7fffffffffffff 0x820820820 0x8a2861860 8 [(0x38e00e380,8),(0xb2c02cb00,7),(0xbae02e000,7),(0xbae000b80,7),(0x38e00e000,6),(0x38e000380,6)] (bC p2015_5 (bC p2015_4 (bC p2015_3 (bC p2015_2 (bC p2015_1 (bC p2015_0 bN)))))) (by decide +kernel)
lemma p2015_7 : SubRefute (pF 2015) 0x1c7007000 5 13 := tP (pF 2047) (pF 2015) 0x1c7007000 5 5 (by decide +kernel) (by decide +kernel) p2047_167
lemma p2015_8 : SubRefute (pF 2015) 0x2cb00b000 6 13 := tP (pF 4063) (pF 2015) 0x2cb00b000 6 6 (by decide +kernel) (by decide +kernel) p4063_3
lemma p2015_9 : SubRefute (pF 2015) 0x34d00d000 6 13 := tP (pF 4063) (pF 2015) 0x34d00d000 6 6 (by decide +kernel) (by decide +kernel) p4063_4
lemma p2015_10 : SubRefute (pF 2015) 0x9e7027000 6 13 := tP (pF 2047) (pF 2015) 0x9e7027000 6 6 (by decide +kernel) (by decide +kernel) p2047_168
lemma p2015_11 : SubRefute (pF 2015) 0xaeb02b000 6 13 := uN 2015 0xaeb02b000 0x203001000 0x8e802a000 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2015_12 : SubRefute (pF 2015) 0x3cf00f000 7 13 := tP (pF 4063) (pF 2015) 0x3cf00f000 7 7 (by decide +kernel) (by decide +kernel) p4063_7
lemma p2015_13 : SubRefute (pF 2015) 0xb6d02d000 7 13 := uN 2015 0xb6d02d000 0x301005000 0x86c028000 0x7ffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2015_14 : SubRefute (pF 2015) 0xbef02f000 8 13 := uN 2015 0xbef02f000 0x303005000 0x8ec02a000 0x3fffffffffffff 0x20820820820820 0x228a1861861820 8 [(0xb6d02d000,8),(0x3cf00f000,8),(0xbae02e000,7),(0xaeb02b000,7),(0x9e7027000,7),(0x34d00d000,7),(0x2cb00b000,7),(0x38e00e000,6),(0x1c7007000,6)] (bC p2015_13 (bC p2015_12 (bC p2015_3 (bC p2015_11 (bC p2015_10 (bC p2015_9 (bC p2015_8 (bC p2015_1 (bC p2015_7 bN))))))))) (by decide +kernel)
lemma p2015_15 : SubRefute (pF 2015) 0x34000d340 5 13 := uN 2015 0x34000d340 0x300005200 0x40008140 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2015_16 : SubRefute (pF 2015) 0x34d000340 5 13 := uN 2015 0x34d000340 0x301000200 0x4c000140 0xfffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2015_17 : SubRefute (pF 2015) 0x145005140 5 13 := uN 2015 0x145005140 0x101005000 0x44000140 0xffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2015_18 : SubRefute (pF 2015) 0x965025940 5 13 := uN 2015 0x965025940 0x101005000 0x864020940 0xffffffff 0x0 0x0 5 [] bN (by decide +kernel)
lemma p2015_19 : SubRefute (pF 2015) 0xb4002db40 6 13 := uN 2015 0xb4002db40 0x300005200 0x840028940 0x7ffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2015_20 : SubRefute (pF 2015) 0xb6d000b40 6 13 := uN 2015 0xb6d000b40 0x301000200 0x86c000940 0xffffffff 0x0 0x0 6 [] bN (by decide +kernel)
lemma p2015_21 : SubRefute (pF 2015) 0x34d00d340 7 13 := uN 2015 0x34d00d340 0x301005200 0x4c008140 0xfffffffff 0x0 0x0 7 [] bN (by decide +kernel)
lemma p2015_22 : SubRefute (pF 2015) 0xb6d02db40 8 13 := uN 2015 0xb6d02db40 0x301005200 0x86c028940 0xfffffffffffffff 0x820820820820820 0x8a28a2861861820 8 [(0x34d00d340,8),(0xb6d02d000,8),(0xb2c02cb00,7),(0x34d00d000,7),(0xb6d000b40,7),(0xb4002db40,7),(0x965025940,6),(0x145005140,6),(0x34d000340,6),(0x34000d340,6)] (bC p2015_21 (bC p2015_13 (bC p2015_4 (bC p2015_9 (bC p2015_20 (bC p2015_19 (bC p2015_18 (bC p2015_17 (bC p2015_16 (bC p2015_15 bN)))))))))) (by decide +kernel)
lemma p2015_23 : SubRefute (pF 2015) 0xbae02eb80 8 13 := tP (pF 2015) (pF 2015) 0xbae02eb80 8 8 (by decide +kernel) (by decide +kernel) p2015_6
lemma p2015_24 : SubRefute (pF 2015) 0xbef02f000 8 13 := tP (pF 2015) (pF 2015) 0xbef02f000 8 8 (by decide +kernel) (by decide +kernel) p2015_14
lemma p2015_25 : SubRefute (pF 2015) 0xb6d02db40 8 13 := tP (pF 2015) (pF 2015) 0xb6d02db40 8 8 (by decide +kernel) (by decide +kernel) p2015_22
lemma p2015_26 : SubRefute (pF 2015) 0xbae02eb80 8 13 := tP (pF 2015) (pF 2015) 0xbae02eb80 8 8 (by decide +kernel) (by decide +kernel) p2015_6
lemma p2015_27 : SubRefute (pF 2015) 0xbef02f000 8 13 := tP (pF 2015) (pF 2015) 0xbef02f000 8 8 (by decide +kernel) (by decide +kernel) p2015_14
lemma p2015_28 : SubRefute (pF 2015) 0xb6d02db40 8 13 := tP (pF 2015) (pF 2015) 0xb6d02db40 8 8 (by decide +kernel) (by decide +kernel) p2015_22
lemma p2015_29 : SubRefute (pF 2015) 0xbae02eb80 8 13 := tP (pF 2015) (pF 2015) 0xbae02eb80 8 8 (by decide +kernel) (by decide +kernel) p2015_6
def p2015_30_w0 : W := ⟨0xbc0,0x1fff,0x3c01e00f007803c01e00f,0x1ff0,0x3c01e00f007803c01fff0,0x1000040001000,0x0,0x1000040001000⟩
def p2015_30_w1 : W := ⟨0x2f000,0x7fffffe000,0x1c00e007003801c00e0070,0x7e3ff1e000,0x1c00e00700387e3ff1e070,0x0,0x0,0x0⟩
def p2015_30_w2 : W := ⟨0x2f000000,0x1ffffff8000000000,0xe007003801c00e00700380,0x1c7fe3f8000000000,0xe00701c7fe3f8e00700380,0x0,0x0,0x0⟩
def p2015_30_w3 : W := ⟨0x41001040,0xfff8003ffe000,0x10048024012009004802401,0xdff00037fc000,0x1004802401dff10077fc401,0x40001000040001,0x0,0x40001000040001⟩
def p2015_30_w4 : W := ⟨0x82002080,0x1fff0000000000000,0x20490248124092049024812,0x17ed0000000000000,0x20490257ed4092049024812,0x40001000040,0x0,0x40001000040⟩
def p2015_30_w5 : W := ⟨0x104004100,0x3ffe0000007ffc000000,0x2101080840420210108084,0x3ef60000007dec000000,0x213ef60840427dec108084,0x0,0x0,0x0⟩
def p2015_30_w6 : W := ⟨0x208008200,0x7ffc0000000000000001fff,0x4802401200900480240120,0x7b7c0000000000000001edf,0x7b7c2401200900480241edf,0x0,0x0,0x0⟩
def p2015_30_iw : List W := [p2015_30_w0,p2015_30_w1,p2015_30_w2,p2015_30_w3,p2015_30_w4,p2015_30_w5,p2015_30_w6]
lemma p2015_30_s : cN (pF 2015) 0xbef02fbc0 0x303005200 0x8ec02a9c0 0x7ffffffffffffffffffffff 0x820820820820820 0x861861861861861 10 [(0xbae02eb80,9),(0xb6d02db40,9),(0xbef02f000,9),(0xbae02eb80,9),(0xb6d02db40,9),(0xbef02f000,9),(0xbae02eb80,9),(0xb6d02db40,9),(0xbef02f000,9),(0xbae02eb80,9)] p2015_30_iw = true := by decide +kernel
def p2015_30_r : List St := (((p2015_30_iw).sublists.filter (oR 0x7ffffffffffffffffffffff 0x820820820820820 0x861861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861861 (sumC l), l⟩))
def p2015_30_fr : St → Bool := fun s => !nF 0xbef02fbc0 0x303005200 0x8ec02a9c0 0x7ffffffffffffffffffffff 0x820820820820820 10 13 s.ls s.pz s.ws
def p2015_30_st0 : St := ⟨0,0x820820820820820,[p2015_30_w0,p2015_30_w1,p2015_30_w2,p2015_30_w3,p2015_30_w4,p2015_30_w5,p2015_30_w6]⟩
def p2015_30_rl : List St := [p2015_30_st0]
lemma p2015_30_sub : (p2015_30_r).all (fun s => (p2015_30_rl).contains s) = true := by decide +kernel
def p2015_30_fb : St → Bool := fun s => !nF 0xbef02fbc0 0x303005200 0x8ec02a9c0 0x7ffffffffffffffffffffff 0x820820820820820 9 13 s.ls s.pz s.ws
def p2015_30_fu : St → Bool := fun s => !nF 0xbef02fbc0 0x303005200 0x8ec02a9c0 0x7ffffffffffffffffffffff 0x820820820820820 9 12 s.ls s.pz s.ws
lemma p2015_30_rg0 : ([p2015_30_st0]).all (fun s => !isGoalW 0x303005200 s.ws) = true := by decide +kernel
def p2015_30_lb0 : List St := ([p2015_30_st0]).flatMap (kidsLB 0xbef02fbc0 0x7ffffffffffffffffffffff 0x820820820820820 9)
def p2015_30_lu0 : List St := ([p2015_30_st0]).flatMap (kidsLU 0xbef02fbc0 0x7ffffffffffffffffffffff 0x820820820820820 9)
lemma p2015_30_b0_0 : ((p2015_30_lb0).take 15).all p2015_30_fb = true := by decide +kernel
lemma p2015_30_b0_1 : ((p2015_30_lb0).drop 15).all p2015_30_fb = true := by decide +kernel
lemma p2015_30_u0_0 : (p2015_30_lu0).all p2015_30_fu = true := by decide +kernel
lemma p2015_30_rt0 : ([p2015_30_st0]).all p2015_30_fr = true := eR2 0xbef02fbc0 0x303005200 0x8ec02a9c0 0x7ffffffffffffffffffffff 0x820820820820820 7 9 10 13 12 p2015_30_fr p2015_30_fb p2015_30_fu [p2015_30_st0] p2015_30_lb0 p2015_30_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2015_30_rg0 (aF1 (p2015_30_lb0) p2015_30_fb 15 p2015_30_b0_0 p2015_30_b0_1) p2015_30_u0_0
lemma p2015_30 : SubRefute (pF 2015) 0xbef02fbc0 10 13 := pS (pF 2015) p2015_30_s (bC p2015_29 (bC p2015_28 (bC p2015_27 (bC p2015_26 (bC p2015_25 (bC p2015_24 (bC p2015_23 (bC p2015_22 (bC p2015_14 (bC p2015_6 bN)))))))))) (Or.inl (uFR rfl (mAT p2015_30_sub (aCS p2015_30_rt0 (aNL p2015_30_fr)))))
lemma closed_2015 : blockedPool (pF 2015) := bR (pF 2015) 0xbef02fbc0 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2015_30
def fullInputs : List W := [⟨63, 0xfffffffffffffffffffffff, 0x300000600000c0000180000300000600000c0000180000300000600000c00001800003, 0xfffff9fffff3ffffe7ffffc, 0x300000600000c0000180000300000600000c00001800003fffff9fffff3ffffe7ffffc, 0, 0, 0⟩,
    ⟨4032, 0x7fffff00000000000000000000000, 0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c, 0x7fff8300000000000000000000000, 0x7c0000f80001f00003e00007c0000f80001f00003e7fff830000f80001f00003e00007c, 0, 0, 0⟩,
    ⟨258048, 0x1fffffffffff80000000000000000000000000000, 0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780, 0x1ffe1ffffc3f80000000000000000000000000000, 0x780000f00001e00003c0000780000f01ffe1ffffc3f800780000f00001e00003c0000780, 0, 0, 0⟩,
    ⟨16515072, 0x7ffffffffffe0000000000000000000000000000000000000000, 0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00007800, 0x7f87ffff0ffe0000000000000000000000000000000000000000, 0x780000f00001e00003c007f87ffff0ffe01e00003c0000780000f00001e00003c00007800, 0, 0, 0⟩,
    ⟨1056964608, 0x1fffffffffff8000000000000000000000000000000000000000000000000000, 0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000078000, 0x1e1ffffc3fff8000000000000000000000000000000000000000000000000000, 0x780000f0001e1ffffc3fff8780000f00001e00003c0000780000f00001e00003c000078000, 0, 0, 0⟩,
    ⟨67645734912, 0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000, 0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000, 0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000, 0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000, 0, 0, 0⟩,
    ⟨1090785345, 0x3fffff800000000000000003fffff80000000000000000000000000000, 0x8080510100a2020144040288080510100a2020144040288080510100a20201440402880805, 0x3bfbfd000000000000000003bfbfd00000000000000000000000000000, 0x8080510100a202017bfbfd08080510100a202017bfbfd08080510100a20201440402880805, 0, 0, 0⟩,
    ⟨2181570690, 0x1fffffc0000000000000000000000000000000000000000000000000007fffff, 0x101088202110404220808441010882021104042208084410108820211040422080844101088, 0x1bfbddc0000000000000000000000000000000000000000000000000006fef77, 0x101088202111bfbddc8084410108820211040422080844101088202110404220808446fef77, 0, 0, 0⟩,
    ⟨4363141380, 0xfffffe00000000000000000fffffffffffc00000000000000000000003fffff800000, 0x8010010020020040040080080100100200200400400800801001002002004004008008010, 0xfeffde00000000000000000feffdffdffbc00000000000000000000003fbff7800000, 0x8010feffde02004004008008010feffdffdffbc04008008010010020020043fbff7808010, 0, 0, 0⟩,
    ⟨8726282760, 0x7fffff00000000000000000000000000000000000000007fffff000001fffffc00000000000, 0x12100024200048400090800121000242000484000908001210002420004840009080012100, 0x7edeff00000000000000000000000000000000000000007edeff000001fb7bfc00000000000, 0x7edeff02420004840009080012100024200048400090807edeff024201fb7bfc09080012100, 0, 0, 0⟩,
    ⟨17452565520, 0x7fffff00000000000000000000000fffffe00000000000000000, 0x220220440440880881101102202204404408808811011022022044044088088110110220220, 0x5dfddf00000000000000000000000bbfbbe00000000000000000, 0x220220440440880881101105dfddf44044088088110110220220bbfbbe88088110110220220, 0, 0, 0⟩,
    ⟨34905131040, 0x0, 0x44444288888511110a2222144444288888511110a2222144444288888511110a22221444442, 0x0, 0x44444288888511110a2222144444288888511110a2222144444288888511110a22221444442, 0, 0, 0⟩]

def rootPools : List (List ℕ) := [[63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [4032, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]]

def suffixChoices : List (List W) := (fullInputs.drop 6).sublists

def suffixAt (i : ℕ) : List W := suffixChoices[i]?.getD []

def coveredSuffix (s : List W) : Prop :=
  (fullInputs.take 6).sublists.all (fun a =>
    if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 (a ++ s) then rootPools.contains ((a ++ s).map W.tt) else true) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffixCount : suffixChoices.length = 64 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_0 : coveredSuffix (suffixAt 0) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_1 : coveredSuffix (suffixAt 1) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_2 : coveredSuffix (suffixAt 2) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_3 : coveredSuffix (suffixAt 3) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_4 : coveredSuffix (suffixAt 4) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_5 : coveredSuffix (suffixAt 5) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_6 : coveredSuffix (suffixAt 6) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_7 : coveredSuffix (suffixAt 7) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_8 : coveredSuffix (suffixAt 8) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_9 : coveredSuffix (suffixAt 9) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_10 : coveredSuffix (suffixAt 10) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_11 : coveredSuffix (suffixAt 11) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_12 : coveredSuffix (suffixAt 12) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_13 : coveredSuffix (suffixAt 13) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_14 : coveredSuffix (suffixAt 14) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_15 : coveredSuffix (suffixAt 15) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_16 : coveredSuffix (suffixAt 16) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_17 : coveredSuffix (suffixAt 17) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_18 : coveredSuffix (suffixAt 18) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_19 : coveredSuffix (suffixAt 19) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_20 : coveredSuffix (suffixAt 20) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_21 : coveredSuffix (suffixAt 21) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_22 : coveredSuffix (suffixAt 22) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_23 : coveredSuffix (suffixAt 23) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_24 : coveredSuffix (suffixAt 24) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_25 : coveredSuffix (suffixAt 25) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_26 : coveredSuffix (suffixAt 26) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_27 : coveredSuffix (suffixAt 27) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_28 : coveredSuffix (suffixAt 28) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_29 : coveredSuffix (suffixAt 29) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_30 : coveredSuffix (suffixAt 30) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_31 : coveredSuffix (suffixAt 31) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_32 : coveredSuffix (suffixAt 32) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_33 : coveredSuffix (suffixAt 33) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_34 : coveredSuffix (suffixAt 34) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_35 : coveredSuffix (suffixAt 35) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_36 : coveredSuffix (suffixAt 36) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_37 : coveredSuffix (suffixAt 37) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_38 : coveredSuffix (suffixAt 38) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_39 : coveredSuffix (suffixAt 39) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_40 : coveredSuffix (suffixAt 40) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_41 : coveredSuffix (suffixAt 41) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_42 : coveredSuffix (suffixAt 42) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_43 : coveredSuffix (suffixAt 43) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_44 : coveredSuffix (suffixAt 44) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_45 : coveredSuffix (suffixAt 45) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_46 : coveredSuffix (suffixAt 46) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_47 : coveredSuffix (suffixAt 47) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_48 : coveredSuffix (suffixAt 48) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_49 : coveredSuffix (suffixAt 49) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_50 : coveredSuffix (suffixAt 50) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_51 : coveredSuffix (suffixAt 51) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_52 : coveredSuffix (suffixAt 52) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_53 : coveredSuffix (suffixAt 53) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_54 : coveredSuffix (suffixAt 54) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_55 : coveredSuffix (suffixAt 55) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_56 : coveredSuffix (suffixAt 56) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_57 : coveredSuffix (suffixAt 57) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_58 : coveredSuffix (suffixAt 58) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_59 : coveredSuffix (suffixAt 59) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_60 : coveredSuffix (suffixAt 60) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_61 : coveredSuffix (suffixAt 61) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_62 : coveredSuffix (suffixAt 62) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffix_63 : coveredSuffix (suffixAt 63) := by
  unfold coveredSuffix
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allSuffixes : ∀ i ∈ List.range 64, coveredSuffix (suffixAt i) :=
  (ball_cons suffix_0 (ball_cons suffix_1 (ball_cons suffix_2 (ball_cons suffix_3 (ball_cons suffix_4 (ball_cons suffix_5 (ball_cons suffix_6 (ball_cons suffix_7 (ball_cons suffix_8 (ball_cons suffix_9 (ball_cons suffix_10 (ball_cons suffix_11 (ball_cons suffix_12 (ball_cons suffix_13 (ball_cons suffix_14 (ball_cons suffix_15 (ball_cons suffix_16 (ball_cons suffix_17 (ball_cons suffix_18 (ball_cons suffix_19 (ball_cons suffix_20 (ball_cons suffix_21 (ball_cons suffix_22 (ball_cons suffix_23 (ball_cons suffix_24 (ball_cons suffix_25 (ball_cons suffix_26 (ball_cons suffix_27 (ball_cons suffix_28 (ball_cons suffix_29 (ball_cons suffix_30 (ball_cons suffix_31 (ball_cons suffix_32 (ball_cons suffix_33 (ball_cons suffix_34 (ball_cons suffix_35 (ball_cons suffix_36 (ball_cons suffix_37 (ball_cons suffix_38 (ball_cons suffix_39 (ball_cons suffix_40 (ball_cons suffix_41 (ball_cons suffix_42 (ball_cons suffix_43 (ball_cons suffix_44 (ball_cons suffix_45 (ball_cons suffix_46 (ball_cons suffix_47 (ball_cons suffix_48 (ball_cons suffix_49 (ball_cons suffix_50 (ball_cons suffix_51 (ball_cons suffix_52 (ball_cons suffix_53 (ball_cons suffix_54 (ball_cons suffix_55 (ball_cons suffix_56 (ball_cons suffix_57 (ball_cons suffix_58 (ball_cons suffix_59 (ball_cons suffix_60 (ball_cons suffix_61 (ball_cons suffix_62 (ball_cons suffix_63 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

lemma fullCoverage (l : List W) (hl : l ∈ fullInputs.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13)) :
    l.map W.tt ∈ rootPools := by
  obtain ⟨hlsub, hok⟩ := List.mem_filter.mp hl
  have hsub : List.Sublist l (fullInputs.take 6 ++ fullInputs.drop 6) := by
    simpa only [List.take_append_drop] using List.mem_sublists.mp hlsub
  obtain ⟨left, right, rfl, hleft, hright⟩ := List.sublist_append_iff.mp hsub
  have hr : right ∈ suffixChoices := List.mem_sublists.mpr hright
  obtain ⟨i, hi, hr⟩ := List.mem_iff_getElem.mp hr
  have hri : suffixAt i = right := by
    simp only [suffixAt, List.getElem?_eq_getElem hi, Option.getD_some, hr]
  have hi64 : i < 64 := suffixCount ▸ hi
  have hchecked := allSuffixes i (List.mem_range.mpr hi64)
  rw [hri] at hchecked
  unfold coveredSuffix at hchecked
  have hcase := List.all_eq_true.mp hchecked left (List.mem_sublists.mpr hleft)
  simpa only [hok, ite_true, List.contains_iff_mem] using hcase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullSpec : checkNode INP_ALL 68719476735 12940497438 55778979297 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] fullInputs = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootBlocks : ∀ x ∈ rootPools, blockedPool x :=
  (ball_cons closed_4095 (ball_cons closed_4094 (ball_cons closed_4093 (ball_cons closed_4091 (ball_cons closed_4087 (ball_cons closed_4079 (ball_cons closed_4063 (ball_cons closed_4031 (ball_cons closed_3967 (ball_cons closed_3839 (ball_cons closed_3583 (ball_cons closed_3071 (ball_cons closed_2047 (ball_cons closed_4030 (ball_cons closed_4029 (ball_cons closed_4027 (ball_cons closed_4023 (ball_cons closed_4015 (ball_cons closed_3999 (ball_cons closed_3966 (ball_cons closed_3965 (ball_cons closed_3963 (ball_cons closed_3959 (ball_cons closed_3951 (ball_cons closed_3935 (ball_cons closed_3838 (ball_cons closed_3837 (ball_cons closed_3835 (ball_cons closed_3831 (ball_cons closed_3823 (ball_cons closed_3807 (ball_cons closed_3582 (ball_cons closed_3581 (ball_cons closed_3579 (ball_cons closed_3575 (ball_cons closed_3567 (ball_cons closed_3551 (ball_cons closed_3070 (ball_cons closed_3069 (ball_cons closed_3067 (ball_cons closed_3063 (ball_cons closed_3055 (ball_cons closed_3039 (ball_cons closed_2046 (ball_cons closed_2045 (ball_cons closed_2043 (ball_cons closed_2039 (ball_cons closed_2031 (ball_cons closed_2015 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute INP_ALL CELL_FULL 13 13 := by
  apply prove_submat INP_ALL fullSpec ball_nil
  right
  intro l hl zs htrace hbudget
  exact rootBlocks _ (fullCoverage l hl) zs htrace hbudget

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (12940497438 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM INP_ALL CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_125417__k14.Foudress

namespace PEqualNP.Outside.V_meta_125417__k14.Witness

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.and, [9, 19]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [18, 20]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.and, [17, 23]⟩,
    ⟨GateOp.or, [22, 24]⟩], 25⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by decide
theorem size : witness.size ≤ 14 := by decide
theorem represents : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 12940497438 (6 * i.val + j.val)) witness := by decide +kernel

end PEqualNP.Outside.V_meta_125417__k14.Witness

open PEqualNP.Outside.V_meta_125417__k14.Witness in
theorem PEqualNP.Outside.V_meta_125417__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12940497438 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12940497438 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, legal, earlier, size, represents⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  have hs : C.size ≤ 13 := by omega
  have huc : PEqualNP.Outside.V_meta_125417__k14.Foudress.uCount C.gates ≤ 13 :=
    le_trans (PEqualNP.Outside.V_meta_125417__k14.Foudress.uCount_le_length C.gates) hs
  exact PEqualNP.Outside.V_meta_125417__k14.Foudress.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    hs huc hr
