import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125294__k14.Foudress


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
def TARGET_FULL : ℕ := 4047933913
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
lemma hGOAL_eq : enc (allCells.map (fun p => (4047933913 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

def uNB (code M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let iw := mkInpw (poolFrom code) M target lanes
  checkNode (poolFrom code) M target ngoal m60 guard binit K lanes iw &&
    (((iw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K 13 s.ls s.pz s.ws))

theorem uN (code M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ))
    (hL : ∀ p ∈ lanes, SubRefute (poolFrom code) p.1 (p.2 - 1) 13)
    (h : uNB code M target ngoal m60 guard binit K lanes = true) :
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

lemma p4095_0_h : uNB 4095 0x596000580 0x90000180 0x506000400 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_0 : SubRefute (pF 4095) 0x596000580 5 13 := uN 4095 0x596000580 0x90000180 0x506000400 0xfffff 0x0 0x0 5 [] bN p4095_0_h
lemma p4095_1_h : uNB 4095 0x79e000780 0x90000180 0x70e000600 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_1 : SubRefute (pF 4095) 0x79e000780 5 13 := uN 4095 0x79e000780 0x90000180 0x70e000600 0xffffffff 0x0 0x0 5 [] bN p4095_1_h
lemma p4095_2_h : uNB 4095 0x38e00038e 0x80000188 0x30e000206 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_2 : SubRefute (pF 4095) 0x38e00038e 5 13 := uN 4095 0x38e00038e 0x80000188 0x30e000206 0xffffffff 0x0 0x0 5 [] bN p4095_2_h
lemma p4095_3_h : uNB 4095 0x71c00071c 0x10000118 0x70c000604 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_3 : SubRefute (pF 4095) 0x71c00071c 5 13 := uN 4095 0x71c00071c 0x10000118 0x70c000604 0xffffffff 0x0 0x0 5 [] bN p4095_3_h
lemma p4095_4_h : uNB 4095 0x1e00079e 0x10000198 0xe000606 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_4 : SubRefute (pF 4095) 0x1e00079e 6 13 := uN 4095 0x1e00079e 0x10000198 0xe000606 0x7ffffffff 0x0 0x0 6 [] bN p4095_4_h
lemma p4095_5_h : uNB 4095 0x78000079e 0x80000198 0x700000606 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_5 : SubRefute (pF 4095) 0x78000079e 6 13 := uN 4095 0x78000079e 0x80000198 0x700000606 0x7ffffffff 0x0 0x0 6 [] bN p4095_5_h
lemma p4095_6_h : uNB 4095 0x596000596 0x90000190 0x506000406 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_6 : SubRefute (pF 4095) 0x596000596 6 13 := uN 4095 0x596000596 0x90000190 0x506000406 0x7ffffffff 0x0 0x0 6 [] bN p4095_6_h
lemma p4095_7_h : uNB 4095 0x69a00069a 0x90000098 0x60a000602 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_7 : SubRefute (pF 4095) 0x69a00069a 6 13 := uN 4095 0x69a00069a 0x90000098 0x60a000602 0x7ffffffff 0x0 0x0 6 [] bN p4095_7_h
lemma p4095_8_h : uNB 4095 0x79e00079e 0x90000198 0x70e000606 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x69a00069a,7),(0x596000596,7),(0x78000079e,7),(0x1e00079e,7),(0x71c00071c,6),(0x38e00038e,6),(0x79e000780,6),(0x596000580,6)] = true := by decide +kernel
lemma p4095_8 : SubRefute (pF 4095) 0x79e00079e 7 13 := uN 4095 0x79e00079e 0x90000198 0x70e000606 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x69a00069a,7),(0x596000596,7),(0x78000079e,7),(0x1e00079e,7),(0x71c00071c,6),(0x38e00038e,6),(0x79e000780,6),(0x596000580,6)] (bC p4095_7 (bC p4095_6 (bC p4095_5 (bC p4095_4 (bC p4095_3 (bC p4095_2 (bC p4095_1 (bC p4095_0 bN)))))))) p4095_8_h
lemma p4095_9_h : uNB 4095 0x1e01e780 0x10008180 0xe016600 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_9 : SubRefute (pF 4095) 0x1e01e780 5 13 := uN 4095 0x1e01e780 0x10008180 0xe016600 0xffffffff 0x0 0x0 5 [] bN p4095_9_h
lemma p4095_10_h : uNB 4095 0x38000e380 0x80008180 0x300006200 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_10 : SubRefute (pF 4095) 0x38000e380 5 13 := uN 4095 0x38000e380 0x80008180 0x300006200 0xfffff 0x0 0x0 5 [] bN p4095_10_h
lemma p4095_11_h : uNB 4095 0x78001e780 0x80008180 0x700016600 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_11 : SubRefute (pF 4095) 0x78001e780 5 13 := uN 4095 0x78001e780 0x80008180 0x700016600 0xffffffff 0x0 0x0 5 [] bN p4095_11_h
lemma p4095_12_h : uNB 4095 0x38e00e380 0x80008180 0x30e006200 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_12 : SubRefute (pF 4095) 0x38e00e380 5 13 := uN 4095 0x38e00e380 0x80008180 0x30e006200 0xffffffff 0x0 0x0 5 [] bN p4095_12_h
lemma p4095_13_h : uNB 4095 0x596016580 0x90000180 0x506016400 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_13 : SubRefute (pF 4095) 0x596016580 5 13 := uN 4095 0x596016580 0x90000180 0x506016400 0xffffffff 0x0 0x0 5 [] bN p4095_13_h
lemma p4095_14_h : uNB 4095 0x69a01a680 0x90008080 0x60a012600 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_14 : SubRefute (pF 4095) 0x69a01a680 5 13 := uN 4095 0x69a01a680 0x90008080 0x60a012600 0xffffffff 0x0 0x0 5 [] bN p4095_14_h
lemma p4095_15_h : uNB 4095 0x79e01e780 0x90008180 0x70e016600 0x7fffffffffffff 0x820820820820 0x861861861861 7 [(0x69a01a680,6),(0x596016580,6),(0x38e00e380,6),(0x79e000780,6),(0x596000580,6),(0x78001e780,6),(0x38000e380,6),(0x1e01e780,6)] = true := by decide +kernel
lemma p4095_15 : SubRefute (pF 4095) 0x79e01e780 7 13 := uN 4095 0x79e01e780 0x90008180 0x70e016600 0x7fffffffffffff 0x820820820820 0x861861861861 7 [(0x69a01a680,6),(0x596016580,6),(0x38e00e380,6),(0x79e000780,6),(0x596000580,6),(0x78001e780,6),(0x38000e380,6),(0x1e01e780,6)] (bC p4095_14 (bC p4095_13 (bC p4095_12 (bC p4095_1 (bC p4095_0 (bC p4095_11 (bC p4095_10 (bC p4095_9 bN)))))))) p4095_15_h
lemma p4095_16_h : uNB 4095 0x1a00069a 0x10000098 0xa000602 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_16 : SubRefute (pF 4095) 0x1a00069a 5 13 := uN 4095 0x1a00069a 0x10000098 0xa000602 0xfffff 0x0 0x0 5 [] bN p4095_16_h
lemma p4095_17_h : uNB 4095 0x68001a01a 0x80008018 0x600012002 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_17 : SubRefute (pF 4095) 0x68001a01a 5 13 := uN 4095 0x68001a01a 0x80008018 0x600012002 0xfffff 0x0 0x0 5 [] bN p4095_17_h
lemma p4095_18_h : uNB 4095 0x69a00001a 0x90000018 0x60a000002 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_18 : SubRefute (pF 4095) 0x69a00001a 5 13 := uN 4095 0x69a00001a 0x90000018 0x60a000002 0xfffff 0x0 0x0 5 [] bN p4095_18_h
lemma p4095_19_h : uNB 4095 0x1a01a69a 0x10008098 0xa012602 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_19 : SubRefute (pF 4095) 0x1a01a69a 6 13 := uN 4095 0x1a01a69a 0x10008098 0xa012602 0x7ffffffff 0x0 0x0 6 [] bN p4095_19_h
lemma p4095_20_h : uNB 4095 0x68001a69a 0x80008098 0x600012602 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_20 : SubRefute (pF 4095) 0x68001a69a 6 13 := uN 4095 0x68001a69a 0x80008098 0x600012602 0x7ffffffff 0x0 0x0 6 [] bN p4095_20_h
lemma p4095_21_h : uNB 4095 0x69a01a01a 0x90008018 0x60a012002 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_21 : SubRefute (pF 4095) 0x69a01a01a 6 13 := uN 4095 0x69a01a01a 0x90008018 0x60a012002 0x7ffffffff 0x0 0x0 6 [] bN p4095_21_h
lemma p4095_22_h : uNB 4095 0x69a01a69a 0x90008098 0x60a012602 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0x69a01a01a,7),(0x69a00069a,7),(0x68001a69a,7),(0x1a01a69a,7),(0x69a01a680,6),(0x69a00001a,6),(0x68001a01a,6),(0x1a00069a,6)] = true := by decide +kernel
lemma p4095_22 : SubRefute (pF 4095) 0x69a01a69a 7 13 := uN 4095 0x69a01a69a 0x90008098 0x60a012602 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0x69a01a01a,7),(0x69a00069a,7),(0x68001a69a,7),(0x1a01a69a,7),(0x69a01a680,6),(0x69a00001a,6),(0x68001a01a,6),(0x1a00069a,6)] (bC p4095_21 (bC p4095_7 (bC p4095_20 (bC p4095_19 (bC p4095_14 (bC p4095_18 (bC p4095_17 (bC p4095_16 bN)))))))) p4095_22_h
lemma p4095_23_h : uNB 4095 0x1c71c 0x8118 0x14604 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_23 : SubRefute (pF 4095) 0x1c71c 5 13 := uN 4095 0x1c71c 0x8118 0x14604 0xfffff 0x0 0x0 5 [] bN p4095_23_h
lemma p4095_24_h : uNB 4095 0x1c00071c 0x10000118 0xc000604 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_24 : SubRefute (pF 4095) 0x1c00071c 5 13 := uN 4095 0x1c00071c 0x10000118 0xc000604 0xfffff 0x0 0x0 5 [] bN p4095_24_h
lemma p4095_25_h : uNB 4095 0x1e79e 0x8198 0x16606 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_25 : SubRefute (pF 4095) 0x1e79e 6 13 := uN 4095 0x1e79e 0x8198 0x16606 0x7ffffffff 0x0 0x0 6 [] bN p4095_25_h
lemma p4095_26_h : uNB 4095 0x1c01c71c 0x10008118 0xc014604 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_26 : SubRefute (pF 4095) 0x1c01c71c 6 13 := uN 4095 0x1c01c71c 0x10008118 0xc014604 0x7ffffffff 0x0 0x0 6 [] bN p4095_26_h
lemma p4095_27_h : uNB 4095 0x1e01e79e 0x10008198 0xe016606 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x1c01c71c,7),(0x1a01a69a,7),(0x1e00079e,7),(0x1e79e,7),(0x1e01e780,6),(0x1c00071c,6),(0x1a00069a,6),(0x1c71c,6)] = true := by decide +kernel
lemma p4095_27 : SubRefute (pF 4095) 0x1e01e79e 7 13 := uN 4095 0x1e01e79e 0x10008198 0xe016606 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x1c01c71c,7),(0x1a01a69a,7),(0x1e00079e,7),(0x1e79e,7),(0x1e01e780,6),(0x1c00071c,6),(0x1a00069a,6),(0x1c71c,6)] (bC p4095_26 (bC p4095_19 (bC p4095_4 (bC p4095_25 (bC p4095_9 (bC p4095_24 (bC p4095_16 (bC p4095_23 bN)))))))) p4095_27_h
lemma p4095_28_h : uNB 4095 0x580016596 0x80000190 0x500016406 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_28 : SubRefute (pF 4095) 0x580016596 5 13 := uN 4095 0x580016596 0x80000190 0x500016406 0xffffffff 0x0 0x0 5 [] bN p4095_28_h
lemma p4095_29_h : uNB 4095 0x70001c71c 0x8118 0x700014604 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_29 : SubRefute (pF 4095) 0x70001c71c 5 13 := uN 4095 0x70001c71c 0x8118 0x700014604 0xffffffff 0x0 0x0 5 [] bN p4095_29_h
lemma p4095_30_h : uNB 4095 0x38000e38e 0x80008188 0x300006206 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_30 : SubRefute (pF 4095) 0x38000e38e 6 13 := uN 4095 0x38000e38e 0x80008188 0x300006206 0x7ffffffff 0x0 0x0 6 [] bN p4095_30_h
lemma p4095_31_h : uNB 4095 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x68001a69a,7),(0x38000e38e,7),(0x78000079e,7),(0x1e79e,7),(0x70001c71c,6),(0x580016596,6),(0x78001e780,6),(0x38000e380,6)] = true := by decide +kernel
lemma p4095_31 : SubRefute (pF 4095) 0x78001e79e 7 13 := uN 4095 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x68001a69a,7),(0x38000e38e,7),(0x78000079e,7),(0x1e79e,7),(0x70001c71c,6),(0x580016596,6),(0x78001e780,6),(0x38000e380,6)] (bC p4095_20 (bC p4095_30 (bC p4095_5 (bC p4095_25 (bC p4095_29 (bC p4095_28 (bC p4095_11 (bC p4095_10 bN)))))))) p4095_31_h
lemma p4095_32 : SubRefute (pF 4095) 0x79e00079e 7 13 := tP (pF 4095) (pF 4095) 0x79e00079e 7 7 (by decide +kernel) (by decide +kernel) p4095_8
lemma p4095_33 : SubRefute (pF 4095) 0x79e01e780 7 13 := tP (pF 4095) (pF 4095) 0x79e01e780 7 7 (by decide +kernel) (by decide +kernel) p4095_15
lemma p4095_34 : SubRefute (pF 4095) 0x69a01a69a 7 13 := tP (pF 4095) (pF 4095) 0x69a01a69a 7 7 (by decide +kernel) (by decide +kernel) p4095_22
lemma p4095_35_h : uNB 4095 0x79e01e79e 0x90008198 0x70e016606 0x7ffffffffffffffffffffff 0x820820820820 0x820820820820 8 [(0x69a01a69a,8),(0x79e01e780,8),(0x79e00079e,8),(0x78001e79e,8),(0x1e01e79e,8),(0x69a01a69a,8),(0x79e01e780,8),(0x79e00079e,8)] = true := by decide +kernel
lemma p4095_35 : SubRefute (pF 4095) 0x79e01e79e 8 13 := uN 4095 0x79e01e79e 0x90008198 0x70e016606 0x7ffffffffffffffffffffff 0x820820820820 0x820820820820 8 [(0x69a01a69a,8),(0x79e01e780,8),(0x79e00079e,8),(0x78001e79e,8),(0x1e01e79e,8),(0x69a01a69a,8),(0x79e01e780,8),(0x79e00079e,8)] (bC p4095_34 (bC p4095_33 (bC p4095_32 (bC p4095_31 (bC p4095_27 (bC p4095_22 (bC p4095_15 (bC p4095_8 bN)))))))) p4095_35_h
lemma p4095_36_h : uNB 4095 0x2e000bae 0x20000188 0xe000a26 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_36 : SubRefute (pF 4095) 0x2e000bae 5 13 := uN 4095 0x2e000bae 0x20000188 0xe000a26 0xffffffff 0x0 0x0 5 [] bN p4095_36_h
lemma p4095_37_h : uNB 4095 0x38000038e 0x80000188 0x300000206 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_37 : SubRefute (pF 4095) 0x38000038e 5 13 := uN 4095 0x38000038e 0x80000188 0x300000206 0xfffff 0x0 0x0 5 [] bN p4095_37_h
lemma p4095_38_h : uNB 4095 0xb80000bae 0x80000188 0xb00000a26 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_38 : SubRefute (pF 4095) 0xb80000bae 5 13 := uN 4095 0xb80000bae 0x80000188 0xb00000a26 0xffffffff 0x0 0x0 5 [] bN p4095_38_h
lemma p4095_39_h : uNB 4095 0x9a6000980 0xa0000180 0x906000800 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_39 : SubRefute (pF 4095) 0x9a6000980 5 13 := uN 4095 0x9a6000980 0xa0000180 0x906000800 0xfffff 0x0 0x0 5 [] bN p4095_39_h
lemma p4095_40_h : uNB 4095 0xbae000b80 0xa0000180 0xb0e000a00 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_40 : SubRefute (pF 4095) 0xbae000b80 5 13 := uN 4095 0xbae000b80 0xa0000180 0xb0e000a00 0xffffffff 0x0 0x0 5 [] bN p4095_40_h
lemma p4095_41_h : uNB 4095 0x9a60009a6 0xa0000180 0x906000826 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_41 : SubRefute (pF 4095) 0x9a60009a6 5 13 := uN 4095 0x9a60009a6 0xa0000180 0x906000826 0xffffffff 0x0 0x0 5 [] bN p4095_41_h
lemma p4095_42_h : uNB 4095 0xaaa000aaa 0xa0000088 0xa0a000a22 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_42 : SubRefute (pF 4095) 0xaaa000aaa 5 13 := uN 4095 0xaaa000aaa 0xa0000088 0xa0a000a22 0xffffffff 0x0 0x0 5 [] bN p4095_42_h
lemma p4095_43_h : uNB 4095 0xbae000bae 0xa0000188 0xb0e000a26 0x7fffffffffffff 0x820820820820 0x861861861861 7 [(0xaaa000aaa,6),(0x9a60009a6,6),(0x38e00038e,6),(0xbae000b80,6),(0x9a6000980,6),(0xb80000bae,6),(0x38000038e,6),(0x2e000bae,6)] = true := by decide +kernel
lemma p4095_43 : SubRefute (pF 4095) 0xbae000bae 7 13 := uN 4095 0xbae000bae 0xa0000188 0xb0e000a26 0x7fffffffffffff 0x820820820820 0x861861861861 7 [(0xaaa000aaa,6),(0x9a60009a6,6),(0x38e00038e,6),(0xbae000b80,6),(0x9a6000980,6),(0xb80000bae,6),(0x38000038e,6),(0x2e000bae,6)] (bC p4095_42 (bC p4095_41 (bC p4095_2 (bC p4095_40 (bC p4095_39 (bC p4095_38 (bC p4095_37 (bC p4095_36 bN)))))))) p4095_43_h
lemma p4095_44_h : uNB 4095 0xaaa02a000 0xa0028000 0xa0a002000 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_44 : SubRefute (pF 4095) 0xaaa02a000 5 13 := uN 4095 0xaaa02a000 0xa0028000 0xa0a002000 0xfffff 0x0 0x0 5 [] bN p4095_44_h
lemma p4095_45_h : uNB 4095 0xbae02e000 0xa0028000 0xb0e006000 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_45 : SubRefute (pF 4095) 0xbae02e000 5 13 := uN 4095 0xbae02e000 0xa0028000 0xb0e006000 0xffffffff 0x0 0x0 5 [] bN p4095_45_h
lemma p4095_46_h : uNB 4095 0xb2c02cb00 0x20028100 0xb0c004a00 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_46 : SubRefute (pF 4095) 0xb2c02cb00 5 13 := uN 4095 0xb2c02cb00 0x20028100 0xb0c004a00 0xffffffff 0x0 0x0 5 [] bN p4095_46_h
lemma p4095_47_h : uNB 4095 0x2e02eb80 0x20028180 0xe006a00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_47 : SubRefute (pF 4095) 0x2e02eb80 6 13 := uN 4095 0x2e02eb80 0x20028180 0xe006a00 0x7ffffffff 0x0 0x0 6 [] bN p4095_47_h
lemma p4095_48_h : uNB 4095 0xb8002eb80 0x80028180 0xb00006a00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_48 : SubRefute (pF 4095) 0xb8002eb80 6 13 := uN 4095 0xb8002eb80 0x80028180 0xb00006a00 0x7ffffffff 0x0 0x0 6 [] bN p4095_48_h
lemma p4095_49_h : uNB 4095 0x9a6026980 0xa0020180 0x906006800 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_49 : SubRefute (pF 4095) 0x9a6026980 6 13 := uN 4095 0x9a6026980 0xa0020180 0x906006800 0x7ffffffff 0x0 0x0 6 [] bN p4095_49_h
lemma p4095_50_h : uNB 4095 0xaaa02aa80 0xa0028080 0xa0a002a00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_50 : SubRefute (pF 4095) 0xaaa02aa80 6 13 := uN 4095 0xaaa02aa80 0xa0028080 0xa0a002a00 0x7ffffffff 0x0 0x0 6 [] bN p4095_50_h
lemma p4095_51_h : uNB 4095 0xbae02eb80 0xa0028180 0xb0e006a00 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xaaa02aa80,7),(0x9a6026980,7),(0xb8002eb80,7),(0x2e02eb80,7),(0xb2c02cb00,6),(0x38e00e380,6),(0xbae02e000,6),(0xaaa02a000,6)] = true := by decide +kernel
lemma p4095_51 : SubRefute (pF 4095) 0xbae02eb80 7 13 := uN 4095 0xbae02eb80 0xa0028180 0xb0e006a00 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xaaa02aa80,7),(0x9a6026980,7),(0xb8002eb80,7),(0x2e02eb80,7),(0xb2c02cb00,6),(0x38e00e380,6),(0xbae02e000,6),(0xaaa02a000,6)] (bC p4095_50 (bC p4095_49 (bC p4095_48 (bC p4095_47 (bC p4095_46 (bC p4095_12 (bC p4095_45 (bC p4095_44 bN)))))))) p4095_51_h
lemma p4095_52_h : uNB 4095 0x2a02aa80 0x20028080 0xa002a00 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_52 : SubRefute (pF 4095) 0x2a02aa80 5 13 := uN 4095 0x2a02aa80 0x20028080 0xa002a00 0xfffff 0x0 0x0 5 [] bN p4095_52_h
lemma p4095_53_h : uNB 4095 0xa8002a02a 0x80028008 0xa00002022 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_53 : SubRefute (pF 4095) 0xa8002a02a 5 13 := uN 4095 0xa8002a02a 0x80028008 0xa00002022 0xfffff 0x0 0x0 5 [] bN p4095_53_h
lemma p4095_54_h : uNB 4095 0x2a02aaaa 0x20028088 0xa002a22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_54 : SubRefute (pF 4095) 0x2a02aaaa 6 13 := uN 4095 0x2a02aaaa 0x20028088 0xa002a22 0x7ffffffff 0x0 0x0 6 [] bN p4095_54_h
lemma p4095_55_h : uNB 4095 0xa8002aaaa 0x80028088 0xa00002a22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_55 : SubRefute (pF 4095) 0xa8002aaaa 6 13 := uN 4095 0xa8002aaaa 0x80028088 0xa00002a22 0x7ffffffff 0x0 0x0 6 [] bN p4095_55_h
lemma p4095_56_h : uNB 4095 0xaaa02a02a 0xa0028008 0xa0a002022 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_56 : SubRefute (pF 4095) 0xaaa02a02a 6 13 := uN 4095 0xaaa02a02a 0xa0028008 0xa0a002022 0x7ffffffff 0x0 0x0 6 [] bN p4095_56_h
lemma p4095_57_h : uNB 4095 0xaaa02aaaa 0xa0028088 0xa0a002a22 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0xaaa02aa80,7),(0xaaa02a02a,7),(0xa8002aaaa,7),(0x2a02aaaa,7),(0xaaa02a000,6),(0xaaa000aaa,6),(0xa8002a02a,6),(0x2a02aa80,6)] = true := by decide +kernel
lemma p4095_57 : SubRefute (pF 4095) 0xaaa02aaaa 7 13 := uN 4095 0xaaa02aaaa 0xa0028088 0xa0a002a22 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0xaaa02aa80,7),(0xaaa02a02a,7),(0xa8002aaaa,7),(0x2a02aaaa,7),(0xaaa02a000,6),(0xaaa000aaa,6),(0xa8002a02a,6),(0x2a02aa80,6)] (bC p4095_50 (bC p4095_56 (bC p4095_55 (bC p4095_54 (bC p4095_44 (bC p4095_42 (bC p4095_53 (bC p4095_52 bN)))))))) p4095_57_h
lemma p4095_58_h : uNB 4095 0x2cb2c 0x28108 0x4a24 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_58 : SubRefute (pF 4095) 0x2cb2c 5 13 := uN 4095 0x2cb2c 0x28108 0x4a24 0xfffff 0x0 0x0 5 [] bN p4095_58_h
lemma p4095_59_h : uNB 4095 0x2c02cb00 0x20028100 0xc004a00 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_59 : SubRefute (pF 4095) 0x2c02cb00 5 13 := uN 4095 0x2c02cb00 0x20028100 0xc004a00 0xfffff 0x0 0x0 5 [] bN p4095_59_h
lemma p4095_60_h : uNB 4095 0x2ebae 0x28188 0x6a26 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_60 : SubRefute (pF 4095) 0x2ebae 6 13 := uN 4095 0x2ebae 0x28188 0x6a26 0x7ffffffff 0x0 0x0 6 [] bN p4095_60_h
lemma p4095_61_h : uNB 4095 0x2c02cb2c 0x20028108 0xc004a24 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_61 : SubRefute (pF 4095) 0x2c02cb2c 6 13 := uN 4095 0x2c02cb2c 0x20028108 0xc004a24 0x7ffffffff 0x0 0x0 6 [] bN p4095_61_h
lemma p4095_62_h : uNB 4095 0x2e02ebae 0x20028188 0xe006a26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x2c02cb2c,7),(0x2a02aaaa,7),(0x2e02eb80,7),(0x2ebae,7),(0x2c02cb00,6),(0x2a02aa80,6),(0x2e000bae,6),(0x2cb2c,6)] = true := by decide +kernel
lemma p4095_62 : SubRefute (pF 4095) 0x2e02ebae 7 13 := uN 4095 0x2e02ebae 0x20028188 0xe006a26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x2c02cb2c,7),(0x2a02aaaa,7),(0x2e02eb80,7),(0x2ebae,7),(0x2c02cb00,6),(0x2a02aa80,6),(0x2e000bae,6),(0x2cb2c,6)] (bC p4095_61 (bC p4095_54 (bC p4095_47 (bC p4095_60 (bC p4095_59 (bC p4095_52 (bC p4095_36 (bC p4095_58 bN)))))))) p4095_62_h
lemma p4095_63_h : uNB 4095 0x980026980 0x80020180 0x900006800 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_63 : SubRefute (pF 4095) 0x980026980 5 13 := uN 4095 0x980026980 0x80020180 0x900006800 0xfffff 0x0 0x0 5 [] bN p4095_63_h
lemma p4095_64_h : uNB 4095 0x9800269a6 0x80020180 0x900006826 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_64 : SubRefute (pF 4095) 0x9800269a6 5 13 := uN 4095 0x9800269a6 0x80020180 0x900006826 0xffffffff 0x0 0x0 5 [] bN p4095_64_h
lemma p4095_65_h : uNB 4095 0xb0002cb2c 0x28108 0xb00004a24 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_65 : SubRefute (pF 4095) 0xb0002cb2c 5 13 := uN 4095 0xb0002cb2c 0x28108 0xb00004a24 0xffffffff 0x0 0x0 5 [] bN p4095_65_h
lemma p4095_66_h : uNB 4095 0xb8002ebae 0x80028188 0xb00006a26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xa8002aaaa,7),(0x38000e38e,7),(0xb8002eb80,7),(0x2ebae,7),(0xb0002cb2c,6),(0x9800269a6,6),(0x980026980,6),(0x38000e380,6)] = true := by decide +kernel
lemma p4095_66 : SubRefute (pF 4095) 0xb8002ebae 7 13 := uN 4095 0xb8002ebae 0x80028188 0xb00006a26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xa8002aaaa,7),(0x38000e38e,7),(0xb8002eb80,7),(0x2ebae,7),(0xb0002cb2c,6),(0x9800269a6,6),(0x980026980,6),(0x38000e380,6)] (bC p4095_55 (bC p4095_30 (bC p4095_48 (bC p4095_60 (bC p4095_65 (bC p4095_64 (bC p4095_63 (bC p4095_10 bN)))))))) p4095_66_h
lemma p4095_67 : SubRefute (pF 4095) 0xbae000bae 7 13 := tP (pF 4095) (pF 4095) 0xbae000bae 7 7 (by decide +kernel) (by decide +kernel) p4095_43
lemma p4095_68 : SubRefute (pF 4095) 0xbae02eb80 7 13 := tP (pF 4095) (pF 4095) 0xbae02eb80 7 7 (by decide +kernel) (by decide +kernel) p4095_51
lemma p4095_69 : SubRefute (pF 4095) 0xaaa02aaaa 7 13 := tP (pF 4095) (pF 4095) 0xaaa02aaaa 7 7 (by decide +kernel) (by decide +kernel) p4095_57
lemma p4095_70_h : uNB 4095 0xbae02ebae 0xa0028188 0xb0e006a26 0x7ffffffffffffffffffffff 0x820820820820 0x820820820820 8 [(0xaaa02aaaa,8),(0xbae02eb80,8),(0xbae000bae,8),(0xb8002ebae,8),(0x2e02ebae,8),(0xaaa02aaaa,8),(0xbae02eb80,8),(0xbae000bae,8)] = true := by decide +kernel
lemma p4095_70 : SubRefute (pF 4095) 0xbae02ebae 8 13 := uN 4095 0xbae02ebae 0xa0028188 0xb0e006a26 0x7ffffffffffffffffffffff 0x820820820820 0x820820820820 8 [(0xaaa02aaaa,8),(0xbae02eb80,8),(0xbae000bae,8),(0xb8002ebae,8),(0x2e02ebae,8),(0xaaa02aaaa,8),(0xbae02eb80,8),(0xbae000bae,8)] (bC p4095_69 (bC p4095_68 (bC p4095_67 (bC p4095_66 (bC p4095_62 (bC p4095_57 (bC p4095_51 (bC p4095_43 bN)))))))) p4095_70_h
lemma p4095_71_h : uNB 4095 0xd34000d34 0x30000110 0xd04000c24 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_71 : SubRefute (pF 4095) 0xd34000d34 5 13 := uN 4095 0xd34000d34 0x30000110 0xd04000c24 0xffffffff 0x0 0x0 5 [] bN p4095_71_h
lemma p4095_72_h : uNB 4095 0x36000db6 0x30000190 0x6000c26 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_72 : SubRefute (pF 4095) 0x36000db6 6 13 := uN 4095 0x36000db6 0x30000190 0x6000c26 0x7ffffffff 0x0 0x0 6 [] bN p4095_72_h
lemma p4095_73_h : uNB 4095 0xdb6000d80 0xb0000180 0xd06000c00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_73 : SubRefute (pF 4095) 0xdb6000d80 6 13 := uN 4095 0xdb6000d80 0xb0000180 0xd06000c00 0x7ffffffff 0x0 0x0 6 [] bN p4095_73_h
lemma p4095_74_h : uNB 4095 0xcb2000cb2 0xb0000090 0xc02000c22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_74 : SubRefute (pF 4095) 0xcb2000cb2 6 13 := uN 4095 0xcb2000cb2 0xb0000090 0xc02000c22 0x7ffffffff 0x0 0x0 6 [] bN p4095_74_h
lemma p4095_75_h : uNB 4095 0xdb6000db6 0xb0000190 0xd06000c26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2000cb2,7),(0x596000596,7),(0xdb6000d80,7),(0x36000db6,7),(0xd34000d34,6),(0x9a60009a6,6),(0x9a6000980,6),(0x596000580,6)] = true := by decide +kernel
lemma p4095_75 : SubRefute (pF 4095) 0xdb6000db6 7 13 := uN 4095 0xdb6000db6 0xb0000190 0xd06000c26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2000cb2,7),(0x596000596,7),(0xdb6000d80,7),(0x36000db6,7),(0xd34000d34,6),(0x9a60009a6,6),(0x9a6000980,6),(0x596000580,6)] (bC p4095_74 (bC p4095_6 (bC p4095_73 (bC p4095_72 (bC p4095_71 (bC p4095_41 (bC p4095_39 (bC p4095_0 bN)))))))) p4095_75_h
lemma p4095_76_h : uNB 4095 0xcb2032000 0xb0020000 0xc02012000 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_76 : SubRefute (pF 4095) 0xcb2032000 5 13 := uN 4095 0xcb2032000 0xb0020000 0xc02012000 0xfffff 0x0 0x0 5 [] bN p4095_76_h
lemma p4095_77_h : uNB 4095 0xdb6036000 0xb0020000 0xd06016000 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_77 : SubRefute (pF 4095) 0xdb6036000 5 13 := uN 4095 0xdb6036000 0xb0020000 0xd06016000 0xffffffff 0x0 0x0 5 [] bN p4095_77_h
lemma p4095_78_h : uNB 4095 0xd34034d00 0x30020100 0xd04014c00 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_78 : SubRefute (pF 4095) 0xd34034d00 5 13 := uN 4095 0xd34034d00 0x30020100 0xd04014c00 0xffffffff 0x0 0x0 5 [] bN p4095_78_h
lemma p4095_79_h : uNB 4095 0x36036d80 0x30020180 0x6016c00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_79 : SubRefute (pF 4095) 0x36036d80 6 13 := uN 4095 0x36036d80 0x30020180 0x6016c00 0x7ffffffff 0x0 0x0 6 [] bN p4095_79_h
lemma p4095_80_h : uNB 4095 0xcb2032c80 0xb0020080 0xc02012c00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_80 : SubRefute (pF 4095) 0xcb2032c80 6 13 := uN 4095 0xcb2032c80 0xb0020080 0xc02012c00 0x7ffffffff 0x0 0x0 6 [] bN p4095_80_h
lemma p4095_81_h : uNB 4095 0xdb6036d80 0xb0020180 0xd06016c00 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2032c80,7),(0x9a6026980,7),(0xdb6000d80,7),(0x36036d80,7),(0xd34034d00,6),(0x596016580,6),(0xdb6036000,6),(0xcb2032000,6)] = true := by decide +kernel
lemma p4095_81 : SubRefute (pF 4095) 0xdb6036d80 7 13 := uN 4095 0xdb6036d80 0xb0020180 0xd06016c00 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2032c80,7),(0x9a6026980,7),(0xdb6000d80,7),(0x36036d80,7),(0xd34034d00,6),(0x596016580,6),(0xdb6036000,6),(0xcb2032000,6)] (bC p4095_80 (bC p4095_49 (bC p4095_73 (bC p4095_79 (bC p4095_78 (bC p4095_13 (bC p4095_77 (bC p4095_76 bN)))))))) p4095_81_h
lemma p4095_82_h : uNB 4095 0x32032c80 0x30020080 0x2012c00 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_82 : SubRefute (pF 4095) 0x32032c80 5 13 := uN 4095 0x32032c80 0x30020080 0x2012c00 0xfffff 0x0 0x0 5 [] bN p4095_82_h
lemma p4095_83_h : uNB 4095 0xc80032cb2 0x80020090 0xc00012c22 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_83 : SubRefute (pF 4095) 0xc80032cb2 5 13 := uN 4095 0xc80032cb2 0x80020090 0xc00012c22 0xffffffff 0x0 0x0 5 [] bN p4095_83_h
lemma p4095_84_h : uNB 4095 0xcb2000032 0xb0000010 0xc02000022 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_84 : SubRefute (pF 4095) 0xcb2000032 5 13 := uN 4095 0xcb2000032 0xb0000010 0xc02000022 0xfffff 0x0 0x0 5 [] bN p4095_84_h
lemma p4095_85_h : uNB 4095 0x32032cb2 0x30020090 0x2012c22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_85 : SubRefute (pF 4095) 0x32032cb2 6 13 := uN 4095 0x32032cb2 0x30020090 0x2012c22 0x7ffffffff 0x0 0x0 6 [] bN p4095_85_h
lemma p4095_86_h : uNB 4095 0xcb2032032 0xb0020010 0xc02012022 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_86 : SubRefute (pF 4095) 0xcb2032032 6 13 := uN 4095 0xcb2032032 0xb0020010 0xc02012022 0x7ffffffff 0x0 0x0 6 [] bN p4095_86_h
lemma p4095_87_h : uNB 4095 0xcb2032cb2 0xb0020090 0xc02012c22 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2032c80,7),(0xcb2032032,7),(0xcb2000cb2,7),(0x32032cb2,7),(0xcb2032000,6),(0xcb2000032,6),(0xc80032cb2,6),(0x32032c80,6)] = true := by decide +kernel
lemma p4095_87 : SubRefute (pF 4095) 0xcb2032cb2 7 13 := uN 4095 0xcb2032cb2 0xb0020090 0xc02012c22 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2032c80,7),(0xcb2032032,7),(0xcb2000cb2,7),(0x32032cb2,7),(0xcb2032000,6),(0xcb2000032,6),(0xc80032cb2,6),(0x32032c80,6)] (bC p4095_80 (bC p4095_86 (bC p4095_74 (bC p4095_85 (bC p4095_76 (bC p4095_84 (bC p4095_83 (bC p4095_82 bN)))))))) p4095_87_h
lemma p4095_88_h : uNB 4095 0x32000cb2 0x30000090 0x2000c22 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_88 : SubRefute (pF 4095) 0x32000cb2 5 13 := uN 4095 0x32000cb2 0x30000090 0x2000c22 0xfffff 0x0 0x0 5 [] bN p4095_88_h
lemma p4095_89_h : uNB 4095 0x34000d34 0x30000110 0x4000c24 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_89 : SubRefute (pF 4095) 0x34000d34 5 13 := uN 4095 0x34000d34 0x30000110 0x4000c24 0xfffff 0x0 0x0 5 [] bN p4095_89_h
lemma p4095_90_h : uNB 4095 0x34034d00 0x30020100 0x4014c00 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_90 : SubRefute (pF 4095) 0x34034d00 5 13 := uN 4095 0x34034d00 0x30020100 0x4014c00 0xfffff 0x0 0x0 5 [] bN p4095_90_h
lemma p4095_91_h : uNB 4095 0x34034d34 0x30020110 0x4014c24 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_91 : SubRefute (pF 4095) 0x34034d34 6 13 := uN 4095 0x34034d34 0x30020110 0x4014c24 0x7ffffffff 0x0 0x0 6 [] bN p4095_91_h
lemma p4095_92_h : uNB 4095 0x36036db6 0x30020190 0x6016c26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x34034d34,7),(0x32032cb2,7),(0x36036d80,7),(0x36000db6,7),(0x34034d00,6),(0x32032c80,6),(0x34000d34,6),(0x32000cb2,6)] = true := by decide +kernel
lemma p4095_92 : SubRefute (pF 4095) 0x36036db6 7 13 := uN 4095 0x36036db6 0x30020190 0x6016c26 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0x34034d34,7),(0x32032cb2,7),(0x36036d80,7),(0x36000db6,7),(0x34034d00,6),(0x32032c80,6),(0x34000d34,6),(0x32000cb2,6)] (bC p4095_91 (bC p4095_85 (bC p4095_79 (bC p4095_72 (bC p4095_90 (bC p4095_82 (bC p4095_89 (bC p4095_88 bN)))))))) p4095_92_h
lemma p4095_93_h : uNB 4095 0x36db6 0x20190 0x16c26 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_93 : SubRefute (pF 4095) 0x36db6 5 13 := uN 4095 0x36db6 0x20190 0x16c26 0xffffffff 0x0 0x0 5 [] bN p4095_93_h
lemma p4095_94_h : uNB 4095 0x580000596 0x80000190 0x500000406 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_94 : SubRefute (pF 4095) 0x580000596 5 13 := uN 4095 0x580000596 0x80000190 0x500000406 0xfffff 0x0 0x0 5 [] bN p4095_94_h
lemma p4095_95_h : uNB 4095 0xd80000db6 0x80000190 0xd00000c26 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_95 : SubRefute (pF 4095) 0xd80000db6 5 13 := uN 4095 0xd80000db6 0x80000190 0xd00000c26 0xffffffff 0x0 0x0 5 [] bN p4095_95_h
lemma p4095_96_h : uNB 4095 0xd80036d80 0x80020180 0xd00016c00 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_96 : SubRefute (pF 4095) 0xd80036d80 5 13 := uN 4095 0xd80036d80 0x80020180 0xd00016c00 0xffffffff 0x0 0x0 5 [] bN p4095_96_h
lemma p4095_97_h : uNB 4095 0xd80036db6 0x80020190 0xd00016c26 0x7fffffffffffff 0x820820820820 0x861861861861 7 [(0xc80032cb2,6),(0x9800269a6,6),(0x580016596,6),(0xd80036d80,6),(0x980026980,6),(0xd80000db6,6),(0x580000596,6),(0x36db6,6)] = true := by decide +kernel
lemma p4095_97 : SubRefute (pF 4095) 0xd80036db6 7 13 := uN 4095 0xd80036db6 0x80020190 0xd00016c26 0x7fffffffffffff 0x820820820820 0x861861861861 7 [(0xc80032cb2,6),(0x9800269a6,6),(0x580016596,6),(0xd80036d80,6),(0x980026980,6),(0xd80000db6,6),(0x580000596,6),(0x36db6,6)] (bC p4095_83 (bC p4095_64 (bC p4095_28 (bC p4095_96 (bC p4095_63 (bC p4095_95 (bC p4095_94 (bC p4095_93 bN)))))))) p4095_97_h
lemma p4095_98 : SubRefute (pF 4095) 0xdb6000db6 7 13 := tP (pF 4095) (pF 4095) 0xdb6000db6 7 7 (by decide +kernel) (by decide +kernel) p4095_75
lemma p4095_99 : SubRefute (pF 4095) 0xdb6036d80 7 13 := tP (pF 4095) (pF 4095) 0xdb6036d80 7 7 (by decide +kernel) (by decide +kernel) p4095_81
lemma p4095_100 : SubRefute (pF 4095) 0xcb2032cb2 7 13 := tP (pF 4095) (pF 4095) 0xcb2032cb2 7 7 (by decide +kernel) (by decide +kernel) p4095_87
lemma p4095_101_h : uNB 4095 0xdb6036db6 0xb0020190 0xd06016c26 0x7ffffffffffffffffffffff 0x820820820820 0x820820820820 8 [(0xcb2032cb2,8),(0xdb6036d80,8),(0xdb6000db6,8),(0xd80036db6,8),(0x36036db6,8),(0xcb2032cb2,8),(0xdb6036d80,8),(0xdb6000db6,8)] = true := by decide +kernel
lemma p4095_101 : SubRefute (pF 4095) 0xdb6036db6 8 13 := uN 4095 0xdb6036db6 0xb0020190 0xd06016c26 0x7ffffffffffffffffffffff 0x820820820820 0x820820820820 8 [(0xcb2032cb2,8),(0xdb6036d80,8),(0xdb6000db6,8),(0xd80036db6,8),(0x36036db6,8),(0xcb2032cb2,8),(0xdb6036d80,8),(0xdb6000db6,8)] (bC p4095_100 (bC p4095_99 (bC p4095_98 (bC p4095_97 (bC p4095_92 (bC p4095_87 (bC p4095_81 (bC p4095_75 bN)))))))) p4095_101_h
lemma p4095_102_h : uNB 4095 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4095_102 : SubRefute (pF 4095) 0x38038038 5 13 := uN 4095 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 5 [] bN p4095_102_h
lemma p4095_103_h : uNB 4095 0x3c03c03c 0x30028018 0xc014024 0xfffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_103 : SubRefute (pF 4095) 0x3c03c03c 6 13 := uN 4095 0x3c03c03c 0x30028018 0xc014024 0xfffffffff 0x0 0x0 6 [] bN p4095_103_h
lemma p4095_104_h : uNB 4095 0xe38038038 0x30028018 0xe08010020 0xfffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_104 : SubRefute (pF 4095) 0xe38038038 6 13 := uN 4095 0xe38038038 0x30028018 0xe08010020 0xfffffffff 0x0 0x0 6 [] bN p4095_104_h
lemma p4095_105_h : uNB 4095 0xf3c03c03c 0x30028018 0xf0c014024 0xfffffffffffffff 0x20820 0x207df 6 [(0xe38038038,7),(0x3c03c03c,7),(0x38038038,6)] = true := by decide +kernel
lemma p4095_105 : SubRefute (pF 4095) 0xf3c03c03c 6 13 := uN 4095 0xf3c03c03c 0x30028018 0xf0c014024 0xfffffffffffffff 0x20820 0x207df 6 [(0xe38038038,7),(0x3c03c03c,7),(0x38038038,6)] (bC p4095_104 (bC p4095_103 (bC p4095_102 bN))) p4095_105_h
lemma p4095_106_h : uNB 4095 0x3c03cf00 0x30028100 0xc014e00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_106 : SubRefute (pF 4095) 0x3c03cf00 6 13 := uN 4095 0x3c03cf00 0x30028100 0xc014e00 0x7ffffffff 0x0 0x0 6 [] bN p4095_106_h
lemma p4095_107_h : uNB 4095 0xf3c03cf00 0x30028100 0xf0c014e00 0x7fffffffffffff 0x20820820 0x2082081f 6 [(0x3c03cf00,7),(0xd34034d00,6),(0xb2c02cb00,6),(0x34034d00,6),(0x2c02cb00,6)] = true := by decide +kernel
lemma p4095_107 : SubRefute (pF 4095) 0xf3c03cf00 6 13 := uN 4095 0xf3c03cf00 0x30028100 0xf0c014e00 0x7fffffffffffff 0x20820820 0x2082081f 6 [(0x3c03cf00,7),(0xd34034d00,6),(0xb2c02cb00,6),(0x34034d00,6),(0x2c02cb00,6)] (bC p4095_106 (bC p4095_78 (bC p4095_46 (bC p4095_90 (bC p4095_59 bN))))) p4095_107_h
lemma p4095_108_h : uNB 4095 0x71c01c71c 0x10008118 0x70c014604 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x1c01c71c,7),(0x71c00071c,6),(0x70001c71c,6),(0x1c00071c,6),(0x1c71c,6)] = true := by decide +kernel
lemma p4095_108 : SubRefute (pF 4095) 0x71c01c71c 6 13 := uN 4095 0x71c01c71c 0x10008118 0x70c014604 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x1c01c71c,7),(0x71c00071c,6),(0x70001c71c,6),(0x1c00071c,6),(0x1c71c,6)] (bC p4095_26 (bC p4095_3 (bC p4095_29 (bC p4095_24 (bC p4095_23 bN))))) p4095_108_h
lemma p4095_109_h : uNB 4095 0xb2c02cb2c 0x20028108 0xb0c004a24 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x2c02cb2c,7),(0xb2c02cb00,6),(0xb0002cb2c,6),(0x2c02cb00,6),(0x2cb2c,6)] = true := by decide +kernel
lemma p4095_109 : SubRefute (pF 4095) 0xb2c02cb2c 6 13 := uN 4095 0xb2c02cb2c 0x20028108 0xb0c004a24 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x2c02cb2c,7),(0xb2c02cb00,6),(0xb0002cb2c,6),(0x2c02cb00,6),(0x2cb2c,6)] (bC p4095_61 (bC p4095_46 (bC p4095_65 (bC p4095_59 (bC p4095_58 bN))))) p4095_109_h
lemma p4095_110_h : uNB 4095 0xd34034d34 0x30020110 0xd04014c24 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x34034d34,7),(0xd34034d00,6),(0xd34000d34,6),(0x34034d00,6),(0x34000d34,6)] = true := by decide +kernel
lemma p4095_110 : SubRefute (pF 4095) 0xd34034d34 6 13 := uN 4095 0xd34034d34 0x30020110 0xd04014c24 0x3ffffffffffff 0x20820820 0x2082081f 6 [(0x34034d34,7),(0xd34034d00,6),(0xd34000d34,6),(0x34034d00,6),(0x34000d34,6)] (bC p4095_91 (bC p4095_78 (bC p4095_71 (bC p4095_90 (bC p4095_89 bN))))) p4095_110_h
lemma p4095_111_h : uNB 4095 0x38038e38 0x30028018 0x8010e20 0xfffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_111 : SubRefute (pF 4095) 0x38038e38 6 13 := uN 4095 0x38038e38 0x30028018 0x8010e20 0xfffffffff 0x0 0x0 6 [] bN p4095_111_h
lemma p4095_112_h : uNB 4095 0xe38038e38 0x30028018 0xe08010e20 0x3fffffffffffff 0x20820 0x207df 6 [(0xe38038038,7),(0x38038e38,7),(0x38038038,6)] = true := by decide +kernel
lemma p4095_112 : SubRefute (pF 4095) 0xe38038e38 6 13 := uN 4095 0xe38038e38 0x30028018 0xe08010e20 0x3fffffffffffff 0x20820 0x207df 6 [(0xe38038038,7),(0x38038e38,7),(0x38038038,6)] (bC p4095_104 (bC p4095_111 (bC p4095_102 bN))) p4095_112_h
lemma p4095_113_h : uNB 4095 0x3cf3c 0x28118 0x14e24 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_113 : SubRefute (pF 4095) 0x3cf3c 6 13 := uN 4095 0x3cf3c 0x28118 0x14e24 0x7ffffffff 0x0 0x0 6 [] bN p4095_113_h
lemma p4095_114_h : uNB 4095 0x3c000f3c 0x30000118 0xc000e24 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_114 : SubRefute (pF 4095) 0x3c000f3c 6 13 := uN 4095 0x3c000f3c 0x30000118 0xc000e24 0x7ffffffff 0x0 0x0 6 [] bN p4095_114_h
lemma p4095_115_h : uNB 4095 0x3c03cf3c 0x30028118 0xc014e24 0x7fffffffffffffff 0x820820820820 0x861861861861 8 [(0x38038e38,7),(0x34034d34,7),(0x2c02cb2c,7),(0x1c01c71c,7),(0x3c03cf00,7),(0x3c03c03c,7),(0x3c000f3c,7),(0x3cf3c,7)] = true := by decide +kernel
lemma p4095_115 : SubRefute (pF 4095) 0x3c03cf3c 8 13 := uN 4095 0x3c03cf3c 0x30028118 0xc014e24 0x7fffffffffffffff 0x820820820820 0x861861861861 8 [(0x38038e38,7),(0x34034d34,7),(0x2c02cb2c,7),(0x1c01c71c,7),(0x3c03cf00,7),(0x3c03c03c,7),(0x3c000f3c,7),(0x3cf3c,7)] (bC p4095_111 (bC p4095_91 (bC p4095_61 (bC p4095_26 (bC p4095_106 (bC p4095_103 (bC p4095_114 (bC p4095_113 bN)))))))) p4095_115_h
lemma p4095_116 : SubRefute (pF 4095) 0x3c03cf3c 8 13 := tP (pF 4095) (pF 4095) 0x3c03cf3c 8 8 (by decide +kernel) (by decide +kernel) p4095_115
lemma p4095_117_h : uNB 4095 0xf3c03cf3c 0x30028118 0xf0c014e24 0x7ffffffffffffffffffffff 0x820820820820 0x8618618617df 8 [(0x3c03cf3c,9),(0x3c03cf3c,9),(0xe38038e38,7),(0xd34034d34,7),(0xb2c02cb2c,7),(0x71c01c71c,7),(0xf3c03cf00,7),(0xf3c03c03c,7)] = true := by decide +kernel
lemma p4095_117 : SubRefute (pF 4095) 0xf3c03cf3c 8 13 := uN 4095 0xf3c03cf3c 0x30028118 0xf0c014e24 0x7ffffffffffffffffffffff 0x820820820820 0x8618618617df 8 [(0x3c03cf3c,9),(0x3c03cf3c,9),(0xe38038e38,7),(0xd34034d34,7),(0xb2c02cb2c,7),(0x71c01c71c,7),(0xf3c03cf00,7),(0xf3c03c03c,7)] (bC p4095_116 (bC p4095_115 (bC p4095_112 (bC p4095_110 (bC p4095_109 (bC p4095_108 (bC p4095_107 (bC p4095_105 bN)))))))) p4095_117_h
lemma p4095_118_h : uNB 4095 0x3a03ae80 0x30028080 0xa012e00 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_118 : SubRefute (pF 4095) 0x3a03ae80 6 13 := uN 4095 0x3a03ae80 0x30028080 0xa012e00 0x7ffffffff 0x0 0x0 6 [] bN p4095_118_h
lemma p4095_119_h : uNB 4095 0x3e03ef80 0x30028180 0xe016e00 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0x3c03cf00,7),(0x3a03ae80,7),(0x36036d80,7),(0x2e02eb80,7),(0x34034d00,6),(0x32032c80,6),(0x2c02cb00,6),(0x2a02aa80,6)] = true := by decide +kernel
lemma p4095_119 : SubRefute (pF 4095) 0x3e03ef80 7 13 := uN 4095 0x3e03ef80 0x30028180 0xe016e00 0x3fffffffffffff 0x820820820820 0x861861820820 7 [(0x3c03cf00,7),(0x3a03ae80,7),(0x36036d80,7),(0x2e02eb80,7),(0x34034d00,6),(0x32032c80,6),(0x2c02cb00,6),(0x2a02aa80,6)] (bC p4095_106 (bC p4095_118 (bC p4095_79 (bC p4095_47 (bC p4095_90 (bC p4095_82 (bC p4095_59 (bC p4095_52 bN)))))))) p4095_119_h
lemma p4095_120_h : uNB 4095 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_120 : SubRefute (pF 4095) 0x3aeba 6 13 := uN 4095 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x0 0x0 6 [] bN p4095_120_h
lemma p4095_121_h : uNB 4095 0x3a000eba 0x30000098 0xa000e22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_121 : SubRefute (pF 4095) 0x3a000eba 6 13 := uN 4095 0x3a000eba 0x30000098 0xa000e22 0x7ffffffff 0x0 0x0 6 [] bN p4095_121_h
lemma p4095_122_h : uNB 4095 0x3a03a03a 0x30028018 0xa012022 0xfffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_122 : SubRefute (pF 4095) 0x3a03a03a 6 13 := uN 4095 0x3a03a03a 0x30028018 0xa012022 0xfffffffff 0x0 0x0 6 [] bN p4095_122_h
lemma p4095_123_h : uNB 4095 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x861861861861 8 [(0x38038e38,7),(0x32032cb2,7),(0x2a02aaaa,7),(0x1a01a69a,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3a000eba,7),(0x3aeba,7)] = true := by decide +kernel
lemma p4095_123 : SubRefute (pF 4095) 0x3a03aeba 8 13 := uN 4095 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x861861861861 8 [(0x38038e38,7),(0x32032cb2,7),(0x2a02aaaa,7),(0x1a01a69a,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3a000eba,7),(0x3aeba,7)] (bC p4095_111 (bC p4095_85 (bC p4095_54 (bC p4095_19 (bC p4095_118 (bC p4095_122 (bC p4095_121 (bC p4095_120 bN)))))))) p4095_123_h
lemma p4095_124 : SubRefute (pF 4095) 0x3a03aeba 8 13 := tP (pF 4095) (pF 4095) 0x3a03aeba 8 8 (by decide +kernel) (by decide +kernel) p4095_123
lemma p4095_125_h : uNB 4095 0x3e03efbe 0x30028198 0xe016e26 0xffffffffffffffffffffffff 0x820820820820 0x861861820820 9 [(0x3c03cf3c,9),(0x3a03aeba,9),(0x3c03cf3c,9),(0x3a03aeba,9),(0x36036db6,8),(0x2e02ebae,8),(0x1e01e79e,8),(0x3e03ef80,8)] = true := by decide +kernel
lemma p4095_125 : SubRefute (pF 4095) 0x3e03efbe 9 13 := uN 4095 0x3e03efbe 0x30028198 0xe016e26 0xffffffffffffffffffffffff 0x820820820820 0x861861820820 9 [(0x3c03cf3c,9),(0x3a03aeba,9),(0x3c03cf3c,9),(0x3a03aeba,9),(0x36036db6,8),(0x2e02ebae,8),(0x1e01e79e,8),(0x3e03ef80,8)] (bC p4095_116 (bC p4095_124 (bC p4095_115 (bC p4095_123 (bC p4095_92 (bC p4095_62 (bC p4095_27 (bC p4095_119 bN)))))))) p4095_125_h
lemma p4095_126_h : uNB 4095 0xeba03a000 0xb0028000 0xe0a012000 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_126 : SubRefute (pF 4095) 0xeba03a000 6 13 := uN 4095 0xeba03a000 0xb0028000 0xe0a012000 0x7ffffffff 0x0 0x0 6 [] bN p4095_126_h
lemma p4095_127_h : uNB 4095 0xeba03ae80 0xb0028080 0xe0a012e00 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2032c80,7),(0xaaa02aa80,7),(0xeba03a000,7),(0x3a03ae80,7),(0x69a01a680,6),(0xcb2032000,6),(0xaaa02a000,6),(0x32032c80,6)] = true := by decide +kernel
lemma p4095_127 : SubRefute (pF 4095) 0xeba03ae80 7 13 := uN 4095 0xeba03ae80 0xb0028080 0xe0a012e00 0xfffffffffffffff 0x820820820820 0x861861820820 7 [(0xcb2032c80,7),(0xaaa02aa80,7),(0xeba03a000,7),(0x3a03ae80,7),(0x69a01a680,6),(0xcb2032000,6),(0xaaa02a000,6),(0x32032c80,6)] (bC p4095_80 (bC p4095_50 (bC p4095_126 (bC p4095_118 (bC p4095_14 (bC p4095_76 (bC p4095_44 (bC p4095_82 bN)))))))) p4095_127_h
lemma p4095_128_h : uNB 4095 0xe8003a03a 0x80028018 0xe00012022 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_128 : SubRefute (pF 4095) 0xe8003a03a 6 13 := uN 4095 0xe8003a03a 0x80028018 0xe00012022 0x7ffffffff 0x0 0x0 6 [] bN p4095_128_h
lemma p4095_129_h : uNB 4095 0xeba00003a 0xb0000018 0xe0a000022 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4095_129 : SubRefute (pF 4095) 0xeba00003a 6 13 := uN 4095 0xeba00003a 0xb0000018 0xe0a000022 0x7ffffffff 0x0 0x0 6 [] bN p4095_129_h
lemma p4095_130_h : uNB 4095 0xeba03a03a 0xb0028018 0xe0a012022 0x7fffffffffffffff 0x820820820820 0x861861861861 8 [(0xe38038038,7),(0xcb2032032,7),(0xaaa02a02a,7),(0x69a01a01a,7),(0xeba03a000,7),(0xeba00003a,7),(0xe8003a03a,7),(0x3a03a03a,7)] = true := by decide +kernel
lemma p4095_130 : SubRefute (pF 4095) 0xeba03a03a 8 13 := uN 4095 0xeba03a03a 0xb0028018 0xe0a012022 0x7fffffffffffffff 0x820820820820 0x861861861861 8 [(0xe38038038,7),(0xcb2032032,7),(0xaaa02a02a,7),(0x69a01a01a,7),(0xeba03a000,7),(0xeba00003a,7),(0xe8003a03a,7),(0x3a03a03a,7)] (bC p4095_104 (bC p4095_86 (bC p4095_56 (bC p4095_21 (bC p4095_126 (bC p4095_129 (bC p4095_128 (bC p4095_122 bN)))))))) p4095_130_h
lemma p4095_131 : SubRefute (pF 4095) 0xeba03a03a 8 13 := tP (pF 4095) (pF 4095) 0xeba03a03a 8 8 (by decide +kernel) (by decide +kernel) p4095_130
def p4095_132_w0 : W := ⟨0x3a,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,0x40000000000,0x0,0x40000000000⟩
def p4095_132_w1 : W := ⟨0xe80,0xfff000000,0x1c01c01c01c01c01c01c01c,0xfe3000000,0x1c01c01c01c01cfe301c01c,0x1001,0x0,0x1001⟩
def p4095_132_w2 : W := ⟨0x3a000,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0x0,0x0,0x0⟩
def p4095_132_w3 : W := ⟨0x3a000000,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0x0,0x0,0x0⟩
def p4095_132_w4 : W := ⟨0xe80000000,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0x40040,0x0,0x40040⟩
def p4095_132_w5 : W := ⟨0x82002082,0xfff000000000000fff000000,0xa10a10a10a10a10a10a10a1,0xf5e000000000000f5e000000,0xf5e0a10a10a10a1f5e0a10a1,0x0,0x0,0x0⟩
def p4095_132_w6 : W := ⟨0x208008208,0xfff000000fff,0x304304304304304304304304,0xcfb000000cfb,0x304304304304cfb304304cfb,0x1000000,0x0,0x1000000⟩
def p4095_132_w7 : W := ⟨0x410010410,0xfff000000000fff000,0x448448448448448448448448,0xbb7000000000bb7000,0x448448bb7448448448bb7448,0x40000000,0x0,0x40000000⟩
def p4095_132_w8 : W := ⟨0x820020820,0xfff000fff000000000000,0x812812812812812812812812,0x7ed0007ed000000000000,0x8127ed8127ed812812812812,0x1000000000,0x0,0x1000000000⟩
def p4095_132_iw : List W := [p4095_132_w0,p4095_132_w1,p4095_132_w2,p4095_132_w3,p4095_132_w4,p4095_132_w5,p4095_132_w6,p4095_132_w7,p4095_132_w8]
lemma p4095_132_s : cN (pF 4095) 0xeba03aeba 0xb0028098 0xe0a012e22 0xffffffffffffffffffffffff 0x820820820820 0x861861820820 9 [(0xeba03a03a,9),(0x3a03aeba,9),(0xeba03a03a,9),(0x3a03aeba,9),(0xcb2032cb2,8),(0xaaa02aaaa,8),(0x69a01a69a,8),(0xeba03ae80,8)] p4095_132_iw = true := by decide +kernel
def p4095_132_r : List St := (((p4095_132_iw).sublists.filter (oR 0xffffffffffffffffffffffff 0x820820820820 0x861861820820 9)).map (fun l => ⟨0, Nat.sub 0x861861820820 (sumC l), l⟩))
def p4095_132_fr : St → Bool := fun s => !nF 0xeba03aeba 0xb0028098 0xe0a012e22 0xffffffffffffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4095_132_st0 : St := ⟨0,0x821820820820,[p4095_132_w0,p4095_132_w2,p4095_132_w3,p4095_132_w5,p4095_132_w6,p4095_132_w7]⟩
def p4095_132_st1 : St := ⟨0,0x820860820820,[p4095_132_w0,p4095_132_w2,p4095_132_w3,p4095_132_w5,p4095_132_w6,p4095_132_w8]⟩
def p4095_132_st2 : St := ⟨0,0x820821820820,[p4095_132_w0,p4095_132_w2,p4095_132_w3,p4095_132_w5,p4095_132_w7,p4095_132_w8]⟩
def p4095_132_st3 : St := ⟨0,0x820820820820,[p4095_132_w0,p4095_132_w2,p4095_132_w3,p4095_132_w6,p4095_132_w7,p4095_132_w8]⟩
def p4095_132_st4 : St := ⟨0,0x820820820820,[p4095_132_w0,p4095_132_w2,p4095_132_w3,p4095_132_w5,p4095_132_w6,p4095_132_w7,p4095_132_w8]⟩
def p4095_132_rl : List St := [p4095_132_st0,p4095_132_st1,p4095_132_st2,p4095_132_st3,p4095_132_st4]
lemma p4095_132_sub : (p4095_132_r).all (fun s => (p4095_132_rl).contains s) = true := by decide +kernel
lemma p4095_132_rt0 : ([p4095_132_st0]).all p4095_132_fr = true := by decide +kernel
lemma p4095_132_rt1 : ([p4095_132_st1]).all p4095_132_fr = true := by decide +kernel
lemma p4095_132_rt2 : ([p4095_132_st2]).all p4095_132_fr = true := by decide +kernel
lemma p4095_132_rt3 : ([p4095_132_st3]).all p4095_132_fr = true := by decide +kernel
lemma p4095_132_rt4 : ([p4095_132_st4]).all p4095_132_fr = true := by decide +kernel
lemma p4095_132 : SubRefute (pF 4095) 0xeba03aeba 9 13 := pS (pF 4095) p4095_132_s (bC p4095_131 (bC p4095_124 (bC p4095_130 (bC p4095_123 (bC p4095_100 (bC p4095_69 (bC p4095_34 (bC p4095_127 bN)))))))) (Or.inl (uFR rfl (mAT p4095_132_sub (aCS p4095_132_rt0 (aCS p4095_132_rt1 (aCS p4095_132_rt2 (aCS p4095_132_rt3 (aCS p4095_132_rt4 (aNL p4095_132_fr)))))))))
lemma p4095_133 : SubRefute (pF 4095) 0x3e03efbe 9 13 := tP (pF 4095) (pF 4095) 0x3e03efbe 9 9 (by decide +kernel) (by decide +kernel) p4095_125
lemma p4095_134 : SubRefute (pF 4095) 0xeba03aeba 9 13 := tP (pF 4095) (pF 4095) 0xeba03aeba 9 9 (by decide +kernel) (by decide +kernel) p4095_132
def p4095_135_w0 : W := ⟨0x3e,0xffffffff,0x700070007000700070007000700070007,0xfff8fff8,0x7000700070007000700070007fff8fff8,0x0,0x0,0x0⟩
def p4095_135_w1 : W := ⟨0xf80,0xffffffff00000000,0x3800380038003800380038003800380038,0xffc7ffc700000000,0x380038003800380038ffc7ffc700380038,0x0,0x0,0x0⟩
def p4095_135_w2 : W := ⟨0x3e000,0xffffffff0000000000000000,0x1c001c001c001c001c001c001c001c001c0,0xfe3ffe3f0000000000000000,0x1c001c001c0fe3ffe3f01c001c001c001c0,0x0,0x0,0x0⟩
def p4095_135_w3 : W := ⟨0x3e000000,0xffffffff000000000000000000000000,0xe000e000e000e000e000e000e000e000e00,0xf1fff1ff000000000000000000000000,0xe00f1fff1ff0e000e000e000e000e000e00,0x0,0x0,0x0⟩
def p4095_135_w4 : W := ⟨0xf80000000,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,0x40040,0x0,0x40040⟩
def p4095_135_w5 : W := ⟨0x82002082,0xffff00000000000000000000ffff00000000,0x24102410241024102410241024102410241,0xfdbe00000000000000000000fdbe00000000,0xfdbe02410241024102410241fdbe02410241,0x1000000,0x0,0x1000000⟩
def p4095_135_w6 : W := ⟨0x104004104,0xffff000000000000,0x148214821482148214821482148214821482,0xeb7d000000000000,0x14821482148214821482eb7d148214821482,0x1001,0x0,0x1001⟩
def p4095_135_w7 : W := ⟨0x208008208,0xffff000000000000ffff,0x280828082808280828082808280828082808,0xd7f7000000000000d7f7,0x2808280828082808d7f7280828082808d7f7,0x40000000,0x0,0x40000000⟩
def p4095_135_w8 : W := ⟨0x410010410,0xffff0000000000000000ffff0000,0x411041104110411041104110411041104110,0xbeef0000000000000000beef0000,0x41104110beef4110411041104110beef4110,0x1000000000,0x0,0x1000000000⟩
def p4095_135_w9 : W := ⟨0x820020820,0xffff0000ffff00000000000000000000,0x802480248024802480248024802480248024,0x7fdb00007fdb00000000000000000000,0x80247fdb80247fdb80248024802480248024,0x40000000000,0x0,0x40000000000⟩
def p4095_135_iw : List W := [p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]
lemma p4095_135_s : cN (pF 4095) 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 11 [(0xeba03aeba,10),(0x3e03efbe,10),(0xeba03aeba,10),(0x3e03efbe,10),(0xf3c03cf3c,9),(0xdb6036db6,9),(0xbae02ebae,9),(0x79e01e79e,9)] p4095_135_iw = true := by decide +kernel
def p4095_135_r : List St := (((p4095_135_iw).sublists.filter (oR 0xffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 11)).map (fun l => ⟨0, Nat.sub 0x8a28a2861861 (sumC l), l⟩))
def p4095_135_fr : St → Bool := fun s => !nF 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 11 13 s.ls s.pz s.ws
def p4095_135_st0 : St := ⟨0,0x8a1861860860,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8]⟩
def p4095_135_st1 : St := ⟨0,0x8a1861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8]⟩
def p4095_135_st2 : St := ⟨0,0x8a1861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8]⟩
def p4095_135_st3 : St := ⟨0,0x8a1861820820,[p4095_135_w0,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8]⟩
def p4095_135_st4 : St := ⟨0,0x8a1861820820,[p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8]⟩
def p4095_135_st5 : St := ⟨0,0x8a1861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8]⟩
def p4095_135_st6 : St := ⟨0,0x862861860860,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w9]⟩
def p4095_135_st7 : St := ⟨0,0x862861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w9]⟩
def p4095_135_st8 : St := ⟨0,0x862861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w9]⟩
def p4095_135_st9 : St := ⟨0,0x862861820820,[p4095_135_w0,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w9]⟩
def p4095_135_st10 : St := ⟨0,0x862861820820,[p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w9]⟩
def p4095_135_st11 : St := ⟨0,0x862861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w9]⟩
def p4095_135_st12 : St := ⟨0,0x8618a1860860,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w5,p4095_135_w6,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st13 : St := ⟨0,0x8618a1820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st14 : St := ⟨0,0x8618a1820820,[p4095_135_w0,p4095_135_w1,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st15 : St := ⟨0,0x8618a1820820,[p4095_135_w0,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st16 : St := ⟨0,0x8618a1820820,[p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st17 : St := ⟨0,0x8618a1820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st18 : St := ⟨0,0x861861861861,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w5,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st19 : St := ⟨0,0x861861821821,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w4,p4095_135_w5,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st20 : St := ⟨0,0x861861821821,[p4095_135_w0,p4095_135_w1,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st21 : St := ⟨0,0x861861821821,[p4095_135_w0,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st22 : St := ⟨0,0x861861821821,[p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st23 : St := ⟨0,0x861861821821,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st24 : St := ⟨0,0x861862860860,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st25 : St := ⟨0,0x861862820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w4,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st26 : St := ⟨0,0x861862820820,[p4095_135_w0,p4095_135_w1,p4095_135_w3,p4095_135_w4,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st27 : St := ⟨0,0x861862820820,[p4095_135_w0,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st28 : St := ⟨0,0x861862820820,[p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st29 : St := ⟨0,0x861862820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st30 : St := ⟨0,0x861861860860,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st31 : St := ⟨0,0x861861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st32 : St := ⟨0,0x861861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st33 : St := ⟨0,0x861861820820,[p4095_135_w0,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st34 : St := ⟨0,0x861861820820,[p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_st35 : St := ⟨0,0x861861820820,[p4095_135_w0,p4095_135_w1,p4095_135_w2,p4095_135_w3,p4095_135_w4,p4095_135_w5,p4095_135_w6,p4095_135_w7,p4095_135_w8,p4095_135_w9]⟩
def p4095_135_rl : List St := [p4095_135_st0,p4095_135_st1,p4095_135_st2,p4095_135_st3,p4095_135_st4,p4095_135_st5,p4095_135_st6,p4095_135_st7,p4095_135_st8,p4095_135_st9,p4095_135_st10,p4095_135_st11,p4095_135_st12,p4095_135_st13,p4095_135_st14,p4095_135_st15,p4095_135_st16,p4095_135_st17,p4095_135_st18,p4095_135_st19,p4095_135_st20,p4095_135_st21,p4095_135_st22,p4095_135_st23,p4095_135_st24,p4095_135_st25,p4095_135_st26,p4095_135_st27,p4095_135_st28,p4095_135_st29,p4095_135_st30,p4095_135_st31,p4095_135_st32,p4095_135_st33,p4095_135_st34,p4095_135_st35]
lemma p4095_135_sub : (p4095_135_r).all (fun s => (p4095_135_rl).contains s) = true := by decide +kernel
def p4095_135_fb : St → Bool := fun s => !nF 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10 13 s.ls s.pz s.ws
def p4095_135_fu : St → Bool := fun s => !nF 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10 12 s.ls s.pz s.ws
def p4095_135_fb2 : St → Bool := fun s => !nF 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4095_135_fu2 : St → Bool := fun s => !nF 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9 12 s.ls s.pz s.ws
def p4095_135_fuu : St → Bool := fun s => !nF 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9 11 s.ls s.pz s.ws
lemma p4095_135_rg0 : ([p4095_135_st0]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb0 : List St := ([p4095_135_st0]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu0 : List St := ([p4095_135_st0]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b0_0 : ((p4095_135_lb0).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b0_1 : (((p4095_135_lb0).drop 14).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b0_2 : (((p4095_135_lb0).drop 28).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b0_3 : ((p4095_135_lb0).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u0_0 : ((p4095_135_lu0).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u0_1 : (((p4095_135_lu0).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u0_2 : ((p4095_135_lu0).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt0 : ([p4095_135_st0]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st0] p4095_135_lb0 p4095_135_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg0 (aF1 (p4095_135_lb0) p4095_135_fb 14 p4095_135_b0_0 (aN2 (p4095_135_lb0) p4095_135_fb 14 14 28 rfl p4095_135_b0_1 (aN2 (p4095_135_lb0) p4095_135_fb 28 14 42 rfl p4095_135_b0_2 p4095_135_b0_3))) (aF1 (p4095_135_lu0) p4095_135_fu 4 p4095_135_u0_0 (aN2 (p4095_135_lu0) p4095_135_fu 4 4 8 rfl p4095_135_u0_1 p4095_135_u0_2))
lemma p4095_135_rg1 : ([p4095_135_st1]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb1 : List St := ([p4095_135_st1]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu1 : List St := ([p4095_135_st1]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b1_0 : ((p4095_135_lb1).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b1_1 : (((p4095_135_lb1).drop 10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b1_2 : (((p4095_135_lb1).drop 20).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b1_3 : (((p4095_135_lb1).drop 30).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b1_4 : ((p4095_135_lb1).drop 40).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u1_0 : ((p4095_135_lu1).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u1_1 : (((p4095_135_lu1).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u1_2 : ((p4095_135_lu1).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt1 : ([p4095_135_st1]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st1] p4095_135_lb1 p4095_135_lu1 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg1 (aF1 (p4095_135_lb1) p4095_135_fb 10 p4095_135_b1_0 (aN2 (p4095_135_lb1) p4095_135_fb 10 10 20 rfl p4095_135_b1_1 (aN2 (p4095_135_lb1) p4095_135_fb 20 10 30 rfl p4095_135_b1_2 (aN2 (p4095_135_lb1) p4095_135_fb 30 10 40 rfl p4095_135_b1_3 p4095_135_b1_4)))) (aF1 (p4095_135_lu1) p4095_135_fu 3 p4095_135_u1_0 (aN2 (p4095_135_lu1) p4095_135_fu 3 3 6 rfl p4095_135_u1_1 p4095_135_u1_2))
lemma p4095_135_rg2 : ([p4095_135_st2]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb2 : List St := ([p4095_135_st2]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu2 : List St := ([p4095_135_st2]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b2_0 : ((p4095_135_lb2).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b2_1 : (((p4095_135_lb2).drop 10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b2_2 : (((p4095_135_lb2).drop 20).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b2_3 : (((p4095_135_lb2).drop 30).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b2_4 : ((p4095_135_lb2).drop 40).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u2_0 : ((p4095_135_lu2).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u2_1 : (((p4095_135_lu2).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u2_2 : ((p4095_135_lu2).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt2 : ([p4095_135_st2]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st2] p4095_135_lb2 p4095_135_lu2 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg2 (aF1 (p4095_135_lb2) p4095_135_fb 10 p4095_135_b2_0 (aN2 (p4095_135_lb2) p4095_135_fb 10 10 20 rfl p4095_135_b2_1 (aN2 (p4095_135_lb2) p4095_135_fb 20 10 30 rfl p4095_135_b2_2 (aN2 (p4095_135_lb2) p4095_135_fb 30 10 40 rfl p4095_135_b2_3 p4095_135_b2_4)))) (aF1 (p4095_135_lu2) p4095_135_fu 3 p4095_135_u2_0 (aN2 (p4095_135_lu2) p4095_135_fu 3 3 6 rfl p4095_135_u2_1 p4095_135_u2_2))
lemma p4095_135_rg3 : ([p4095_135_st3]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb3 : List St := ([p4095_135_st3]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu3 : List St := ([p4095_135_st3]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b3_0 : ((p4095_135_lb3).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b3_1 : (((p4095_135_lb3).drop 15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b3_2 : ((p4095_135_lb3).drop 30).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u3_0 : ((p4095_135_lu3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u3_1 : (((p4095_135_lu3).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u3_2 : ((p4095_135_lu3).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt3 : ([p4095_135_st3]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st3] p4095_135_lb3 p4095_135_lu3 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg3 (aF1 (p4095_135_lb3) p4095_135_fb 15 p4095_135_b3_0 (aN2 (p4095_135_lb3) p4095_135_fb 15 15 30 rfl p4095_135_b3_1 p4095_135_b3_2)) (aF1 (p4095_135_lu3) p4095_135_fu 3 p4095_135_u3_0 (aN2 (p4095_135_lu3) p4095_135_fu 3 3 6 rfl p4095_135_u3_1 p4095_135_u3_2))
lemma p4095_135_rg4 : ([p4095_135_st4]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb4 : List St := ([p4095_135_st4]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu4 : List St := ([p4095_135_st4]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b4_0 : ((p4095_135_lb4).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b4_1 : (((p4095_135_lb4).drop 11).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b4_2 : (((p4095_135_lb4).drop 22).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b4_3 : ((p4095_135_lb4).drop 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u4_0 : ((p4095_135_lu4).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u4_1 : (((p4095_135_lu4).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u4_2 : ((p4095_135_lu4).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt4 : ([p4095_135_st4]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st4] p4095_135_lb4 p4095_135_lu4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg4 (aF1 (p4095_135_lb4) p4095_135_fb 11 p4095_135_b4_0 (aN2 (p4095_135_lb4) p4095_135_fb 11 11 22 rfl p4095_135_b4_1 (aN2 (p4095_135_lb4) p4095_135_fb 22 11 33 rfl p4095_135_b4_2 p4095_135_b4_3))) (aF1 (p4095_135_lu4) p4095_135_fu 3 p4095_135_u4_0 (aN2 (p4095_135_lu4) p4095_135_fu 3 3 6 rfl p4095_135_u4_1 p4095_135_u4_2))
lemma p4095_135_rg5 : ([p4095_135_st5]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb5 : List St := ([p4095_135_st5]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu5 : List St := ([p4095_135_st5]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b5_0 : ((p4095_135_lb5).take 28).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b5_1 : ((p4095_135_lb5).drop 28).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u5_0 : (p4095_135_lu5).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt5 : ([p4095_135_st5]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st5] p4095_135_lb5 p4095_135_lu5 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg5 (aF1 (p4095_135_lb5) p4095_135_fb 28 p4095_135_b5_0 p4095_135_b5_1) p4095_135_u5_0
lemma p4095_135_rg6 : ([p4095_135_st6]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb6 : List St := ([p4095_135_st6]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu6 : List St := ([p4095_135_st6]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b6_0 : ((p4095_135_lb6).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b6_1 : (((p4095_135_lb6).drop 14).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b6_2 : (((p4095_135_lb6).drop 28).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b6_3 : ((p4095_135_lb6).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u6_0 : ((p4095_135_lu6).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u6_1 : (((p4095_135_lu6).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u6_2 : ((p4095_135_lu6).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt6 : ([p4095_135_st6]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st6] p4095_135_lb6 p4095_135_lu6 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg6 (aF1 (p4095_135_lb6) p4095_135_fb 14 p4095_135_b6_0 (aN2 (p4095_135_lb6) p4095_135_fb 14 14 28 rfl p4095_135_b6_1 (aN2 (p4095_135_lb6) p4095_135_fb 28 14 42 rfl p4095_135_b6_2 p4095_135_b6_3))) (aF1 (p4095_135_lu6) p4095_135_fu 4 p4095_135_u6_0 (aN2 (p4095_135_lu6) p4095_135_fu 4 4 8 rfl p4095_135_u6_1 p4095_135_u6_2))
lemma p4095_135_rg7 : ([p4095_135_st7]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb7 : List St := ([p4095_135_st7]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu7 : List St := ([p4095_135_st7]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b7_0 : ((p4095_135_lb7).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b7_1 : (((p4095_135_lb7).drop 10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b7_2 : (((p4095_135_lb7).drop 20).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b7_3 : (((p4095_135_lb7).drop 30).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b7_4 : ((p4095_135_lb7).drop 40).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u7_0 : ((p4095_135_lu7).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u7_1 : (((p4095_135_lu7).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u7_2 : ((p4095_135_lu7).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt7 : ([p4095_135_st7]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st7] p4095_135_lb7 p4095_135_lu7 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg7 (aF1 (p4095_135_lb7) p4095_135_fb 10 p4095_135_b7_0 (aN2 (p4095_135_lb7) p4095_135_fb 10 10 20 rfl p4095_135_b7_1 (aN2 (p4095_135_lb7) p4095_135_fb 20 10 30 rfl p4095_135_b7_2 (aN2 (p4095_135_lb7) p4095_135_fb 30 10 40 rfl p4095_135_b7_3 p4095_135_b7_4)))) (aF1 (p4095_135_lu7) p4095_135_fu 3 p4095_135_u7_0 (aN2 (p4095_135_lu7) p4095_135_fu 3 3 6 rfl p4095_135_u7_1 p4095_135_u7_2))
lemma p4095_135_rg8 : ([p4095_135_st8]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb8 : List St := ([p4095_135_st8]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu8 : List St := ([p4095_135_st8]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b8_0 : ((p4095_135_lb8).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b8_1 : (((p4095_135_lb8).drop 11).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b8_2 : (((p4095_135_lb8).drop 22).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b8_3 : ((p4095_135_lb8).drop 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u8_0 : ((p4095_135_lu8).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u8_1 : (((p4095_135_lu8).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u8_2 : ((p4095_135_lu8).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt8 : ([p4095_135_st8]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st8] p4095_135_lb8 p4095_135_lu8 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg8 (aF1 (p4095_135_lb8) p4095_135_fb 11 p4095_135_b8_0 (aN2 (p4095_135_lb8) p4095_135_fb 11 11 22 rfl p4095_135_b8_1 (aN2 (p4095_135_lb8) p4095_135_fb 22 11 33 rfl p4095_135_b8_2 p4095_135_b8_3))) (aF1 (p4095_135_lu8) p4095_135_fu 3 p4095_135_u8_0 (aN2 (p4095_135_lu8) p4095_135_fu 3 3 6 rfl p4095_135_u8_1 p4095_135_u8_2))
lemma p4095_135_rg9 : ([p4095_135_st9]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb9 : List St := ([p4095_135_st9]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu9 : List St := ([p4095_135_st9]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b9_0 : ((p4095_135_lb9).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b9_1 : (((p4095_135_lb9).drop 15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b9_2 : ((p4095_135_lb9).drop 30).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u9_0 : ((p4095_135_lu9).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u9_1 : (((p4095_135_lu9).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u9_2 : ((p4095_135_lu9).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt9 : ([p4095_135_st9]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st9] p4095_135_lb9 p4095_135_lu9 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg9 (aF1 (p4095_135_lb9) p4095_135_fb 15 p4095_135_b9_0 (aN2 (p4095_135_lb9) p4095_135_fb 15 15 30 rfl p4095_135_b9_1 p4095_135_b9_2)) (aF1 (p4095_135_lu9) p4095_135_fu 3 p4095_135_u9_0 (aN2 (p4095_135_lu9) p4095_135_fu 3 3 6 rfl p4095_135_u9_1 p4095_135_u9_2))
lemma p4095_135_rg10 : ([p4095_135_st10]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb10 : List St := ([p4095_135_st10]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu10 : List St := ([p4095_135_st10]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b10_0 : ((p4095_135_lb10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b10_1 : (((p4095_135_lb10).drop 10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b10_2 : (((p4095_135_lb10).drop 20).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b10_3 : (((p4095_135_lb10).drop 30).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b10_4 : ((p4095_135_lb10).drop 40).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u10_0 : ((p4095_135_lu10).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u10_1 : (((p4095_135_lu10).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u10_2 : ((p4095_135_lu10).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt10 : ([p4095_135_st10]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st10] p4095_135_lb10 p4095_135_lu10 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg10 (aF1 (p4095_135_lb10) p4095_135_fb 10 p4095_135_b10_0 (aN2 (p4095_135_lb10) p4095_135_fb 10 10 20 rfl p4095_135_b10_1 (aN2 (p4095_135_lb10) p4095_135_fb 20 10 30 rfl p4095_135_b10_2 (aN2 (p4095_135_lb10) p4095_135_fb 30 10 40 rfl p4095_135_b10_3 p4095_135_b10_4)))) (aF1 (p4095_135_lu10) p4095_135_fu 3 p4095_135_u10_0 (aN2 (p4095_135_lu10) p4095_135_fu 3 3 6 rfl p4095_135_u10_1 p4095_135_u10_2))
lemma p4095_135_rg11 : ([p4095_135_st11]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb11 : List St := ([p4095_135_st11]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu11 : List St := ([p4095_135_st11]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b11_0 : ((p4095_135_lb11).take 28).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b11_1 : ((p4095_135_lb11).drop 28).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u11_0 : (p4095_135_lu11).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt11 : ([p4095_135_st11]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st11] p4095_135_lb11 p4095_135_lu11 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg11 (aF1 (p4095_135_lb11) p4095_135_fb 28 p4095_135_b11_0 p4095_135_b11_1) p4095_135_u11_0
lemma p4095_135_rg12 : ([p4095_135_st12]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb12 : List St := ([p4095_135_st12]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu12 : List St := ([p4095_135_st12]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b12_0 : ((p4095_135_lb12).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b12_1 : (((p4095_135_lb12).drop 14).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b12_2 : (((p4095_135_lb12).drop 28).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b12_3 : ((p4095_135_lb12).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u12_0 : ((p4095_135_lu12).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u12_1 : (((p4095_135_lu12).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u12_2 : ((p4095_135_lu12).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt12 : ([p4095_135_st12]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st12] p4095_135_lb12 p4095_135_lu12 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg12 (aF1 (p4095_135_lb12) p4095_135_fb 14 p4095_135_b12_0 (aN2 (p4095_135_lb12) p4095_135_fb 14 14 28 rfl p4095_135_b12_1 (aN2 (p4095_135_lb12) p4095_135_fb 28 14 42 rfl p4095_135_b12_2 p4095_135_b12_3))) (aF1 (p4095_135_lu12) p4095_135_fu 4 p4095_135_u12_0 (aN2 (p4095_135_lu12) p4095_135_fu 4 4 8 rfl p4095_135_u12_1 p4095_135_u12_2))
lemma p4095_135_rg13 : ([p4095_135_st13]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb13 : List St := ([p4095_135_st13]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu13 : List St := ([p4095_135_st13]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b13_0 : ((p4095_135_lb13).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b13_1 : (((p4095_135_lb13).drop 11).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b13_2 : (((p4095_135_lb13).drop 22).take 11).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b13_3 : ((p4095_135_lb13).drop 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u13_0 : ((p4095_135_lu13).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u13_1 : (((p4095_135_lu13).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u13_2 : ((p4095_135_lu13).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt13 : ([p4095_135_st13]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st13] p4095_135_lb13 p4095_135_lu13 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg13 (aF1 (p4095_135_lb13) p4095_135_fb 11 p4095_135_b13_0 (aN2 (p4095_135_lb13) p4095_135_fb 11 11 22 rfl p4095_135_b13_1 (aN2 (p4095_135_lb13) p4095_135_fb 22 11 33 rfl p4095_135_b13_2 p4095_135_b13_3))) (aF1 (p4095_135_lu13) p4095_135_fu 3 p4095_135_u13_0 (aN2 (p4095_135_lu13) p4095_135_fu 3 3 6 rfl p4095_135_u13_1 p4095_135_u13_2))
lemma p4095_135_rg14 : ([p4095_135_st14]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb14 : List St := ([p4095_135_st14]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu14 : List St := ([p4095_135_st14]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b14_0 : ((p4095_135_lb14).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b14_1 : (((p4095_135_lb14).drop 10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b14_2 : (((p4095_135_lb14).drop 20).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b14_3 : (((p4095_135_lb14).drop 30).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b14_4 : ((p4095_135_lb14).drop 40).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u14_0 : ((p4095_135_lu14).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u14_1 : (((p4095_135_lu14).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u14_2 : ((p4095_135_lu14).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt14 : ([p4095_135_st14]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st14] p4095_135_lb14 p4095_135_lu14 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg14 (aF1 (p4095_135_lb14) p4095_135_fb 10 p4095_135_b14_0 (aN2 (p4095_135_lb14) p4095_135_fb 10 10 20 rfl p4095_135_b14_1 (aN2 (p4095_135_lb14) p4095_135_fb 20 10 30 rfl p4095_135_b14_2 (aN2 (p4095_135_lb14) p4095_135_fb 30 10 40 rfl p4095_135_b14_3 p4095_135_b14_4)))) (aF1 (p4095_135_lu14) p4095_135_fu 3 p4095_135_u14_0 (aN2 (p4095_135_lu14) p4095_135_fu 3 3 6 rfl p4095_135_u14_1 p4095_135_u14_2))
lemma p4095_135_rg15 : ([p4095_135_st15]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb15 : List St := ([p4095_135_st15]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu15 : List St := ([p4095_135_st15]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b15_0 : ((p4095_135_lb15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b15_1 : (((p4095_135_lb15).drop 15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b15_2 : ((p4095_135_lb15).drop 30).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u15_0 : ((p4095_135_lu15).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u15_1 : (((p4095_135_lu15).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u15_2 : ((p4095_135_lu15).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt15 : ([p4095_135_st15]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st15] p4095_135_lb15 p4095_135_lu15 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg15 (aF1 (p4095_135_lb15) p4095_135_fb 15 p4095_135_b15_0 (aN2 (p4095_135_lb15) p4095_135_fb 15 15 30 rfl p4095_135_b15_1 p4095_135_b15_2)) (aF1 (p4095_135_lu15) p4095_135_fu 3 p4095_135_u15_0 (aN2 (p4095_135_lu15) p4095_135_fu 3 3 6 rfl p4095_135_u15_1 p4095_135_u15_2))
lemma p4095_135_rg16 : ([p4095_135_st16]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb16 : List St := ([p4095_135_st16]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu16 : List St := ([p4095_135_st16]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b16_0 : ((p4095_135_lb16).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b16_1 : (((p4095_135_lb16).drop 10).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b16_2 : (((p4095_135_lb16).drop 20).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b16_3 : (((p4095_135_lb16).drop 30).take 10).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b16_4 : ((p4095_135_lb16).drop 40).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u16_0 : ((p4095_135_lu16).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u16_1 : (((p4095_135_lu16).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u16_2 : ((p4095_135_lu16).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt16 : ([p4095_135_st16]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st16] p4095_135_lb16 p4095_135_lu16 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg16 (aF1 (p4095_135_lb16) p4095_135_fb 10 p4095_135_b16_0 (aN2 (p4095_135_lb16) p4095_135_fb 10 10 20 rfl p4095_135_b16_1 (aN2 (p4095_135_lb16) p4095_135_fb 20 10 30 rfl p4095_135_b16_2 (aN2 (p4095_135_lb16) p4095_135_fb 30 10 40 rfl p4095_135_b16_3 p4095_135_b16_4)))) (aF1 (p4095_135_lu16) p4095_135_fu 3 p4095_135_u16_0 (aN2 (p4095_135_lu16) p4095_135_fu 3 3 6 rfl p4095_135_u16_1 p4095_135_u16_2))
lemma p4095_135_rg17 : ([p4095_135_st17]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb17 : List St := ([p4095_135_st17]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu17 : List St := ([p4095_135_st17]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b17_0 : ((p4095_135_lb17).take 28).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b17_1 : ((p4095_135_lb17).drop 28).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u17_0 : (p4095_135_lu17).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt17 : ([p4095_135_st17]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st17] p4095_135_lb17 p4095_135_lu17 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg17 (aF1 (p4095_135_lb17) p4095_135_fb 28 p4095_135_b17_0 p4095_135_b17_1) p4095_135_u17_0
lemma p4095_135_rg18 : ([p4095_135_st18]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb18 : List St := ([p4095_135_st18]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu18 : List St := ([p4095_135_st18]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxHeartbeats 0 in
lemma p4095_135_rg2_18 : (p4095_135_lb18).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb2_18 : List St := (p4095_135_lb18).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9)
def p4095_135_lu2_18 : List St := (p4095_135_lb18).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9)
lemma p4095_135_b18_0 : ((p4095_135_lb2_18).take 593).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_b18_1 : ((p4095_135_lb2_18).drop 593).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_v18_0 : ((p4095_135_lu2_18).take 165).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_v18_1 : ((p4095_135_lu2_18).drop 165).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_u18_0 : ((p4095_135_lu18).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u18_1 : (((p4095_135_lu18).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u18_2 : (((p4095_135_lu18).drop 6).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u18_3 : ((p4095_135_lu18).drop 9).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt18 : ([p4095_135_st18]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st18] p4095_135_lb18 p4095_135_lu18 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg18 (eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 7 9 10 13 12 p4095_135_fb p4095_135_fb2 p4095_135_fu2 p4095_135_lb18 p4095_135_lb2_18 p4095_135_lu2_18 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg2_18 (aF1 (p4095_135_lb2_18) p4095_135_fb2 593 p4095_135_b18_0 p4095_135_b18_1) (aF1 (p4095_135_lu2_18) p4095_135_fu2 165 p4095_135_v18_0 p4095_135_v18_1)) (aF1 (p4095_135_lu18) p4095_135_fu 3 p4095_135_u18_0 (aN2 (p4095_135_lu18) p4095_135_fu 3 3 6 rfl p4095_135_u18_1 (aN2 (p4095_135_lu18) p4095_135_fu 6 3 9 rfl p4095_135_u18_2 p4095_135_u18_3)))
lemma p4095_135_rg19 : ([p4095_135_st19]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb19 : List St := ([p4095_135_st19]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu19 : List St := ([p4095_135_st19]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b19_0 : ((p4095_135_lb19).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b19_1 : (((p4095_135_lb19).drop 14).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b19_2 : (((p4095_135_lb19).drop 28).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b19_3 : ((p4095_135_lb19).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u19_0 : ((p4095_135_lu19).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u19_1 : (((p4095_135_lu19).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u19_2 : ((p4095_135_lu19).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt19 : ([p4095_135_st19]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st19] p4095_135_lb19 p4095_135_lu19 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg19 (aF1 (p4095_135_lb19) p4095_135_fb 14 p4095_135_b19_0 (aN2 (p4095_135_lb19) p4095_135_fb 14 14 28 rfl p4095_135_b19_1 (aN2 (p4095_135_lb19) p4095_135_fb 28 14 42 rfl p4095_135_b19_2 p4095_135_b19_3))) (aF1 (p4095_135_lu19) p4095_135_fu 4 p4095_135_u19_0 (aN2 (p4095_135_lu19) p4095_135_fu 4 4 8 rfl p4095_135_u19_1 p4095_135_u19_2))
lemma p4095_135_rg20 : ([p4095_135_st20]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb20 : List St := ([p4095_135_st20]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu20 : List St := ([p4095_135_st20]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b20_0 : ((p4095_135_lb20).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b20_1 : (((p4095_135_lb20).drop 14).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b20_2 : (((p4095_135_lb20).drop 28).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b20_3 : ((p4095_135_lb20).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u20_0 : ((p4095_135_lu20).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u20_1 : (((p4095_135_lu20).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u20_2 : ((p4095_135_lu20).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt20 : ([p4095_135_st20]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st20] p4095_135_lb20 p4095_135_lu20 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg20 (aF1 (p4095_135_lb20) p4095_135_fb 14 p4095_135_b20_0 (aN2 (p4095_135_lb20) p4095_135_fb 14 14 28 rfl p4095_135_b20_1 (aN2 (p4095_135_lb20) p4095_135_fb 28 14 42 rfl p4095_135_b20_2 p4095_135_b20_3))) (aF1 (p4095_135_lu20) p4095_135_fu 4 p4095_135_u20_0 (aN2 (p4095_135_lu20) p4095_135_fu 4 4 8 rfl p4095_135_u20_1 p4095_135_u20_2))
lemma p4095_135_rg21 : ([p4095_135_st21]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb21 : List St := ([p4095_135_st21]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu21 : List St := ([p4095_135_st21]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b21_0 : ((p4095_135_lb21).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b21_1 : (((p4095_135_lb21).drop 9).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b21_2 : (((p4095_135_lb21).drop 18).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b21_3 : (((p4095_135_lb21).drop 27).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b21_4 : (((p4095_135_lb21).drop 36).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b21_5 : (((p4095_135_lb21).drop 45).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b21_6 : ((p4095_135_lb21).drop 54).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u21_0 : ((p4095_135_lu21).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u21_1 : (((p4095_135_lu21).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u21_2 : ((p4095_135_lu21).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt21 : ([p4095_135_st21]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st21] p4095_135_lb21 p4095_135_lu21 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg21 (aF1 (p4095_135_lb21) p4095_135_fb 9 p4095_135_b21_0 (aN2 (p4095_135_lb21) p4095_135_fb 9 9 18 rfl p4095_135_b21_1 (aN2 (p4095_135_lb21) p4095_135_fb 18 9 27 rfl p4095_135_b21_2 (aN2 (p4095_135_lb21) p4095_135_fb 27 9 36 rfl p4095_135_b21_3 (aN2 (p4095_135_lb21) p4095_135_fb 36 9 45 rfl p4095_135_b21_4 (aN2 (p4095_135_lb21) p4095_135_fb 45 9 54 rfl p4095_135_b21_5 p4095_135_b21_6)))))) (aF1 (p4095_135_lu21) p4095_135_fu 4 p4095_135_u21_0 (aN2 (p4095_135_lu21) p4095_135_fu 4 4 8 rfl p4095_135_u21_1 p4095_135_u21_2))
lemma p4095_135_rg22 : ([p4095_135_st22]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb22 : List St := ([p4095_135_st22]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu22 : List St := ([p4095_135_st22]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b22_0 : ((p4095_135_lb22).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b22_1 : (((p4095_135_lb22).drop 14).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b22_2 : (((p4095_135_lb22).drop 28).take 14).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b22_3 : ((p4095_135_lb22).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u22_0 : ((p4095_135_lu22).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u22_1 : (((p4095_135_lu22).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u22_2 : ((p4095_135_lu22).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt22 : ([p4095_135_st22]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st22] p4095_135_lb22 p4095_135_lu22 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg22 (aF1 (p4095_135_lb22) p4095_135_fb 14 p4095_135_b22_0 (aN2 (p4095_135_lb22) p4095_135_fb 14 14 28 rfl p4095_135_b22_1 (aN2 (p4095_135_lb22) p4095_135_fb 28 14 42 rfl p4095_135_b22_2 p4095_135_b22_3))) (aF1 (p4095_135_lu22) p4095_135_fu 4 p4095_135_u22_0 (aN2 (p4095_135_lu22) p4095_135_fu 4 4 8 rfl p4095_135_u22_1 p4095_135_u22_2))
lemma p4095_135_rg23 : ([p4095_135_st23]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb23 : List St := ([p4095_135_st23]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu23 : List St := ([p4095_135_st23]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b23_0 : ((p4095_135_lb23).take 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b23_1 : ((p4095_135_lb23).drop 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u23_0 : (p4095_135_lu23).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt23 : ([p4095_135_st23]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st23] p4095_135_lb23 p4095_135_lu23 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg23 (aF1 (p4095_135_lb23) p4095_135_fb 33 p4095_135_b23_0 p4095_135_b23_1) p4095_135_u23_0
lemma p4095_135_rg24 : ([p4095_135_st24]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb24 : List St := ([p4095_135_st24]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu24 : List St := ([p4095_135_st24]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b24_0 : ((p4095_135_lb24).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b24_1 : (((p4095_135_lb24).drop 9).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b24_2 : (((p4095_135_lb24).drop 18).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b24_3 : (((p4095_135_lb24).drop 27).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b24_4 : (((p4095_135_lb24).drop 36).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b24_5 : (((p4095_135_lb24).drop 45).take 9).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b24_6 : ((p4095_135_lb24).drop 54).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u24_0 : ((p4095_135_lu24).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u24_1 : (((p4095_135_lu24).drop 4).take 4).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u24_2 : ((p4095_135_lu24).drop 8).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt24 : ([p4095_135_st24]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st24] p4095_135_lb24 p4095_135_lu24 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg24 (aF1 (p4095_135_lb24) p4095_135_fb 9 p4095_135_b24_0 (aN2 (p4095_135_lb24) p4095_135_fb 9 9 18 rfl p4095_135_b24_1 (aN2 (p4095_135_lb24) p4095_135_fb 18 9 27 rfl p4095_135_b24_2 (aN2 (p4095_135_lb24) p4095_135_fb 27 9 36 rfl p4095_135_b24_3 (aN2 (p4095_135_lb24) p4095_135_fb 36 9 45 rfl p4095_135_b24_4 (aN2 (p4095_135_lb24) p4095_135_fb 45 9 54 rfl p4095_135_b24_5 p4095_135_b24_6)))))) (aF1 (p4095_135_lu24) p4095_135_fu 4 p4095_135_u24_0 (aN2 (p4095_135_lu24) p4095_135_fu 4 4 8 rfl p4095_135_u24_1 p4095_135_u24_2))
lemma p4095_135_rg25 : ([p4095_135_st25]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb25 : List St := ([p4095_135_st25]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu25 : List St := ([p4095_135_st25]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b25_0 : ((p4095_135_lb25).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b25_1 : (((p4095_135_lb25).drop 15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b25_2 : ((p4095_135_lb25).drop 30).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u25_0 : ((p4095_135_lu25).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u25_1 : (((p4095_135_lu25).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u25_2 : ((p4095_135_lu25).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt25 : ([p4095_135_st25]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st25] p4095_135_lb25 p4095_135_lu25 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg25 (aF1 (p4095_135_lb25) p4095_135_fb 15 p4095_135_b25_0 (aN2 (p4095_135_lb25) p4095_135_fb 15 15 30 rfl p4095_135_b25_1 p4095_135_b25_2)) (aF1 (p4095_135_lu25) p4095_135_fu 3 p4095_135_u25_0 (aN2 (p4095_135_lu25) p4095_135_fu 3 3 6 rfl p4095_135_u25_1 p4095_135_u25_2))
lemma p4095_135_rg26 : ([p4095_135_st26]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb26 : List St := ([p4095_135_st26]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu26 : List St := ([p4095_135_st26]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b26_0 : ((p4095_135_lb26).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b26_1 : (((p4095_135_lb26).drop 15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b26_2 : ((p4095_135_lb26).drop 30).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u26_0 : ((p4095_135_lu26).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u26_1 : (((p4095_135_lu26).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u26_2 : ((p4095_135_lu26).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt26 : ([p4095_135_st26]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st26] p4095_135_lb26 p4095_135_lu26 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg26 (aF1 (p4095_135_lb26) p4095_135_fb 15 p4095_135_b26_0 (aN2 (p4095_135_lb26) p4095_135_fb 15 15 30 rfl p4095_135_b26_1 p4095_135_b26_2)) (aF1 (p4095_135_lu26) p4095_135_fu 3 p4095_135_u26_0 (aN2 (p4095_135_lu26) p4095_135_fu 3 3 6 rfl p4095_135_u26_1 p4095_135_u26_2))
lemma p4095_135_rg27 : ([p4095_135_st27]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb27 : List St := ([p4095_135_st27]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu27 : List St := ([p4095_135_st27]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b27_0 : ((p4095_135_lb27).take 7).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b27_1 : (((p4095_135_lb27).drop 7).take 7).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b27_2 : (((p4095_135_lb27).drop 14).take 7).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b27_3 : (((p4095_135_lb27).drop 21).take 7).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b27_4 : (((p4095_135_lb27).drop 28).take 7).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b27_5 : (((p4095_135_lb27).drop 35).take 7).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b27_6 : ((p4095_135_lb27).drop 42).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u27_0 : ((p4095_135_lu27).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u27_1 : (((p4095_135_lu27).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u27_2 : ((p4095_135_lu27).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt27 : ([p4095_135_st27]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st27] p4095_135_lb27 p4095_135_lu27 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg27 (aF1 (p4095_135_lb27) p4095_135_fb 7 p4095_135_b27_0 (aN2 (p4095_135_lb27) p4095_135_fb 7 7 14 rfl p4095_135_b27_1 (aN2 (p4095_135_lb27) p4095_135_fb 14 7 21 rfl p4095_135_b27_2 (aN2 (p4095_135_lb27) p4095_135_fb 21 7 28 rfl p4095_135_b27_3 (aN2 (p4095_135_lb27) p4095_135_fb 28 7 35 rfl p4095_135_b27_4 (aN2 (p4095_135_lb27) p4095_135_fb 35 7 42 rfl p4095_135_b27_5 p4095_135_b27_6)))))) (aF1 (p4095_135_lu27) p4095_135_fu 3 p4095_135_u27_0 (aN2 (p4095_135_lu27) p4095_135_fu 3 3 6 rfl p4095_135_u27_1 p4095_135_u27_2))
lemma p4095_135_rg28 : ([p4095_135_st28]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb28 : List St := ([p4095_135_st28]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu28 : List St := ([p4095_135_st28]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b28_0 : ((p4095_135_lb28).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b28_1 : (((p4095_135_lb28).drop 15).take 15).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b28_2 : ((p4095_135_lb28).drop 30).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u28_0 : ((p4095_135_lu28).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u28_1 : (((p4095_135_lu28).drop 3).take 3).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_u28_2 : ((p4095_135_lu28).drop 6).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt28 : ([p4095_135_st28]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st28] p4095_135_lb28 p4095_135_lu28 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg28 (aF1 (p4095_135_lb28) p4095_135_fb 15 p4095_135_b28_0 (aN2 (p4095_135_lb28) p4095_135_fb 15 15 30 rfl p4095_135_b28_1 p4095_135_b28_2)) (aF1 (p4095_135_lu28) p4095_135_fu 3 p4095_135_u28_0 (aN2 (p4095_135_lu28) p4095_135_fu 3 3 6 rfl p4095_135_u28_1 p4095_135_u28_2))
lemma p4095_135_rg29 : ([p4095_135_st29]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb29 : List St := ([p4095_135_st29]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu29 : List St := ([p4095_135_st29]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b29_0 : ((p4095_135_lb29).take 27).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b29_1 : ((p4095_135_lb29).drop 27).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u29_0 : (p4095_135_lu29).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt29 : ([p4095_135_st29]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st29] p4095_135_lb29 p4095_135_lu29 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg29 (aF1 (p4095_135_lb29) p4095_135_fb 27 p4095_135_b29_0 p4095_135_b29_1) p4095_135_u29_0
lemma p4095_135_rg30 : ([p4095_135_st30]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb30 : List St := ([p4095_135_st30]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu30 : List St := ([p4095_135_st30]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b30_0 : ((p4095_135_lb30).take 41).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b30_1 : ((p4095_135_lb30).drop 41).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u30_0 : (p4095_135_lu30).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt30 : ([p4095_135_st30]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st30] p4095_135_lb30 p4095_135_lu30 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg30 (aF1 (p4095_135_lb30) p4095_135_fb 41 p4095_135_b30_0 p4095_135_b30_1) p4095_135_u30_0
lemma p4095_135_rg31 : ([p4095_135_st31]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb31 : List St := ([p4095_135_st31]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu31 : List St := ([p4095_135_st31]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b31_0 : ((p4095_135_lb31).take 34).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b31_1 : ((p4095_135_lb31).drop 34).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u31_0 : (p4095_135_lu31).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt31 : ([p4095_135_st31]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st31] p4095_135_lb31 p4095_135_lu31 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg31 (aF1 (p4095_135_lb31) p4095_135_fb 34 p4095_135_b31_0 p4095_135_b31_1) p4095_135_u31_0
lemma p4095_135_rg32 : ([p4095_135_st32]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb32 : List St := ([p4095_135_st32]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu32 : List St := ([p4095_135_st32]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b32_0 : ((p4095_135_lb32).take 34).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b32_1 : ((p4095_135_lb32).drop 34).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u32_0 : (p4095_135_lu32).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt32 : ([p4095_135_st32]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st32] p4095_135_lb32 p4095_135_lu32 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg32 (aF1 (p4095_135_lb32) p4095_135_fb 34 p4095_135_b32_0 p4095_135_b32_1) p4095_135_u32_0
lemma p4095_135_rg33 : ([p4095_135_st33]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb33 : List St := ([p4095_135_st33]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu33 : List St := ([p4095_135_st33]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b33_0 : ((p4095_135_lb33).take 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b33_1 : ((p4095_135_lb33).drop 33).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u33_0 : (p4095_135_lu33).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt33 : ([p4095_135_st33]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st33] p4095_135_lb33 p4095_135_lu33 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg33 (aF1 (p4095_135_lb33) p4095_135_fb 33 p4095_135_b33_0 p4095_135_b33_1) p4095_135_u33_0
lemma p4095_135_rg34 : ([p4095_135_st34]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb34 : List St := ([p4095_135_st34]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu34 : List St := ([p4095_135_st34]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
lemma p4095_135_b34_0 : ((p4095_135_lb34).take 34).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_b34_1 : ((p4095_135_lb34).drop 34).all p4095_135_fb = true := by decide +kernel
lemma p4095_135_u34_0 : (p4095_135_lu34).all p4095_135_fu = true := by decide +kernel
lemma p4095_135_rt34 : ([p4095_135_st34]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st34] p4095_135_lb34 p4095_135_lu34 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg34 (aF1 (p4095_135_lb34) p4095_135_fb 34 p4095_135_b34_0 p4095_135_b34_1) p4095_135_u34_0
lemma p4095_135_rg35 : ([p4095_135_st35]).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb35 : List St := ([p4095_135_st35]).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
def p4095_135_lu35 : List St := ([p4095_135_st35]).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxHeartbeats 0 in
lemma p4095_135_rg2_35 : (p4095_135_lb35).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lb2_35 : List St := (p4095_135_lb35).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9)
def p4095_135_lu2_35 : List St := (p4095_135_lb35).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9)
lemma p4095_135_b35_0 : ((p4095_135_lb2_35).take 323).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_b35_1 : (((p4095_135_lb2_35).drop 323).take 323).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_b35_2 : (((p4095_135_lb2_35).drop 646).take 323).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_b35_3 : (((p4095_135_lb2_35).drop 969).take 323).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_b35_4 : ((p4095_135_lb2_35).drop 1292).all p4095_135_fb2 = true := by decide +kernel
lemma p4095_135_v35_0 : ((p4095_135_lu2_35).take 120).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_v35_1 : ((p4095_135_lu2_35).drop 120).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_rgu_35 : (p4095_135_lu35).all (fun s => !isGoalW 0xb0028198 s.ws) = true := by decide +kernel
def p4095_135_lub_35 : List St := (p4095_135_lu35).flatMap (kidsLB 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9)
def p4095_135_luu_35 : List St := (p4095_135_lu35).flatMap (kidsLU 0xfbe03efbe 0xffffffffffffffffffffffffffffffffffff 0x820820820820 9)
lemma p4095_135_ub35_0 : ((p4095_135_lub_35).take 96).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_ub35_1 : (((p4095_135_lub_35).drop 96).take 96).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_ub35_2 : (((p4095_135_lub_35).drop 192).take 96).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_ub35_3 : ((p4095_135_lub_35).drop 288).all p4095_135_fu2 = true := by decide +kernel
lemma p4095_135_uu35_0 : ((p4095_135_luu_35).take 48).all p4095_135_fuu = true := by decide +kernel
lemma p4095_135_uu35_1 : ((p4095_135_luu_35).drop 48).all p4095_135_fuu = true := by decide +kernel
lemma p4095_135_rt35 : ([p4095_135_st35]).all p4095_135_fr = true := eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 8 10 11 13 12 p4095_135_fr p4095_135_fb p4095_135_fu [p4095_135_st35] p4095_135_lb35 p4095_135_lu35 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg35 (eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 7 9 10 13 12 p4095_135_fb p4095_135_fb2 p4095_135_fu2 p4095_135_lb35 p4095_135_lb2_35 p4095_135_lu2_35 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rg2_35 (aF1 (p4095_135_lb2_35) p4095_135_fb2 323 p4095_135_b35_0 (aN2 (p4095_135_lb2_35) p4095_135_fb2 323 323 646 rfl p4095_135_b35_1 (aN2 (p4095_135_lb2_35) p4095_135_fb2 646 323 969 rfl p4095_135_b35_2 (aN2 (p4095_135_lb2_35) p4095_135_fb2 969 323 1292 rfl p4095_135_b35_3 p4095_135_b35_4)))) (aF1 (p4095_135_lu2_35) p4095_135_fu2 120 p4095_135_v35_0 p4095_135_v35_1)) (eR2 0xfbe03efbe 0xb0028198 0xf0e016e26 0xffffffffffffffffffffffffffffffffffff 0x820820820820 7 9 10 12 11 p4095_135_fu p4095_135_fu2 p4095_135_fuu p4095_135_lu35 p4095_135_lub_35 p4095_135_luu_35 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4095_135_rgu_35 (aF1 (p4095_135_lub_35) p4095_135_fu2 96 p4095_135_ub35_0 (aN2 (p4095_135_lub_35) p4095_135_fu2 96 96 192 rfl p4095_135_ub35_1 (aN2 (p4095_135_lub_35) p4095_135_fu2 192 96 288 rfl p4095_135_ub35_2 p4095_135_ub35_3))) (aF1 (p4095_135_luu_35) p4095_135_fuu 48 p4095_135_uu35_0 p4095_135_uu35_1))
lemma p4095_135 : SubRefute (pF 4095) 0xfbe03efbe 11 13 := pS (pF 4095) p4095_135_s (bC p4095_134 (bC p4095_133 (bC p4095_132 (bC p4095_125 (bC p4095_117 (bC p4095_101 (bC p4095_70 (bC p4095_35 bN)))))))) (Or.inl (uFR rfl (mAT p4095_135_sub (aCS p4095_135_rt0 (aCS p4095_135_rt1 (aCS p4095_135_rt2 (aCS p4095_135_rt3 (aCS p4095_135_rt4 (aCS p4095_135_rt5 (aCS p4095_135_rt6 (aCS p4095_135_rt7 (aCS p4095_135_rt8 (aCS p4095_135_rt9 (aCS p4095_135_rt10 (aCS p4095_135_rt11 (aCS p4095_135_rt12 (aCS p4095_135_rt13 (aCS p4095_135_rt14 (aCS p4095_135_rt15 (aCS p4095_135_rt16 (aCS p4095_135_rt17 (aCS p4095_135_rt18 (aCS p4095_135_rt19 (aCS p4095_135_rt20 (aCS p4095_135_rt21 (aCS p4095_135_rt22 (aCS p4095_135_rt23 (aCS p4095_135_rt24 (aCS p4095_135_rt25 (aCS p4095_135_rt26 (aCS p4095_135_rt27 (aCS p4095_135_rt28 (aCS p4095_135_rt29 (aCS p4095_135_rt30 (aCS p4095_135_rt31 (aCS p4095_135_rt32 (aCS p4095_135_rt33 (aCS p4095_135_rt34 (aCS p4095_135_rt35 (aNL p4095_135_fr))))))))))))))))))))))))))))))))))))))))
lemma closed_4095 : blockedPool (pF 4095) := bR (pF 4095) 0xfbe03efbe 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4095_135
lemma p4094_0 : SubRefute (pF 4094) 0x3aeba 6 13 := tP (pF 4095) (pF 4094) 0x3aeba 6 6 (by decide +kernel) (by decide +kernel) p4095_120
lemma p4094_1 : SubRefute (pF 4094) 0x3a000eba 6 13 := tP (pF 4095) (pF 4094) 0x3a000eba 6 6 (by decide +kernel) (by decide +kernel) p4095_121
lemma p4094_2 : SubRefute (pF 4094) 0x3a03a03a 6 13 := tP (pF 4095) (pF 4094) 0x3a03a03a 6 6 (by decide +kernel) (by decide +kernel) p4095_122
lemma p4094_3 : SubRefute (pF 4094) 0x3a03ae80 6 13 := tP (pF 4095) (pF 4094) 0x3a03ae80 6 6 (by decide +kernel) (by decide +kernel) p4095_118
lemma p4094_4 : SubRefute (pF 4094) 0x2a02aaaa 6 13 := tP (pF 4095) (pF 4094) 0x2a02aaaa 6 6 (by decide +kernel) (by decide +kernel) p4095_54
lemma p4094_5 : SubRefute (pF 4094) 0x32032cb2 6 13 := tP (pF 4095) (pF 4094) 0x32032cb2 6 6 (by decide +kernel) (by decide +kernel) p4095_85
lemma p4094_6 : SubRefute (pF 4094) 0x38038e38 6 13 := tP (pF 4095) (pF 4094) 0x38038e38 6 6 (by decide +kernel) (by decide +kernel) p4095_111
lemma p4094_7_h : uNB 4094 0x1a01a69a 0x10008098 0xa012602 0x7ffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4094_7 : SubRefute (pF 4094) 0x1a01a69a 7 13 := uN 4094 0x1a01a69a 0x10008098 0xa012602 0x7ffffffff 0x0 0x0 7 [] bN p4094_7_h
def p4094_8_w0 : W := ⟨0xe80,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x40000000,0x0,0x40000000⟩
def p4094_8_w1 : W := ⟨0x3a000,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0x1000000000,0x0,0x1000000000⟩
def p4094_8_w2 : W := ⟨0x3a000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x40000000000,0x0,0x40000000000⟩
def p4094_8_w3 : W := ⟨0x2002082,0x7fc0000,0x28542a150a8542a1,0x5780000,0x28542a150d7942a1,0x40,0x0,0x40⟩
def p4094_8_w4 : W := ⟨0x8008208,0xff80001ff,0x4120904824120904,0x7d80000fb,0x41209047dc1208fb,0x1000,0x0,0x1000⟩
def p4094_8_w5 : W := ⟨0x10010410,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0x40000,0x0,0x40000⟩
def p4094_8_w6 : W := ⟨0x20020820,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0x1,0x0,0x1⟩
def p4094_8_iw : List W := [p4094_8_w0,p4094_8_w1,p4094_8_w2,p4094_8_w3,p4094_8_w4,p4094_8_w5,p4094_8_w6]
lemma p4094_8_s : cN (pF 4094) 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9 [(0x1a01a69a,8),(0x38038e38,7),(0x32032cb2,7),(0x2a02aaaa,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3a000eba,7),(0x3aeba,7)] p4094_8_iw = true := by decide +kernel
def p4094_8_r : List St := (((p4094_8_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩))
def p4094_8_fr : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4094_8_st0 : St := ⟨0,0x861862861861,[p4094_8_w0,p4094_8_w1,p4094_8_w2,p4094_8_w3,p4094_8_w4,p4094_8_w5]⟩
def p4094_8_st1 : St := ⟨0,0x8618628a1860,[p4094_8_w0,p4094_8_w1,p4094_8_w2,p4094_8_w3,p4094_8_w4,p4094_8_w6]⟩
def p4094_8_st2 : St := ⟨0,0x861862862860,[p4094_8_w0,p4094_8_w1,p4094_8_w2,p4094_8_w3,p4094_8_w5,p4094_8_w6]⟩
def p4094_8_st3 : St := ⟨0,0x8618628618a0,[p4094_8_w0,p4094_8_w1,p4094_8_w2,p4094_8_w4,p4094_8_w5,p4094_8_w6]⟩
def p4094_8_st4 : St := ⟨0,0x861862861860,[p4094_8_w0,p4094_8_w1,p4094_8_w2,p4094_8_w3,p4094_8_w4,p4094_8_w5,p4094_8_w6]⟩
def p4094_8_rl : List St := [p4094_8_st0,p4094_8_st1,p4094_8_st2,p4094_8_st3,p4094_8_st4]
lemma p4094_8_sub : (p4094_8_r).all (fun s => (p4094_8_rl).contains s) = true := by decide +kernel
def p4094_8_fb : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p4094_8_fu : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 12 s.ls s.pz s.ws
lemma p4094_8_rg0 : ([p4094_8_st0]).all (fun s => !isGoalW 0x30028098 s.ws) = true := by decide +kernel
def p4094_8_lb0 : List St := ([p4094_8_st0]).flatMap (kidsLB 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
def p4094_8_lu0 : List St := ([p4094_8_st0]).flatMap (kidsLU 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
lemma p4094_8_b0_0 : (p4094_8_lb0).all p4094_8_fb = true := by decide +kernel
lemma p4094_8_u0_0 : (p4094_8_lu0).all p4094_8_fu = true := by decide +kernel
lemma p4094_8_rt0 : ([p4094_8_st0]).all p4094_8_fr = true := eR2 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 6 8 9 13 12 p4094_8_fr p4094_8_fb p4094_8_fu [p4094_8_st0] p4094_8_lb0 p4094_8_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4094_8_rg0 p4094_8_b0_0 p4094_8_u0_0
lemma p4094_8_rt1 : ([p4094_8_st1]).all p4094_8_fr = true := by decide +kernel
lemma p4094_8_rt2 : ([p4094_8_st2]).all p4094_8_fr = true := by decide +kernel
lemma p4094_8_rt3 : ([p4094_8_st3]).all p4094_8_fr = true := by decide +kernel
lemma p4094_8_rt4 : ([p4094_8_st4]).all p4094_8_fr = true := by decide +kernel
lemma p4094_8 : SubRefute (pF 4094) 0x3a03aeba 9 13 := pS (pF 4094) p4094_8_s (bC p4094_7 (bC p4094_6 (bC p4094_5 (bC p4094_4 (bC p4094_3 (bC p4094_2 (bC p4094_1 (bC p4094_0 bN)))))))) (Or.inl (uFR rfl (mAT p4094_8_sub (aCS p4094_8_rt0 (aCS p4094_8_rt1 (aCS p4094_8_rt2 (aCS p4094_8_rt3 (aCS p4094_8_rt4 (aNL p4094_8_fr)))))))))
lemma closed_4094 : blockedPool (pF 4094) := bR (pF 4094) 0x3a03aeba 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4094_8
lemma p4093_0_h : uNB 4093 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4093_0 : SubRefute (pF 4093) 0x32cb2 5 13 := uN 4093 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] bN p4093_0_h
lemma p4093_1_h : uNB 4093 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4093_1 : SubRefute (pF 4093) 0x1a69a 6 13 := uN 4093 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 6 [] bN p4093_1_h
lemma p4093_2_h : uNB 4093 0x2aaaa 0x28088 0x2a22 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4093_2 : SubRefute (pF 4093) 0x2aaaa 6 13 := uN 4093 0x2aaaa 0x28088 0x2a22 0xfffff 0x0 0x0 6 [] bN p4093_2_h
def p4093_3_w0 : W := ⟨0x3a,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0x0,0x0,0x0⟩
def p4093_3_w1 : W := ⟨0x3a000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0x0,0x0,0x0⟩
def p4093_3_w2 : W := ⟨0x2082,0x1fc000,0x2142850a1,0x178000,0x2143790a1,0x0,0x0,0x0⟩
def p4093_3_w3 : W := ⟨0x8208,0xfe0007f,0x40810204,0xf60007b,0x4f61027b,0x1000,0x0,0x1000⟩
def p4093_3_w4 : W := ⟨0x10410,0x3f80,0x489122448,0x1b80,0x489121bc8,0x1,0x0,0x1⟩
def p4093_3_w5 : W := ⟨0x20820,0x7f0000000,0x122448912,0x6d0000000,0x6d2448912,0x40,0x0,0x40⟩
def p4093_3_iw : List W := [p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w4,p4093_3_w5]
lemma p4093_3_s : cN (pF 4093) 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x20820 0x22861 8 [(0x2aaaa,7),(0x1a69a,7),(0x32cb2,6)] p4093_3_iw = true := by decide +kernel
def p4093_3_r : List St := (((p4093_3_iw).sublists.filter (oR 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩))
def p4093_3_fr : St → Bool := fun s => !nF 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x20820 8 13 s.ls s.pz s.ws
def p4093_3_st0 : St := ⟨0,0x21860,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w4]⟩
def p4093_3_st1 : St := ⟨0,0x21821,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w5]⟩
def p4093_3_st2 : St := ⟨0,0x22820,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w4,p4093_3_w5]⟩
def p4093_3_st3 : St := ⟨0,0x21820,[p4093_3_w0,p4093_3_w1,p4093_3_w3,p4093_3_w4,p4093_3_w5]⟩
def p4093_3_st4 : St := ⟨0,0x21820,[p4093_3_w0,p4093_3_w1,p4093_3_w2,p4093_3_w3,p4093_3_w4,p4093_3_w5]⟩
def p4093_3_rl : List St := [p4093_3_st0,p4093_3_st1,p4093_3_st2,p4093_3_st3,p4093_3_st4]
lemma p4093_3_sub : (p4093_3_r).all (fun s => (p4093_3_rl).contains s) = true := by decide +kernel
lemma p4093_3_rt0 : ([p4093_3_st0]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt1 : ([p4093_3_st1]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt2 : ([p4093_3_st2]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt3 : ([p4093_3_st3]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3_rt4 : ([p4093_3_st4]).all p4093_3_fr = true := by decide +kernel
lemma p4093_3 : SubRefute (pF 4093) 0x3aeba 8 13 := pS (pF 4093) p4093_3_s (bC p4093_2 (bC p4093_1 (bC p4093_0 bN))) (Or.inl (uFR rfl (mAT p4093_3_sub (aCS p4093_3_rt0 (aCS p4093_3_rt1 (aCS p4093_3_rt2 (aCS p4093_3_rt3 (aCS p4093_3_rt4 (aNL p4093_3_fr)))))))))
lemma closed_4093 : blockedPool (pF 4093) := bR (pF 4093) 0x3aeba 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4093_3
lemma p4091_0 : SubRefute (pF 4091) 0x3aeba 6 13 := tP (pF 4095) (pF 4091) 0x3aeba 6 6 (by decide +kernel) (by decide +kernel) p4095_120
lemma p4091_1 : SubRefute (pF 4091) 0x3a000eba 6 13 := tP (pF 4095) (pF 4091) 0x3a000eba 6 6 (by decide +kernel) (by decide +kernel) p4095_121
lemma p4091_2 : SubRefute (pF 4091) 0x3a03a03a 6 13 := tP (pF 4095) (pF 4091) 0x3a03a03a 6 6 (by decide +kernel) (by decide +kernel) p4095_122
lemma p4091_3 : SubRefute (pF 4091) 0x3a03ae80 6 13 := tP (pF 4095) (pF 4091) 0x3a03ae80 6 6 (by decide +kernel) (by decide +kernel) p4095_118
lemma p4091_4 : SubRefute (pF 4091) 0x1a01a69a 6 13 := tP (pF 4095) (pF 4091) 0x1a01a69a 6 6 (by decide +kernel) (by decide +kernel) p4095_19
lemma p4091_5 : SubRefute (pF 4091) 0x32032cb2 6 13 := tP (pF 4095) (pF 4091) 0x32032cb2 6 6 (by decide +kernel) (by decide +kernel) p4095_85
lemma p4091_6 : SubRefute (pF 4091) 0x38038e38 6 13 := tP (pF 4095) (pF 4091) 0x38038e38 6 6 (by decide +kernel) (by decide +kernel) p4095_111
lemma p4091_7_h : uNB 4091 0x2a02aaaa 0x20028088 0xa002a22 0x7ffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4091_7 : SubRefute (pF 4091) 0x2a02aaaa 7 13 := uN 4091 0x2a02aaaa 0x20028088 0xa002a22 0x7ffffffff 0x0 0x0 7 [] bN p4091_7_h
def p4091_8_w0 : W := ⟨0x3a,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1000000,0x0,0x1000000⟩
def p4091_8_w1 : W := ⟨0xe80,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x40000000,0x0,0x40000000⟩
def p4091_8_w2 : W := ⟨0x3a000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x40000000000,0x0,0x40000000000⟩
def p4091_8_w3 : W := ⟨0x2002082,0x7fc0000,0x28542a150a8542a1,0x5780000,0x28542a150d7942a1,0x40,0x0,0x40⟩
def p4091_8_w4 : W := ⟨0x8008208,0xff80001ff,0x4120904824120904,0x7d80000fb,0x41209047dc1208fb,0x1000,0x0,0x1000⟩
def p4091_8_w5 : W := ⟨0x10010410,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0x1,0x0,0x1⟩
def p4091_8_w6 : W := ⟨0x20020820,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0x40000,0x0,0x40000⟩
def p4091_8_iw : List W := [p4091_8_w0,p4091_8_w1,p4091_8_w2,p4091_8_w3,p4091_8_w4,p4091_8_w5,p4091_8_w6]
lemma p4091_8_s : cN (pF 4091) 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9 [(0x2a02aaaa,8),(0x38038e38,7),(0x32032cb2,7),(0x1a01a69a,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3a000eba,7),(0x3aeba,7)] p4091_8_iw = true := by decide +kernel
def p4091_8_r : List St := (((p4091_8_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩))
def p4091_8_fr : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4091_8_st0 : St := ⟨0,0x8628618a1860,[p4091_8_w0,p4091_8_w1,p4091_8_w2,p4091_8_w3,p4091_8_w4,p4091_8_w5]⟩
def p4091_8_st1 : St := ⟨0,0x862861861861,[p4091_8_w0,p4091_8_w1,p4091_8_w2,p4091_8_w3,p4091_8_w4,p4091_8_w6]⟩
def p4091_8_st2 : St := ⟨0,0x862861862860,[p4091_8_w0,p4091_8_w1,p4091_8_w2,p4091_8_w3,p4091_8_w5,p4091_8_w6]⟩
def p4091_8_st3 : St := ⟨0,0x8628618618a0,[p4091_8_w0,p4091_8_w1,p4091_8_w2,p4091_8_w4,p4091_8_w5,p4091_8_w6]⟩
def p4091_8_st4 : St := ⟨0,0x862861861860,[p4091_8_w0,p4091_8_w1,p4091_8_w2,p4091_8_w3,p4091_8_w4,p4091_8_w5,p4091_8_w6]⟩
def p4091_8_rl : List St := [p4091_8_st0,p4091_8_st1,p4091_8_st2,p4091_8_st3,p4091_8_st4]
lemma p4091_8_sub : (p4091_8_r).all (fun s => (p4091_8_rl).contains s) = true := by decide +kernel
def p4091_8_fb : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p4091_8_fu : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 12 s.ls s.pz s.ws
lemma p4091_8_rt0 : ([p4091_8_st0]).all p4091_8_fr = true := by decide +kernel
lemma p4091_8_rg1 : ([p4091_8_st1]).all (fun s => !isGoalW 0x30028098 s.ws) = true := by decide +kernel
def p4091_8_lb1 : List St := ([p4091_8_st1]).flatMap (kidsLB 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
def p4091_8_lu1 : List St := ([p4091_8_st1]).flatMap (kidsLU 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
lemma p4091_8_b1_0 : (p4091_8_lb1).all p4091_8_fb = true := by decide +kernel
lemma p4091_8_u1_0 : (p4091_8_lu1).all p4091_8_fu = true := by decide +kernel
lemma p4091_8_rt1 : ([p4091_8_st1]).all p4091_8_fr = true := eR2 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 6 8 9 13 12 p4091_8_fr p4091_8_fb p4091_8_fu [p4091_8_st1] p4091_8_lb1 p4091_8_lu1 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4091_8_rg1 p4091_8_b1_0 p4091_8_u1_0
lemma p4091_8_rt2 : ([p4091_8_st2]).all p4091_8_fr = true := by decide +kernel
lemma p4091_8_rt3 : ([p4091_8_st3]).all p4091_8_fr = true := by decide +kernel
lemma p4091_8_rt4 : ([p4091_8_st4]).all p4091_8_fr = true := by decide +kernel
lemma p4091_8 : SubRefute (pF 4091) 0x3a03aeba 9 13 := pS (pF 4091) p4091_8_s (bC p4091_7 (bC p4091_6 (bC p4091_5 (bC p4091_4 (bC p4091_3 (bC p4091_2 (bC p4091_1 (bC p4091_0 bN)))))))) (Or.inl (uFR rfl (mAT p4091_8_sub (aCS p4091_8_rt0 (aCS p4091_8_rt1 (aCS p4091_8_rt2 (aCS p4091_8_rt3 (aCS p4091_8_rt4 (aNL p4091_8_fr)))))))))
lemma closed_4091 : blockedPool (pF 4091) := bR (pF 4091) 0x3a03aeba 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4091_8
lemma p4087_0_h : uNB 4087 0x600618600 0x408000 0x600210600 0xfff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4087_0 : SubRefute (pF 4087) 0x600618600 5 13 := uN 4087 0x600618600 0x408000 0x600210600 0xfff 0x0 0x0 5 [] bN p4087_0_h
lemma p4087_1_h : uNB 4087 0x79e780 0x408180 0x396600 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4087_1 : SubRefute (pF 4087) 0x79e780 6 13 := uN 4087 0x79e780 0x408180 0x396600 0xffffffff 0x0 0x0 6 [] bN p4087_1_h
lemma p4087_2_h : uNB 4087 0x580580580 0x80400180 0x500180400 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4087_2 : SubRefute (pF 4087) 0x580580580 6 13 := uN 4087 0x580580580 0x80400180 0x500180400 0xfffff 0x0 0x0 6 [] bN p4087_2_h
lemma p4087_3_h : uNB 4087 0x780780780 0x80400180 0x700380600 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4087_3 : SubRefute (pF 4087) 0x780780780 6 13 := uN 4087 0x780780780 0x80400180 0x700380600 0xffffffff 0x0 0x0 6 [] bN p4087_3_h
lemma p4087_4_h : uNB 4087 0x78079e000 0x80408000 0x700396000 0x7ffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4087_4 : SubRefute (pF 4087) 0x78079e000 6 13 := uN 4087 0x78079e000 0x80408000 0x700396000 0x7ffffff 0x0 0x0 6 [] bN p4087_4_h
lemma p4087_5_h : uNB 4087 0x68069a680 0x80408080 0x600292600 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4087_5 : SubRefute (pF 4087) 0x68069a680 6 13 := uN 4087 0x68069a680 0x80408080 0x600292600 0xffffffff 0x0 0x0 6 [] bN p4087_5_h
lemma p4087_6_h : uNB 4087 0x70071c700 0x408100 0x700314600 0x7ffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4087_6 : SubRefute (pF 4087) 0x70071c700 6 13 := uN 4087 0x70071c700 0x408100 0x700314600 0x7ffffff 0x0 0x0 6 [] bN p4087_6_h
lemma p4087_7_h : uNB 4087 0x580596580 0x80400180 0x500196400 0xffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4087_7 : SubRefute (pF 4087) 0x580596580 7 13 := uN 4087 0x580596580 0x80400180 0x500196400 0xffffffff 0x0 0x0 7 [] bN p4087_7_h
def p4087_8_w0 : W := ⟨0x780,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0x40000,0x0,0x40000⟩
def p4087_8_w1 : W := ⟨0x1e000,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,0x41000000,0x0,0x41000000⟩
def p4087_8_w2 : W := ⟨0x780000000,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0x1000000000,0x0,0x1000000000⟩
def p4087_8_w3 : W := ⟨0x80082080,0x7ff000000007ff,0x2404809012024,0x7db000000007db,0x7db048090127db,0x40000000040,0x0,0x40000000040⟩
def p4087_8_w4 : W := ⟨0x100104100,0x3ff800,0x148290520a4148,0x35b800,0x1482905235b948,0x40000001000,0x0,0x40000001000⟩
def p4087_8_w5 : W := ⟨0x200208200,0x1ffc00000,0x281502a0540a81,0x15f800000,0x2815035f940a81,0x40000001,0x0,0x40000001⟩
def p4087_8_w6 : W := ⟨0x400410400,0xffe00000000,0x41282504a09412,0x7da00000000,0x4127db04a09412,0x0,0x0,0x0⟩
def p4087_8_iw : List W := [p4087_8_w0,p4087_8_w1,p4087_8_w2,p4087_8_w3,p4087_8_w4,p4087_8_w5,p4087_8_w6]
lemma p4087_8_s : cN (pF 4087) 0x78079e780 0x80408180 0x700396600 0x7fffffffffffff 0x820820820820 0x8e28a28a28a1 9 [(0x580596580,8),(0x70071c700,7),(0x68069a680,7),(0x78079e000,7),(0x780780780,7),(0x580580580,7),(0x79e780,7),(0x600618600,6)] p4087_8_iw = true := by decide +kernel
def p4087_8_r : List St := (((p4087_8_iw).sublists.filter (oR 0x7fffffffffffff 0x820820820820 0x8e28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8e28a28a28a1 (sumC l), l⟩))
def p4087_8_fr : St → Bool := fun s => !nF 0x78079e780 0x80408180 0x700396600 0x7fffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4087_8_st0 : St := ⟨0,0x861821861860,[p4087_8_w0,p4087_8_w1,p4087_8_w2,p4087_8_w3,p4087_8_w4,p4087_8_w5]⟩
def p4087_8_st1 : St := ⟨0,0x861861861861,[p4087_8_w0,p4087_8_w1,p4087_8_w2,p4087_8_w3,p4087_8_w4,p4087_8_w6]⟩
def p4087_8_st2 : St := ⟨0,0x8a1821862860,[p4087_8_w0,p4087_8_w1,p4087_8_w2,p4087_8_w3,p4087_8_w5,p4087_8_w6]⟩
def p4087_8_st3 : St := ⟨0,0x8a18218618a0,[p4087_8_w0,p4087_8_w1,p4087_8_w2,p4087_8_w4,p4087_8_w5,p4087_8_w6]⟩
def p4087_8_st4 : St := ⟨0,0x861821861860,[p4087_8_w0,p4087_8_w1,p4087_8_w2,p4087_8_w3,p4087_8_w4,p4087_8_w5,p4087_8_w6]⟩
def p4087_8_rl : List St := [p4087_8_st0,p4087_8_st1,p4087_8_st2,p4087_8_st3,p4087_8_st4]
lemma p4087_8_sub : (p4087_8_r).all (fun s => (p4087_8_rl).contains s) = true := by decide +kernel
lemma p4087_8_rt0 : ([p4087_8_st0]).all p4087_8_fr = true := by decide +kernel
lemma p4087_8_rt1 : ([p4087_8_st1]).all p4087_8_fr = true := by decide +kernel
lemma p4087_8_rt2 : ([p4087_8_st2]).all p4087_8_fr = true := by decide +kernel
lemma p4087_8_rt3 : ([p4087_8_st3]).all p4087_8_fr = true := by decide +kernel
lemma p4087_8_rt4 : ([p4087_8_st4]).all p4087_8_fr = true := by decide +kernel
lemma p4087_8 : SubRefute (pF 4087) 0x78079e780 9 13 := pS (pF 4087) p4087_8_s (bC p4087_7 (bC p4087_6 (bC p4087_5 (bC p4087_4 (bC p4087_3 (bC p4087_2 (bC p4087_1 (bC p4087_0 bN)))))))) (Or.inl (uFR rfl (mAT p4087_8_sub (aCS p4087_8_rt0 (aCS p4087_8_rt1 (aCS p4087_8_rt2 (aCS p4087_8_rt3 (aCS p4087_8_rt4 (aNL p4087_8_fr)))))))))
lemma closed_4087 : blockedPool (pF 4087) := bR (pF 4087) 0x78079e780 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4087_8
lemma p4079_0 : SubRefute (pF 4079) 0x3aeba 6 13 := tP (pF 4095) (pF 4079) 0x3aeba 6 6 (by decide +kernel) (by decide +kernel) p4095_120
lemma p4079_1 : SubRefute (pF 4079) 0x3a000eba 6 13 := tP (pF 4095) (pF 4079) 0x3a000eba 6 6 (by decide +kernel) (by decide +kernel) p4095_121
lemma p4079_2 : SubRefute (pF 4079) 0x3a03a03a 6 13 := tP (pF 4095) (pF 4079) 0x3a03a03a 6 6 (by decide +kernel) (by decide +kernel) p4095_122
lemma p4079_3 : SubRefute (pF 4079) 0x3a03ae80 6 13 := tP (pF 4095) (pF 4079) 0x3a03ae80 6 6 (by decide +kernel) (by decide +kernel) p4095_118
lemma p4079_4 : SubRefute (pF 4079) 0x1a01a69a 6 13 := tP (pF 4095) (pF 4079) 0x1a01a69a 6 6 (by decide +kernel) (by decide +kernel) p4095_19
lemma p4079_5 : SubRefute (pF 4079) 0x2a02aaaa 6 13 := tP (pF 4095) (pF 4079) 0x2a02aaaa 6 6 (by decide +kernel) (by decide +kernel) p4095_54
lemma p4079_6 : SubRefute (pF 4079) 0x38038e38 6 13 := tP (pF 4095) (pF 4079) 0x38038e38 6 6 (by decide +kernel) (by decide +kernel) p4095_111
lemma p4079_7_h : uNB 4079 0x32032cb2 0x30020090 0x2012c22 0x7ffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4079_7 : SubRefute (pF 4079) 0x32032cb2 7 13 := uN 4079 0x32032cb2 0x30020090 0x2012c22 0x7ffffffff 0x0 0x0 7 [] bN p4079_7_h
def p4079_8_w0 : W := ⟨0x3a,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1000000,0x0,0x1000000⟩
def p4079_8_w1 : W := ⟨0xe80,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x40000000,0x0,0x40000000⟩
def p4079_8_w2 : W := ⟨0x3a000,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0x1000000000,0x0,0x1000000000⟩
def p4079_8_w3 : W := ⟨0x2002082,0x7fc0000,0x28542a150a8542a1,0x5780000,0x28542a150d7942a1,0x40,0x0,0x40⟩
def p4079_8_w4 : W := ⟨0x8008208,0xff80001ff,0x4120904824120904,0x7d80000fb,0x41209047dc1208fb,0x1,0x0,0x1⟩
def p4079_8_w5 : W := ⟨0x10010410,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0x1000,0x0,0x1000⟩
def p4079_8_w6 : W := ⟨0x20020820,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0x40000,0x0,0x40000⟩
def p4079_8_iw : List W := [p4079_8_w0,p4079_8_w1,p4079_8_w2,p4079_8_w3,p4079_8_w4,p4079_8_w5,p4079_8_w6]
lemma p4079_8_s : cN (pF 4079) 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9 [(0x32032cb2,8),(0x38038e38,7),(0x2a02aaaa,7),(0x1a01a69a,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3a000eba,7),(0x3aeba,7)] p4079_8_iw = true := by decide +kernel
def p4079_8_r : List St := (((p4079_8_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩))
def p4079_8_fr : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4079_8_st0 : St := ⟨0,0x8a18618a1860,[p4079_8_w0,p4079_8_w1,p4079_8_w2,p4079_8_w3,p4079_8_w4,p4079_8_w5]⟩
def p4079_8_st1 : St := ⟨0,0x8a1861862860,[p4079_8_w0,p4079_8_w1,p4079_8_w2,p4079_8_w3,p4079_8_w4,p4079_8_w6]⟩
def p4079_8_st2 : St := ⟨0,0x8a1861861861,[p4079_8_w0,p4079_8_w1,p4079_8_w2,p4079_8_w3,p4079_8_w5,p4079_8_w6]⟩
def p4079_8_st3 : St := ⟨0,0x8a18618618a0,[p4079_8_w0,p4079_8_w1,p4079_8_w2,p4079_8_w4,p4079_8_w5,p4079_8_w6]⟩
def p4079_8_st4 : St := ⟨0,0x8a1861861860,[p4079_8_w0,p4079_8_w1,p4079_8_w2,p4079_8_w3,p4079_8_w4,p4079_8_w5,p4079_8_w6]⟩
def p4079_8_rl : List St := [p4079_8_st0,p4079_8_st1,p4079_8_st2,p4079_8_st3,p4079_8_st4]
lemma p4079_8_sub : (p4079_8_r).all (fun s => (p4079_8_rl).contains s) = true := by decide +kernel
lemma p4079_8_rt0 : ([p4079_8_st0]).all p4079_8_fr = true := by decide +kernel
lemma p4079_8_rt1 : ([p4079_8_st1]).all p4079_8_fr = true := by decide +kernel
lemma p4079_8_rt2 : ([p4079_8_st2]).all p4079_8_fr = true := by decide +kernel
lemma p4079_8_rt3 : ([p4079_8_st3]).all p4079_8_fr = true := by decide +kernel
lemma p4079_8_rt4 : ([p4079_8_st4]).all p4079_8_fr = true := by decide +kernel
lemma p4079_8 : SubRefute (pF 4079) 0x3a03aeba 9 13 := pS (pF 4079) p4079_8_s (bC p4079_7 (bC p4079_6 (bC p4079_5 (bC p4079_4 (bC p4079_3 (bC p4079_2 (bC p4079_1 (bC p4079_0 bN)))))))) (Or.inl (uFR rfl (mAT p4079_8_sub (aCS p4079_8_rt0 (aCS p4079_8_rt1 (aCS p4079_8_rt2 (aCS p4079_8_rt3 (aCS p4079_8_rt4 (aNL p4079_8_fr)))))))))
lemma closed_4079 : blockedPool (pF 4079) := bR (pF 4079) 0x3a03aeba 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4079_8
lemma p4063_0_h : uNB 4063 0xc80032032 0x80020010 0xc00012022 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4063_0 : SubRefute (pF 4063) 0xc80032032 5 13 := uN 4063 0xc80032032 0x80020010 0xc00012022 0x3ffff 0x0 0x0 5 [] bN p4063_0_h
lemma p4063_1_h : uNB 4063 0x68001a01a 0x80008018 0x600012002 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4063_1 : SubRefute (pF 4063) 0x68001a01a 6 13 := uN 4063 0x68001a01a 0x80008018 0x600012002 0xfffff 0x0 0x0 6 [] bN p4063_1_h
lemma p4063_2_h : uNB 4063 0xa8002a02a 0x80028008 0xa00002022 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4063_2 : SubRefute (pF 4063) 0xa8002a02a 6 13 := uN 4063 0xa8002a02a 0x80028008 0xa00002022 0xfffff 0x0 0x0 6 [] bN p4063_2_h
def p4063_3_w0 : W := ⟨0x3a,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0x0,0x0,0x0⟩
def p4063_3_w1 : W := ⟨0x3a000,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0x0,0x0,0x0⟩
def p4063_3_w2 : W := ⟨0x80002002,0x7f0000000,0x50a14285,0x7a0000000,0x7a0a14285,0x0,0x0,0x0⟩
def p4063_3_w3 : W := ⟨0x200008008,0x1fc07f,0x102040810,0x1bc06f,0x1021bc86f,0x1000,0x0,0x1000⟩
def p4063_3_w4 : W := ⟨0x400010010,0x3f80,0x2850a1428,0x2b80,0x2850a2ba8,0x1,0x0,0x1⟩
def p4063_3_w5 : W := ⟨0x800020020,0xfe00000,0x42850a142,0x7a00000,0x427b0a142,0x40,0x0,0x40⟩
def p4063_3_iw : List W := [p4063_3_w0,p4063_3_w1,p4063_3_w2,p4063_3_w3,p4063_3_w4,p4063_3_w5]
lemma p4063_3_s : cN (pF 4063) 0xe8003a03a 0x80028018 0xe00012022 0x7ffffffff 0x20820 0x22861 8 [(0xa8002a02a,7),(0x68001a01a,7),(0xc80032032,6)] p4063_3_iw = true := by decide +kernel
def p4063_3_r : List St := (((p4063_3_iw).sublists.filter (oR 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩))
def p4063_3_fr : St → Bool := fun s => !nF 0xe8003a03a 0x80028018 0xe00012022 0x7ffffffff 0x20820 8 13 s.ls s.pz s.ws
def p4063_3_st0 : St := ⟨0,0x21860,[p4063_3_w0,p4063_3_w1,p4063_3_w2,p4063_3_w3,p4063_3_w4]⟩
def p4063_3_st1 : St := ⟨0,0x21821,[p4063_3_w0,p4063_3_w1,p4063_3_w2,p4063_3_w3,p4063_3_w5]⟩
def p4063_3_st2 : St := ⟨0,0x22820,[p4063_3_w0,p4063_3_w1,p4063_3_w2,p4063_3_w4,p4063_3_w5]⟩
def p4063_3_st3 : St := ⟨0,0x21820,[p4063_3_w0,p4063_3_w1,p4063_3_w3,p4063_3_w4,p4063_3_w5]⟩
def p4063_3_st4 : St := ⟨0,0x21820,[p4063_3_w0,p4063_3_w1,p4063_3_w2,p4063_3_w3,p4063_3_w4,p4063_3_w5]⟩
def p4063_3_rl : List St := [p4063_3_st0,p4063_3_st1,p4063_3_st2,p4063_3_st3,p4063_3_st4]
lemma p4063_3_sub : (p4063_3_r).all (fun s => (p4063_3_rl).contains s) = true := by decide +kernel
lemma p4063_3_rt0 : ([p4063_3_st0]).all p4063_3_fr = true := by decide +kernel
lemma p4063_3_rt1 : ([p4063_3_st1]).all p4063_3_fr = true := by decide +kernel
lemma p4063_3_rt2 : ([p4063_3_st2]).all p4063_3_fr = true := by decide +kernel
lemma p4063_3_rt3 : ([p4063_3_st3]).all p4063_3_fr = true := by decide +kernel
lemma p4063_3_rt4 : ([p4063_3_st4]).all p4063_3_fr = true := by decide +kernel
lemma p4063_3 : SubRefute (pF 4063) 0xe8003a03a 8 13 := pS (pF 4063) p4063_3_s (bC p4063_2 (bC p4063_1 (bC p4063_0 bN))) (Or.inl (uFR rfl (mAT p4063_3_sub (aCS p4063_3_rt0 (aCS p4063_3_rt1 (aCS p4063_3_rt2 (aCS p4063_3_rt3 (aCS p4063_3_rt4 (aNL p4063_3_fr)))))))))
lemma closed_4063 : blockedPool (pF 4063) := bR (pF 4063) 0xe8003a03a 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4063_3
lemma p4031_0_h : uNB 4031 0xcc0cf3 0x4400d1 0x880c22 0xfffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_0 : SubRefute (pF 4031) 0xcc0cf3 5 13 := uN 4031 0xcc0cf3 0x4400d1 0x880c22 0xfffffffff 0x0 0x0 5 [] bN p4031_0_h
lemma p4031_1_h : uNB 4031 0xcf3033 0x461011 0x892022 0xfffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_1 : SubRefute (pF 4031) 0xcf3033 5 13 := uN 4031 0xcf3033 0x461011 0x892022 0xfffffffff 0x0 0x0 5 [] bN p4031_1_h
lemma p4031_2_h : uNB 4031 0x4d34d3 0x4410d1 0x92402 0x7ffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_2 : SubRefute (pF 4031) 0x4d34d3 5 13 := uN 4031 0x4d34d3 0x4410d1 0x92402 0x7ffffffff 0x0 0x0 5 [] bN p4031_2_h
lemma p4031_3_h : uNB 4031 0xc71c71 0x461051 0x810c20 0x7ffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_3 : SubRefute (pF 4031) 0xc71c71 5 13 := uN 4031 0xc71c71 0x461051 0x810c20 0x7ffffffff 0x0 0x0 5 [] bN p4031_3_h
lemma p4031_4_h : uNB 4031 0xcb2cb2 0x420090 0x892c22 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_4 : SubRefute (pF 4031) 0xcb2cb2 5 13 := uN 4031 0xcb2cb2 0x420090 0x892c22 0xffffffff 0x0 0x0 5 [] bN p4031_4_h
lemma p4031_5_h : uNB 4031 0x33cf3 0x210d1 0x12c22 0xfffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4031_5 : SubRefute (pF 4031) 0x33cf3 7 13 := uN 4031 0x33cf3 0x210d1 0x12c22 0xfffffffff 0x0 0x0 7 [] bN p4031_5_h
lemma p4031_6_h : uNB 4031 0xcf3cc0 0x4610c0 0x892c00 0xfffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4031_6 : SubRefute (pF 4031) 0xcf3cc0 7 13 := uN 4031 0xcf3cc0 0x4610c0 0x892c00 0xfffffffff 0x0 0x0 7 [] bN p4031_6_h
lemma p4031_7_h : uNB 4031 0xcf3cf3 0x4610d1 0x892c22 0xffffffffffffffff 0x20820820820 0x228a28a2820 8 [(0xcf3cc0,8),(0x33cf3,8),(0xcb2cb2,6),(0xc71c71,6),(0x4d34d3,6),(0xcf3033,6),(0xcc0cf3,6)] = true := by decide +kernel
lemma p4031_7 : SubRefute (pF 4031) 0xcf3cf3 8 13 := uN 4031 0xcf3cf3 0x4610d1 0x892c22 0xffffffffffffffff 0x20820820820 0x228a28a2820 8 [(0xcf3cc0,8),(0x33cf3,8),(0xcb2cb2,6),(0xc71c71,6),(0x4d34d3,6),(0xcf3033,6),(0xcc0cf3,6)] (bC p4031_6 (bC p4031_5 (bC p4031_4 (bC p4031_3 (bC p4031_2 (bC p4031_1 (bC p4031_0 bN))))))) p4031_7_h
lemma p4031_8_h : uNB 4031 0xe40e79 0x440059 0xa00e20 0xfffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_8 : SubRefute (pF 4031) 0xe40e79 5 13 := uN 4031 0xe40e79 0x440059 0xa00e20 0xfffffffff 0x0 0x0 5 [] bN p4031_8_h
lemma p4031_9_h : uNB 4031 0xe38038 0x428018 0xa10020 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_9 : SubRefute (pF 4031) 0xe38038 5 13 := uN 4031 0xe38038 0x428018 0xa10020 0xfffff 0x0 0x0 5 [] bN p4031_9_h
lemma p4031_10_h : uNB 4031 0xe79e40 0x469040 0xa10e00 0xfffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_10 : SubRefute (pF 4031) 0xe79e40 5 13 := uN 4031 0xe79e40 0x469040 0xa10e00 0xfffffffff 0x0 0x0 5 [] bN p4031_10_h
lemma p4031_11_h : uNB 4031 0x659659 0x449059 0x210600 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_11 : SubRefute (pF 4031) 0x659659 5 13 := uN 4031 0x659659 0x449059 0x210600 0xffffffff 0x0 0x0 5 [] bN p4031_11_h
lemma p4031_12_h : uNB 4031 0x39e79 0x29059 0x10e20 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_12 : SubRefute (pF 4031) 0x39e79 6 13 := uN 4031 0x39e79 0x29059 0x10e20 0x7ffffffff 0x0 0x0 6 [] bN p4031_12_h
lemma p4031_13_h : uNB 4031 0xe79039 0x469019 0xa10020 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_13 : SubRefute (pF 4031) 0xe79039 6 13 := uN 4031 0xe79039 0x469019 0xa10020 0xffffffff 0x0 0x0 6 [] bN p4031_13_h
lemma p4031_14_h : uNB 4031 0xe38e38 0x428018 0xa10e20 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_14 : SubRefute (pF 4031) 0xe38e38 6 13 := uN 4031 0xe38e38 0x428018 0xa10e20 0x7ffffffff 0x0 0x0 6 [] bN p4031_14_h
def p4031_15_w0 : W := ⟨0x39,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x40000000,0x0,0x40000000⟩
def p4031_15_w1 : W := ⟨0xe40,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,0x1000000040,0x0,0x1000000040⟩
def p4031_15_w2 : W := ⟨0x39000,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,0x40000000000,0x0,0x40000000000⟩
def p4031_15_w3 : W := ⟨0xe40000,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x1000,0x0,0x1000⟩
def p4031_15_w4 : W := ⟨0x208208,0x3f800003f80,0x2244891224489122,0x2e800002e80,0x22448aea2448aea2,0x40000,0x0,0x40000⟩
def p4031_15_w5 : W := ⟨0x410410,0x7f000000001fc000,0x142850a142850a14,0x6b000000001ac000,0x6b2850a1429aca14,0x0,0x0,0x0⟩
def p4031_15_w6 : W := ⟨0x820820,0x1fc0000000000,0x4993264c993264c9,0xd80000000000,0x4992da4c993264c9,0x1000000,0x0,0x1000000⟩
def p4031_15_iw : List W := [p4031_15_w0,p4031_15_w1,p4031_15_w2,p4031_15_w3,p4031_15_w4,p4031_15_w5,p4031_15_w6]
lemma p4031_15_s : cN (pF 4031) 0xe79e79 0x469059 0xa10e20 0x7fffffffffffffff 0x820820820820 0x8a28a28a1861 8 [(0xe38e38,7),(0xe79039,7),(0x39e79,7),(0xc71c71,6),(0x659659,6),(0xe79e40,6),(0xe38038,6),(0xe40e79,6)] p4031_15_iw = true := by decide +kernel
def p4031_15_r : List St := (((p4031_15_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a1861 8)).map (fun l => ⟨0, Nat.sub 0x8a28a28a1861 (sumC l), l⟩))
def p4031_15_fr : St → Bool := fun s => !nF 0xe79e79 0x469059 0xa10e20 0x7fffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p4031_15_st0 : St := ⟨0,0x861861861821,[p4031_15_w0,p4031_15_w1,p4031_15_w2,p4031_15_w4,p4031_15_w5,p4031_15_w6]⟩
def p4031_15_st1 : St := ⟨0,0x8a1861860821,[p4031_15_w0,p4031_15_w1,p4031_15_w3,p4031_15_w4,p4031_15_w5,p4031_15_w6]⟩
def p4031_15_st2 : St := ⟨0,0x862861860861,[p4031_15_w0,p4031_15_w2,p4031_15_w3,p4031_15_w4,p4031_15_w5,p4031_15_w6]⟩
def p4031_15_st3 : St := ⟨0,0x8618a1860821,[p4031_15_w1,p4031_15_w2,p4031_15_w3,p4031_15_w4,p4031_15_w5,p4031_15_w6]⟩
def p4031_15_st4 : St := ⟨0,0x861861860821,[p4031_15_w0,p4031_15_w1,p4031_15_w2,p4031_15_w3,p4031_15_w4,p4031_15_w5,p4031_15_w6]⟩
def p4031_15_rl : List St := [p4031_15_st0,p4031_15_st1,p4031_15_st2,p4031_15_st3,p4031_15_st4]
lemma p4031_15_sub : (p4031_15_r).all (fun s => (p4031_15_rl).contains s) = true := by decide +kernel
lemma p4031_15_rt0 : ([p4031_15_st0]).all p4031_15_fr = true := by decide +kernel
lemma p4031_15_rt1 : ([p4031_15_st1]).all p4031_15_fr = true := by decide +kernel
lemma p4031_15_rt2 : ([p4031_15_st2]).all p4031_15_fr = true := by decide +kernel
lemma p4031_15_rt3 : ([p4031_15_st3]).all p4031_15_fr = true := by decide +kernel
lemma p4031_15_rt4 : ([p4031_15_st4]).all p4031_15_fr = true := by decide +kernel
lemma p4031_15 : SubRefute (pF 4031) 0xe79e79 8 13 := pS (pF 4031) p4031_15_s (bC p4031_14 (bC p4031_13 (bC p4031_12 (bC p4031_3 (bC p4031_11 (bC p4031_10 (bC p4031_9 (bC p4031_8 bN)))))))) (Or.inl (uFR rfl (mAT p4031_15_sub (aCS p4031_15_rt0 (aCS p4031_15_rt1 (aCS p4031_15_rt2 (aCS p4031_15_rt3 (aCS p4031_15_rt4 (aNL p4031_15_fr)))))))))
lemma p4031_16_h : uNB 4031 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_16 : SubRefute (pF 4031) 0x1a69a 5 13 := uN 4031 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 5 [] bN p4031_16_h
lemma p4031_17_h : uNB 4031 0x2aaaa 0x28088 0x2a22 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_17 : SubRefute (pF 4031) 0x2aaaa 5 13 := uN 4031 0x2aaaa 0x28088 0x2a22 0xfffff 0x0 0x0 5 [] bN p4031_17_h
lemma p4031_18_h : uNB 4031 0x1b6db 0x90d9 0x12602 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_18 : SubRefute (pF 4031) 0x1b6db 6 13 := uN 4031 0x1b6db 0x90d9 0x12602 0x7ffffffff 0x0 0x0 6 [] bN p4031_18_h
lemma p4031_19_h : uNB 4031 0x2baeb 0x290c9 0x2a22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_19 : SubRefute (pF 4031) 0x2baeb 6 13 := uN 4031 0x2baeb 0x290c9 0x2a22 0x7ffffffff 0x0 0x0 6 [] bN p4031_19_h
lemma p4031_20 : SubRefute (pF 4031) 0x3aeba 6 13 := tP (pF 4095) (pF 4031) 0x3aeba 6 6 (by decide +kernel) (by decide +kernel) p4095_120
lemma p4031_21_h : uNB 4031 0x3befb 0x290d9 0x12e22 0xffffffffffffff 0x20820820820 0x228a1861860 8 [(0x33cf3,8),(0x3aeba,7),(0x39e79,7),(0x2baeb,7),(0x1b6db,7),(0x2aaaa,6),(0x1a69a,6)] = true := by decide +kernel
lemma p4031_21 : SubRefute (pF 4031) 0x3befb 8 13 := uN 4031 0x3befb 0x290d9 0x12e22 0xffffffffffffff 0x20820820820 0x228a1861860 8 [(0x33cf3,8),(0x3aeba,7),(0x39e79,7),(0x2baeb,7),(0x1b6db,7),(0x2aaaa,6),(0x1a69a,6)] (bC p4031_5 (bC p4031_20 (bC p4031_12 (bC p4031_19 (bC p4031_18 (bC p4031_17 (bC p4031_16 bN))))))) p4031_21_h
lemma p4031_22_h : uNB 4031 0x68069a 0x400098 0x280602 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_22 : SubRefute (pF 4031) 0x68069a 5 13 := uN 4031 0x68069a 0x400098 0x280602 0xfffff 0x0 0x0 5 [] bN p4031_22_h
lemma p4031_23_h : uNB 4031 0xe80eba 0x400098 0xa80e22 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_23 : SubRefute (pF 4031) 0xe80eba 5 13 := uN 4031 0xe80eba 0x400098 0xa80e22 0xffffffff 0x0 0x0 5 [] bN p4031_23_h
lemma p4031_24_h : uNB 4031 0x6c06db 0x4400d9 0x280602 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_24 : SubRefute (pF 4031) 0x6c06db 6 13 := uN 4031 0x6c06db 0x4400d9 0x280602 0x7ffffffff 0x0 0x0 6 [] bN p4031_24_h
lemma p4031_25_h : uNB 4031 0xac0aeb 0x400c9 0xa80a22 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_25 : SubRefute (pF 4031) 0xac0aeb 6 13 := uN 4031 0xac0aeb 0x400c9 0xa80a22 0x7ffffffff 0x0 0x0 6 [] bN p4031_25_h
lemma p4031_26_h : uNB 4031 0xec0efb 0x4400d9 0xa80e22 0xffffffffffffff 0x820820820 0x8a28a2861 8 [(0xac0aeb,7),(0x6c06db,7),(0xe80eba,6),(0xe40e79,6),(0xcc0cf3,6),(0x68069a,6)] = true := by decide +kernel
lemma p4031_26 : SubRefute (pF 4031) 0xec0efb 8 13 := uN 4031 0xec0efb 0x4400d9 0xa80e22 0xffffffffffffff 0x820820820 0x8a28a2861 8 [(0xac0aeb,7),(0x6c06db,7),(0xe80eba,6),(0xe40e79,6),(0xcc0cf3,6),(0x68069a,6)] (bC p4031_25 (bC p4031_24 (bC p4031_23 (bC p4031_8 (bC p4031_0 (bC p4031_22 bN)))))) p4031_26_h
lemma p4031_27_h : uNB 4031 0xaebac0 0x690c0 0xa82a00 0xfffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_27 : SubRefute (pF 4031) 0xaebac0 5 13 := uN 4031 0xaebac0 0x690c0 0xa82a00 0xfffffffff 0x0 0x0 5 [] bN p4031_27_h
lemma p4031_28_h : uNB 4031 0xebae80 0x428080 0xa92e00 0xffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_28 : SubRefute (pF 4031) 0xebae80 5 13 := uN 4031 0xebae80 0x428080 0xa92e00 0xffffffff 0x0 0x0 5 [] bN p4031_28_h
lemma p4031_29_h : uNB 4031 0x6db6c0 0x4490c0 0x292600 0xfffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p4031_29 : SubRefute (pF 4031) 0x6db6c0 7 13 := uN 4031 0x6db6c0 0x4490c0 0x292600 0xfffffffff 0x0 0x0 7 [] bN p4031_29_h
lemma p4031_30_h : uNB 4031 0xefbec0 0x4690c0 0xa92e00 0xffffffffffffff 0x20820820 0x228a2820 8 [(0xcf3cc0,8),(0x6db6c0,8),(0xebae80,6),(0xe79e40,6),(0xaebac0,6)] = true := by decide +kernel
lemma p4031_30 : SubRefute (pF 4031) 0xefbec0 8 13 := uN 4031 0xefbec0 0x4690c0 0xa92e00 0xffffffffffffff 0x20820820 0x228a2820 8 [(0xcf3cc0,8),(0x6db6c0,8),(0xebae80,6),(0xe79e40,6),(0xaebac0,6)] (bC p4031_6 (bC p4031_29 (bC p4031_28 (bC p4031_10 (bC p4031_27 bN))))) p4031_30_h
lemma p4031_31_h : uNB 4031 0x2cb2cb 0x490c9 0x282202 0x7ffffffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4031_31 : SubRefute (pF 4031) 0x2cb2cb 5 13 := uN 4031 0x2cb2cb 0x490c9 0x282202 0x7ffffffff 0x0 0x0 5 [] bN p4031_31_h
lemma p4031_32_h : uNB 4031 0x69a69a 0x408098 0x292602 0x7ffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p4031_32 : SubRefute (pF 4031) 0x69a69a 6 13 := uN 4031 0x69a69a 0x408098 0x292602 0x7ffffffff 0x0 0x0 6 [] bN p4031_32_h
lemma p4031_33_h : uNB 4031 0x6db6db 0x4490d9 0x292602 0x7fffffffffffffff 0x820820820820 0x8a28a2861860 8 [(0x6db6c0,8),(0x69a69a,7),(0x6c06db,7),(0x1b6db,7),(0x659659,6),(0x4d34d3,6),(0x2cb2cb,6),(0x68069a,6)] = true := by decide +kernel
lemma p4031_33 : SubRefute (pF 4031) 0x6db6db 8 13 := uN 4031 0x6db6db 0x4490d9 0x292602 0x7fffffffffffffff 0x820820820820 0x8a28a2861860 8 [(0x6db6c0,8),(0x69a69a,7),(0x6c06db,7),(0x1b6db,7),(0x659659,6),(0x4d34d3,6),(0x2cb2cb,6),(0x68069a,6)] (bC p4031_29 (bC p4031_32 (bC p4031_24 (bC p4031_18 (bC p4031_11 (bC p4031_2 (bC p4031_31 (bC p4031_22 bN)))))))) p4031_33_h
lemma p4031_34 : SubRefute (pF 4031) 0xcf3cf3 8 13 := tP (pF 4031) (pF 4031) 0xcf3cf3 8 8 (by decide +kernel) (by decide +kernel) p4031_7
lemma p4031_35 : SubRefute (pF 4031) 0xe79e79 8 13 := tP (pF 4031) (pF 4031) 0xe79e79 8 8 (by decide +kernel) (by decide +kernel) p4031_15
def p4031_36_w0 : W := ⟨0x3b,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,0x40000,0x0,0x40000⟩
def p4031_36_w1 : W := ⟨0xec0,0x3ffffc0000000,0x701c0701c0701c0701c0701c,0x3e3f8c0000000,0x701c0701c073e3f8c1c0701c,0x0,0x0,0x0⟩
def p4031_36_w2 : W := ⟨0x3b000,0xfffffffc000000000000,0x1806018060180601806018060,0xe7f9fe7c000000000000,0x18060e7f9fe7c601806018060,0x1000000,0x0,0x1000000⟩
def p4031_36_w3 : W := ⟨0xec0000,0xfffff00000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc7f00000000000000000000,0x1fc7fe0380e0380e0380e0380,0x40000000,0x0,0x40000000⟩
def p4031_36_w4 : W := ⟨0x82082,0x3ff0000000000,0x284a1284a1284a1284a1284a1,0x35e0000000000,0x284a1284a12875e284a1284a1,0x1000000001,0x0,0x1000000001⟩
def p4031_36_w5 : W := ⟨0x208208,0x3ff0000000000ffc00,0x4110441104411044110441104,0x2fb0000000000bec00,0x41104412fb4110441104bed04,0x40000000040,0x0,0x40000000040⟩
def p4031_36_w6 : W := ⟨0x410410,0xffc000000000000003ff00000,0x1204812048120481204812048,0xedc000000000000003b700000,0xedc481204812048123b712048,0x0,0x0,0x0⟩
def p4031_36_w7 : W := ⟨0x820820,0xffc00000000000000000,0x84a1284a1284a1284a1284a12,0x7b400000000000000000,0x84a127b61284a1284a1284a12,0x1000,0x0,0x1000⟩
def p4031_36_iw : List W := [p4031_36_w0,p4031_36_w1,p4031_36_w2,p4031_36_w3,p4031_36_w4,p4031_36_w5,p4031_36_w6,p4031_36_w7]
lemma p4031_36_s : cN (pF 4031) 0xefbefb 0x4690d9 0xa92e22 0xfffffffffffffffffffffffff 0x820820820820 0x861861861861 10 [(0xe79e79,9),(0xcf3cf3,9),(0x6db6db,9),(0xefbec0,9),(0xec0efb,9),(0x3befb,9),(0xe79e79,9),(0xcf3cf3,9)] p4031_36_iw = true := by decide +kernel
def p4031_36_r : List St := (((p4031_36_iw).sublists.filter (oR 0xfffffffffffffffffffffffff 0x820820820820 0x861861861861 10)).map (fun l => ⟨0, Nat.sub 0x861861861861 (sumC l), l⟩))
def p4031_36_fr : St → Bool := fun s => !nF 0xefbefb 0x4690d9 0xa92e22 0xfffffffffffffffffffffffff 0x820820820820 10 13 s.ls s.pz s.ws
def p4031_36_st0 : St := ⟨0,0x820860820820,[p4031_36_w0,p4031_36_w1,p4031_36_w2,p4031_36_w4,p4031_36_w5,p4031_36_w6,p4031_36_w7]⟩
def p4031_36_st1 : St := ⟨0,0x820821820820,[p4031_36_w0,p4031_36_w1,p4031_36_w3,p4031_36_w4,p4031_36_w5,p4031_36_w6,p4031_36_w7]⟩
def p4031_36_st2 : St := ⟨0,0x820820820820,[p4031_36_w0,p4031_36_w2,p4031_36_w3,p4031_36_w4,p4031_36_w5,p4031_36_w6,p4031_36_w7]⟩
def p4031_36_st3 : St := ⟨0,0x820820860820,[p4031_36_w1,p4031_36_w2,p4031_36_w3,p4031_36_w4,p4031_36_w5,p4031_36_w6,p4031_36_w7]⟩
def p4031_36_st4 : St := ⟨0,0x820820820820,[p4031_36_w0,p4031_36_w1,p4031_36_w2,p4031_36_w3,p4031_36_w4,p4031_36_w5,p4031_36_w6,p4031_36_w7]⟩
def p4031_36_rl : List St := [p4031_36_st0,p4031_36_st1,p4031_36_st2,p4031_36_st3,p4031_36_st4]
lemma p4031_36_sub : (p4031_36_r).all (fun s => (p4031_36_rl).contains s) = true := by decide +kernel
def p4031_36_fb : St → Bool := fun s => !nF 0xefbefb 0x4690d9 0xa92e22 0xfffffffffffffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p4031_36_fu : St → Bool := fun s => !nF 0xefbefb 0x4690d9 0xa92e22 0xfffffffffffffffffffffffff 0x820820820820 9 12 s.ls s.pz s.ws
lemma p4031_36_rt0 : ([p4031_36_st0]).all p4031_36_fr = true := by decide +kernel
lemma p4031_36_rt1 : ([p4031_36_st1]).all p4031_36_fr = true := by decide +kernel
lemma p4031_36_rt2 : ([p4031_36_st2]).all p4031_36_fr = true := by decide +kernel
lemma p4031_36_rt3 : ([p4031_36_st3]).all p4031_36_fr = true := by decide +kernel
lemma p4031_36_rg4 : ([p4031_36_st4]).all (fun s => !isGoalW 0x4690d9 s.ws) = true := by decide +kernel
def p4031_36_lb4 : List St := ([p4031_36_st4]).flatMap (kidsLB 0xefbefb 0xfffffffffffffffffffffffff 0x820820820820 9)
def p4031_36_lu4 : List St := ([p4031_36_st4]).flatMap (kidsLU 0xefbefb 0xfffffffffffffffffffffffff 0x820820820820 9)
lemma p4031_36_b4_0 : (p4031_36_lb4).all p4031_36_fb = true := by decide +kernel
lemma p4031_36_u4_0 : (p4031_36_lu4).all p4031_36_fu = true := by decide +kernel
lemma p4031_36_rt4 : ([p4031_36_st4]).all p4031_36_fr = true := eR2 0xefbefb 0x4690d9 0xa92e22 0xfffffffffffffffffffffffff 0x820820820820 7 9 10 13 12 p4031_36_fr p4031_36_fb p4031_36_fu [p4031_36_st4] p4031_36_lb4 p4031_36_lu4 rfl rfl rfl rfl rfl rfl rfl rfl rfl p4031_36_rg4 p4031_36_b4_0 p4031_36_u4_0
lemma p4031_36 : SubRefute (pF 4031) 0xefbefb 10 13 := pS (pF 4031) p4031_36_s (bC p4031_35 (bC p4031_34 (bC p4031_33 (bC p4031_30 (bC p4031_26 (bC p4031_21 (bC p4031_15 (bC p4031_7 bN)))))))) (Or.inl (uFR rfl (mAT p4031_36_sub (aCS p4031_36_rt0 (aCS p4031_36_rt1 (aCS p4031_36_rt2 (aCS p4031_36_rt3 (aCS p4031_36_rt4 (aNL p4031_36_fr)))))))))
lemma closed_4031 : blockedPool (pF 4031) := bR (pF 4031) 0xefbefb 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4031_36
lemma p3967_0_h : uNB 3967 0xeba 0x98 0xe22 0x7fff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3967_0 : SubRefute (pF 3967) 0xeba 5 13 := uN 3967 0xeba 0x98 0xe22 0x7fff 0x0 0x0 5 [] bN p3967_0_h
lemma p3967_1_h : uNB 3967 0x3ae80 0x28080 0x12e00 0x7fff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3967_1 : SubRefute (pF 3967) 0x3ae80 5 13 := uN 3967 0x3ae80 0x28080 0x12e00 0x7fff 0x0 0x0 5 [] bN p3967_1_h
lemma p3967_2_h : uNB 3967 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3967_2 : SubRefute (pF 3967) 0x32cb2 5 13 := uN 3967 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] bN p3967_2_h
lemma p3967_3_h : uNB 3967 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3967_3 : SubRefute (pF 3967) 0x1a69a 6 13 := uN 3967 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 6 [] bN p3967_3_h
lemma p3967_4_h : uNB 3967 0x2aaaa 0x28088 0x2a22 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3967_4 : SubRefute (pF 3967) 0x2aaaa 6 13 := uN 3967 0x2aaaa 0x28088 0x2a22 0xfffff 0x0 0x0 6 [] bN p3967_4_h
lemma p3967_5_h : uNB 3967 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x20820820 0x228a2861 8 [(0x2aaaa,7),(0x1a69a,7),(0x32cb2,6),(0x3ae80,6),(0xeba,6)] = true := by decide +kernel
lemma p3967_5 : SubRefute (pF 3967) 0x3aeba 8 13 := uN 3967 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x20820820 0x228a2861 8 [(0x2aaaa,7),(0x1a69a,7),(0x32cb2,6),(0x3ae80,6),(0xeba,6)] (bC p3967_4 (bC p3967_3 (bC p3967_2 (bC p3967_1 (bC p3967_0 bN))))) p3967_5_h
lemma closed_3967 : blockedPool (pF 3967) := bR (pF 3967) 0x3aeba 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3967_5
lemma p3839_0_h : uNB 3839 0xf3c 0x118 0xe24 0x7fff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3839_0 : SubRefute (pF 3839) 0xf3c 5 13 := uN 3839 0xf3c 0x118 0xe24 0x7fff 0x0 0x0 5 [] bN p3839_0_h
lemma p3839_1_h : uNB 3839 0x3cf00 0x28100 0x14e00 0x7fff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3839_1 : SubRefute (pF 3839) 0x3cf00 5 13 := uN 3839 0x3cf00 0x28100 0x14e00 0x7fff 0x0 0x0 5 [] bN p3839_1_h
lemma p3839_2_h : uNB 3839 0x34d34 0x20110 0x14c24 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3839_2 : SubRefute (pF 3839) 0x34d34 5 13 := uN 3839 0x34d34 0x20110 0x14c24 0x3ffff 0x0 0x0 5 [] bN p3839_2_h
lemma p3839_3_h : uNB 3839 0x1c71c 0x8118 0x14604 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3839_3 : SubRefute (pF 3839) 0x1c71c 6 13 := uN 3839 0x1c71c 0x8118 0x14604 0xfffff 0x0 0x0 6 [] bN p3839_3_h
lemma p3839_4_h : uNB 3839 0x2cb2c 0x28108 0x4a24 0xfffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3839_4 : SubRefute (pF 3839) 0x2cb2c 6 13 := uN 3839 0x2cb2c 0x28108 0x4a24 0xfffff 0x0 0x0 6 [] bN p3839_4_h
lemma p3839_5_h : uNB 3839 0x3cf3c 0x28118 0x14e24 0x7ffffffff 0x20820820 0x228a2861 8 [(0x2cb2c,7),(0x1c71c,7),(0x34d34,6),(0x3cf00,6),(0xf3c,6)] = true := by decide +kernel
lemma p3839_5 : SubRefute (pF 3839) 0x3cf3c 8 13 := uN 3839 0x3cf3c 0x28118 0x14e24 0x7ffffffff 0x20820820 0x228a2861 8 [(0x2cb2c,7),(0x1c71c,7),(0x34d34,6),(0x3cf00,6),(0xf3c,6)] (bC p3839_4 (bC p3839_3 (bC p3839_2 (bC p3839_1 (bC p3839_0 bN))))) p3839_5_h
lemma closed_3839 : blockedPool (pF 3839) := bR (pF 3839) 0x3cf3c 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3839_5
lemma p3583_0 : SubRefute (pF 3583) 0x3a000eba 6 13 := tP (pF 4095) (pF 3583) 0x3a000eba 6 6 (by decide +kernel) (by decide +kernel) p4095_121
lemma p3583_1 : SubRefute (pF 3583) 0x3a03a03a 6 13 := tP (pF 4095) (pF 3583) 0x3a03a03a 6 6 (by decide +kernel) (by decide +kernel) p4095_122
lemma p3583_2 : SubRefute (pF 3583) 0x3a03ae80 6 13 := tP (pF 4095) (pF 3583) 0x3a03ae80 6 6 (by decide +kernel) (by decide +kernel) p4095_118
lemma p3583_3 : SubRefute (pF 3583) 0x1a01a69a 6 13 := tP (pF 4095) (pF 3583) 0x1a01a69a 6 6 (by decide +kernel) (by decide +kernel) p4095_19
lemma p3583_4 : SubRefute (pF 3583) 0x2a02aaaa 6 13 := tP (pF 4095) (pF 3583) 0x2a02aaaa 6 6 (by decide +kernel) (by decide +kernel) p4095_54
lemma p3583_5 : SubRefute (pF 3583) 0x32032cb2 6 13 := tP (pF 4095) (pF 3583) 0x32032cb2 6 6 (by decide +kernel) (by decide +kernel) p4095_85
lemma p3583_6 : SubRefute (pF 3583) 0x38038e38 6 13 := tP (pF 4095) (pF 3583) 0x38038e38 6 6 (by decide +kernel) (by decide +kernel) p4095_111
lemma p3583_7_h : uNB 3583 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3583_7 : SubRefute (pF 3583) 0x3aeba 7 13 := uN 3583 0x3aeba 0x28098 0x12e22 0x7ffffffff 0x0 0x0 7 [] bN p3583_7_h
def p3583_8_w0 : W := ⟨0x3a,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x40000000,0x0,0x40000000⟩
def p3583_8_w1 : W := ⟨0xe80,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x1000000000,0x0,0x1000000000⟩
def p3583_8_w2 : W := ⟨0x3a000,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0x40000000000,0x0,0x40000000000⟩
def p3583_8_w3 : W := ⟨0x3a000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x1,0x0,0x1⟩
def p3583_8_w4 : W := ⟨0x2002082,0x7fc0000,0x28542a150a8542a1,0x5780000,0x28542a150d7942a1,0x40,0x0,0x40⟩
def p3583_8_w5 : W := ⟨0x10010410,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0x40000,0x0,0x40000⟩
def p3583_8_w6 : W := ⟨0x20020820,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0x1000000,0x0,0x1000000⟩
def p3583_8_iw : List W := [p3583_8_w0,p3583_8_w1,p3583_8_w2,p3583_8_w3,p3583_8_w4,p3583_8_w5,p3583_8_w6]
lemma p3583_8_s : cN (pF 3583) 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9 [(0x3aeba,8),(0x38038e38,7),(0x32032cb2,7),(0x2a02aaaa,7),(0x1a01a69a,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3a000eba,7)] p3583_8_iw = true := by decide +kernel
def p3583_8_r : List St := (((p3583_8_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩))
def p3583_8_fr : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p3583_8_st0 : St := ⟨0,0x861861862861,[p3583_8_w0,p3583_8_w1,p3583_8_w2,p3583_8_w4,p3583_8_w5,p3583_8_w6]⟩
def p3583_8_st1 : St := ⟨0,0x8a1861862860,[p3583_8_w0,p3583_8_w1,p3583_8_w3,p3583_8_w4,p3583_8_w5,p3583_8_w6]⟩
def p3583_8_st2 : St := ⟨0,0x862861862860,[p3583_8_w0,p3583_8_w2,p3583_8_w3,p3583_8_w4,p3583_8_w5,p3583_8_w6]⟩
def p3583_8_st3 : St := ⟨0,0x8618a1862860,[p3583_8_w1,p3583_8_w2,p3583_8_w3,p3583_8_w4,p3583_8_w5,p3583_8_w6]⟩
def p3583_8_st4 : St := ⟨0,0x861861862860,[p3583_8_w0,p3583_8_w1,p3583_8_w2,p3583_8_w3,p3583_8_w4,p3583_8_w5,p3583_8_w6]⟩
def p3583_8_rl : List St := [p3583_8_st0,p3583_8_st1,p3583_8_st2,p3583_8_st3,p3583_8_st4]
lemma p3583_8_sub : (p3583_8_r).all (fun s => (p3583_8_rl).contains s) = true := by decide +kernel
lemma p3583_8_rt0 : ([p3583_8_st0]).all p3583_8_fr = true := by decide +kernel
lemma p3583_8_rt1 : ([p3583_8_st1]).all p3583_8_fr = true := by decide +kernel
lemma p3583_8_rt2 : ([p3583_8_st2]).all p3583_8_fr = true := by decide +kernel
lemma p3583_8_rt3 : ([p3583_8_st3]).all p3583_8_fr = true := by decide +kernel
lemma p3583_8_rt4 : ([p3583_8_st4]).all p3583_8_fr = true := by decide +kernel
lemma p3583_8 : SubRefute (pF 3583) 0x3a03aeba 9 13 := pS (pF 3583) p3583_8_s (bC p3583_7 (bC p3583_6 (bC p3583_5 (bC p3583_4 (bC p3583_3 (bC p3583_2 (bC p3583_1 (bC p3583_0 bN)))))))) (Or.inl (uFR rfl (mAT p3583_8_sub (aCS p3583_8_rt0 (aCS p3583_8_rt1 (aCS p3583_8_rt2 (aCS p3583_8_rt3 (aCS p3583_8_rt4 (aNL p3583_8_fr)))))))))
lemma closed_3583 : blockedPool (pF 3583) := bR (pF 3583) 0x3a03aeba 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3583_8
lemma p3071_0 : SubRefute (pF 3071) 0x3aeba 6 13 := tP (pF 4095) (pF 3071) 0x3aeba 6 6 (by decide +kernel) (by decide +kernel) p4095_120
lemma p3071_1 : SubRefute (pF 3071) 0x3a03a03a 6 13 := tP (pF 4095) (pF 3071) 0x3a03a03a 6 6 (by decide +kernel) (by decide +kernel) p4095_122
lemma p3071_2 : SubRefute (pF 3071) 0x3a03ae80 6 13 := tP (pF 4095) (pF 3071) 0x3a03ae80 6 6 (by decide +kernel) (by decide +kernel) p4095_118
lemma p3071_3 : SubRefute (pF 3071) 0x1a01a69a 6 13 := tP (pF 4095) (pF 3071) 0x1a01a69a 6 6 (by decide +kernel) (by decide +kernel) p4095_19
lemma p3071_4 : SubRefute (pF 3071) 0x2a02aaaa 6 13 := tP (pF 4095) (pF 3071) 0x2a02aaaa 6 6 (by decide +kernel) (by decide +kernel) p4095_54
lemma p3071_5 : SubRefute (pF 3071) 0x32032cb2 6 13 := tP (pF 4095) (pF 3071) 0x32032cb2 6 6 (by decide +kernel) (by decide +kernel) p4095_85
lemma p3071_6 : SubRefute (pF 3071) 0x38038e38 6 13 := tP (pF 4095) (pF 3071) 0x38038e38 6 6 (by decide +kernel) (by decide +kernel) p4095_111
lemma p3071_7_h : uNB 3071 0x3a000eba 0x30000098 0xa000e22 0x7ffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3071_7 : SubRefute (pF 3071) 0x3a000eba 7 13 := uN 3071 0x3a000eba 0x30000098 0xa000e22 0x7ffffffff 0x0 0x0 7 [] bN p3071_7_h
def p3071_8_w0 : W := ⟨0x3a,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x40000000,0x0,0x40000000⟩
def p3071_8_w1 : W := ⟨0xe80,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x1000000000,0x0,0x1000000000⟩
def p3071_8_w2 : W := ⟨0x3a000,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0x1,0x0,0x1⟩
def p3071_8_w3 : W := ⟨0x3a000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x40000000000,0x0,0x40000000000⟩
def p3071_8_w4 : W := ⟨0x2002082,0x7fc0000,0x28542a150a8542a1,0x5780000,0x28542a150d7942a1,0x40,0x0,0x40⟩
def p3071_8_w5 : W := ⟨0x8008208,0xff80001ff,0x4120904824120904,0x7d80000fb,0x41209047dc1208fb,0x1000,0x0,0x1000⟩
def p3071_8_w6 : W := ⟨0x20020820,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0x1000000,0x0,0x1000000⟩
def p3071_8_iw : List W := [p3071_8_w0,p3071_8_w1,p3071_8_w2,p3071_8_w3,p3071_8_w4,p3071_8_w5,p3071_8_w6]
lemma p3071_8_s : cN (pF 3071) 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9 [(0x3a000eba,8),(0x38038e38,7),(0x32032cb2,7),(0x2a02aaaa,7),(0x1a01a69a,7),(0x3a03ae80,7),(0x3a03a03a,7),(0x3aeba,7)] p3071_8_iw = true := by decide +kernel
def p3071_8_r : List St := (((p3071_8_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩))
def p3071_8_fr : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p3071_8_st0 : St := ⟨0,0x8a18618a1860,[p3071_8_w0,p3071_8_w1,p3071_8_w2,p3071_8_w4,p3071_8_w5,p3071_8_w6]⟩
def p3071_8_st1 : St := ⟨0,0x8618618a1861,[p3071_8_w0,p3071_8_w1,p3071_8_w3,p3071_8_w4,p3071_8_w5,p3071_8_w6]⟩
def p3071_8_st2 : St := ⟨0,0x8628618a1860,[p3071_8_w0,p3071_8_w2,p3071_8_w3,p3071_8_w4,p3071_8_w5,p3071_8_w6]⟩
def p3071_8_st3 : St := ⟨0,0x8618a18a1860,[p3071_8_w1,p3071_8_w2,p3071_8_w3,p3071_8_w4,p3071_8_w5,p3071_8_w6]⟩
def p3071_8_st4 : St := ⟨0,0x8618618a1860,[p3071_8_w0,p3071_8_w1,p3071_8_w2,p3071_8_w3,p3071_8_w4,p3071_8_w5,p3071_8_w6]⟩
def p3071_8_rl : List St := [p3071_8_st0,p3071_8_st1,p3071_8_st2,p3071_8_st3,p3071_8_st4]
lemma p3071_8_sub : (p3071_8_r).all (fun s => (p3071_8_rl).contains s) = true := by decide +kernel
def p3071_8_fb : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p3071_8_fu : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 12 s.ls s.pz s.ws
lemma p3071_8_rt0 : ([p3071_8_st0]).all p3071_8_fr = true := by decide +kernel
lemma p3071_8_rg1 : ([p3071_8_st1]).all (fun s => !isGoalW 0x30028098 s.ws) = true := by decide +kernel
def p3071_8_lb1 : List St := ([p3071_8_st1]).flatMap (kidsLB 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
def p3071_8_lu1 : List St := ([p3071_8_st1]).flatMap (kidsLU 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
lemma p3071_8_b1_0 : (p3071_8_lb1).all p3071_8_fb = true := by decide +kernel
lemma p3071_8_u1_0 : (p3071_8_lu1).all p3071_8_fu = true := by decide +kernel
lemma p3071_8_rt1 : ([p3071_8_st1]).all p3071_8_fr = true := eR2 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 6 8 9 13 12 p3071_8_fr p3071_8_fb p3071_8_fu [p3071_8_st1] p3071_8_lb1 p3071_8_lu1 rfl rfl rfl rfl rfl rfl rfl rfl rfl p3071_8_rg1 p3071_8_b1_0 p3071_8_u1_0
lemma p3071_8_rt2 : ([p3071_8_st2]).all p3071_8_fr = true := by decide +kernel
lemma p3071_8_rt3 : ([p3071_8_st3]).all p3071_8_fr = true := by decide +kernel
lemma p3071_8_rt4 : ([p3071_8_st4]).all p3071_8_fr = true := by decide +kernel
lemma p3071_8 : SubRefute (pF 3071) 0x3a03aeba 9 13 := pS (pF 3071) p3071_8_s (bC p3071_7 (bC p3071_6 (bC p3071_5 (bC p3071_4 (bC p3071_3 (bC p3071_2 (bC p3071_1 (bC p3071_0 bN)))))))) (Or.inl (uFR rfl (mAT p3071_8_sub (aCS p3071_8_rt0 (aCS p3071_8_rt1 (aCS p3071_8_rt2 (aCS p3071_8_rt3 (aCS p3071_8_rt4 (aNL p3071_8_fr)))))))))
lemma closed_3071 : blockedPool (pF 3071) := bR (pF 3071) 0x3a03aeba 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3071_8
lemma p2047_0 : SubRefute (pF 2047) 0x3aeba 6 13 := tP (pF 4095) (pF 2047) 0x3aeba 6 6 (by decide +kernel) (by decide +kernel) p4095_120
lemma p2047_1 : SubRefute (pF 2047) 0x3a000eba 6 13 := tP (pF 4095) (pF 2047) 0x3a000eba 6 6 (by decide +kernel) (by decide +kernel) p4095_121
lemma p2047_2 : SubRefute (pF 2047) 0x3a03a03a 6 13 := tP (pF 4095) (pF 2047) 0x3a03a03a 6 6 (by decide +kernel) (by decide +kernel) p4095_122
lemma p2047_3 : SubRefute (pF 2047) 0x1a01a69a 6 13 := tP (pF 4095) (pF 2047) 0x1a01a69a 6 6 (by decide +kernel) (by decide +kernel) p4095_19
lemma p2047_4 : SubRefute (pF 2047) 0x2a02aaaa 6 13 := tP (pF 4095) (pF 2047) 0x2a02aaaa 6 6 (by decide +kernel) (by decide +kernel) p4095_54
lemma p2047_5 : SubRefute (pF 2047) 0x32032cb2 6 13 := tP (pF 4095) (pF 2047) 0x32032cb2 6 6 (by decide +kernel) (by decide +kernel) p4095_85
lemma p2047_6 : SubRefute (pF 2047) 0x38038e38 6 13 := tP (pF 4095) (pF 2047) 0x38038e38 6 6 (by decide +kernel) (by decide +kernel) p4095_111
lemma p2047_7_h : uNB 2047 0x3a03ae80 0x30028080 0xa012e00 0x7ffffffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2047_7 : SubRefute (pF 2047) 0x3a03ae80 7 13 := uN 2047 0x3a03ae80 0x30028080 0xa012e00 0x7ffffffff 0x0 0x0 7 [] bN p2047_7_h
def p2047_8_w0 : W := ⟨0x3a,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1,0x0,0x1⟩
def p2047_8_w1 : W := ⟨0xe80,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x40000000,0x0,0x40000000⟩
def p2047_8_w2 : W := ⟨0x3a000,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0x1000000000,0x0,0x1000000000⟩
def p2047_8_w3 : W := ⟨0x3a000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x40000000000,0x0,0x40000000000⟩
def p2047_8_w4 : W := ⟨0x2002082,0x7fc0000,0x28542a150a8542a1,0x5780000,0x28542a150d7942a1,0x40,0x0,0x40⟩
def p2047_8_w5 : W := ⟨0x8008208,0xff80001ff,0x4120904824120904,0x7d80000fb,0x41209047dc1208fb,0x1000,0x0,0x1000⟩
def p2047_8_w6 : W := ⟨0x10010410,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0x40000,0x0,0x40000⟩
def p2047_8_iw : List W := [p2047_8_w0,p2047_8_w1,p2047_8_w2,p2047_8_w3,p2047_8_w4,p2047_8_w5,p2047_8_w6]
lemma p2047_8_s : cN (pF 2047) 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9 [(0x3a03ae80,8),(0x38038e38,7),(0x32032cb2,7),(0x2a02aaaa,7),(0x1a01a69a,7),(0x3a03a03a,7),(0x3a000eba,7),(0x3aeba,7)] p2047_8_iw = true := by decide +kernel
def p2047_8_r : List St := (((p2047_8_iw).sublists.filter (oR 0x7fffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩))
def p2047_8_fr : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p2047_8_st0 : St := ⟨0,0x8a1862861860,[p2047_8_w0,p2047_8_w1,p2047_8_w2,p2047_8_w4,p2047_8_w5,p2047_8_w6]⟩
def p2047_8_st1 : St := ⟨0,0x862862861860,[p2047_8_w0,p2047_8_w1,p2047_8_w3,p2047_8_w4,p2047_8_w5,p2047_8_w6]⟩
def p2047_8_st2 : St := ⟨0,0x8618a2861860,[p2047_8_w0,p2047_8_w2,p2047_8_w3,p2047_8_w4,p2047_8_w5,p2047_8_w6]⟩
def p2047_8_st3 : St := ⟨0,0x861862861861,[p2047_8_w1,p2047_8_w2,p2047_8_w3,p2047_8_w4,p2047_8_w5,p2047_8_w6]⟩
def p2047_8_st4 : St := ⟨0,0x861862861860,[p2047_8_w0,p2047_8_w1,p2047_8_w2,p2047_8_w3,p2047_8_w4,p2047_8_w5,p2047_8_w6]⟩
def p2047_8_rl : List St := [p2047_8_st0,p2047_8_st1,p2047_8_st2,p2047_8_st3,p2047_8_st4]
lemma p2047_8_sub : (p2047_8_r).all (fun s => (p2047_8_rl).contains s) = true := by decide +kernel
def p2047_8_fb : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p2047_8_fu : St → Bool := fun s => !nF 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 8 12 s.ls s.pz s.ws
lemma p2047_8_rt0 : ([p2047_8_st0]).all p2047_8_fr = true := by decide +kernel
lemma p2047_8_rt1 : ([p2047_8_st1]).all p2047_8_fr = true := by decide +kernel
lemma p2047_8_rt2 : ([p2047_8_st2]).all p2047_8_fr = true := by decide +kernel
lemma p2047_8_rg3 : ([p2047_8_st3]).all (fun s => !isGoalW 0x30028098 s.ws) = true := by decide +kernel
def p2047_8_lb3 : List St := ([p2047_8_st3]).flatMap (kidsLB 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
def p2047_8_lu3 : List St := ([p2047_8_st3]).flatMap (kidsLU 0x3a03aeba 0x7fffffffffffffff 0x820820820820 8)
lemma p2047_8_b3_0 : (p2047_8_lb3).all p2047_8_fb = true := by decide +kernel
lemma p2047_8_u3_0 : (p2047_8_lu3).all p2047_8_fu = true := by decide +kernel
lemma p2047_8_rt3 : ([p2047_8_st3]).all p2047_8_fr = true := eR2 0x3a03aeba 0x30028098 0xa012e22 0x7fffffffffffffff 0x820820820820 6 8 9 13 12 p2047_8_fr p2047_8_fb p2047_8_fu [p2047_8_st3] p2047_8_lb3 p2047_8_lu3 rfl rfl rfl rfl rfl rfl rfl rfl rfl p2047_8_rg3 p2047_8_b3_0 p2047_8_u3_0
lemma p2047_8_rt4 : ([p2047_8_st4]).all p2047_8_fr = true := by decide +kernel
lemma p2047_8 : SubRefute (pF 2047) 0x3a03aeba 9 13 := pS (pF 2047) p2047_8_s (bC p2047_7 (bC p2047_6 (bC p2047_5 (bC p2047_4 (bC p2047_3 (bC p2047_2 (bC p2047_1 (bC p2047_0 bN)))))))) (Or.inl (uFR rfl (mAT p2047_8_sub (aCS p2047_8_rt0 (aCS p2047_8_rt1 (aCS p2047_8_rt2 (aCS p2047_8_rt3 (aCS p2047_8_rt4 (aNL p2047_8_fr)))))))))
lemma closed_2047 : blockedPool (pF 2047) := bR (pF 2047) 0x3a03aeba 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2047_8
lemma p4030_0_h : uNB 4030 0xcf3 0xd1 0xc22 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4030_0 : SubRefute (pF 4030) 0xcf3 5 13 := uN 4030 0xcf3 0xd1 0xc22 0xffff 0x0 0x0 5 [] bN p4030_0_h
lemma p4030_1_h : uNB 4030 0x33033 0x21011 0x12022 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4030_1 : SubRefute (pF 4030) 0x33033 5 13 := uN 4030 0x33033 0x21011 0x12022 0xffff 0x0 0x0 5 [] bN p4030_1_h
lemma p4030_2_h : uNB 4030 0x134d3 0x10d1 0x12402 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4030_2 : SubRefute (pF 4030) 0x134d3 5 13 := uN 4030 0x134d3 0x10d1 0x12402 0xfffff 0x0 0x0 5 [] bN p4030_2_h
lemma p4030_3_h : uNB 4030 0x31c71 0x21051 0x10c20 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4030_3 : SubRefute (pF 4030) 0x31c71 5 13 := uN 4030 0x31c71 0x21051 0x10c20 0xfffff 0x0 0x0 5 [] bN p4030_3_h
lemma p4030_4_h : uNB 4030 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4030_4 : SubRefute (pF 4030) 0x32cb2 5 13 := uN 4030 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] bN p4030_4_h
lemma p4030_5_h : uNB 4030 0x33cf3 0x210d1 0x12c22 0xfffffffff 0x20820820 0x228a28a2 8 [(0x32cb2,6),(0x31c71,6),(0x134d3,6),(0x33033,6),(0xcf3,6)] = true := by decide +kernel
lemma p4030_5 : SubRefute (pF 4030) 0x33cf3 8 13 := uN 4030 0x33cf3 0x210d1 0x12c22 0xfffffffff 0x20820820 0x228a28a2 8 [(0x32cb2,6),(0x31c71,6),(0x134d3,6),(0x33033,6),(0xcf3,6)] (bC p4030_4 (bC p4030_3 (bC p4030_2 (bC p4030_1 (bC p4030_0 bN))))) p4030_5_h
lemma closed_4030 : blockedPool (pF 4030) := bR (pF 4030) 0x33cf3 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4030_5
lemma p4029_0_h : uNB 4029 0x6db 0xd9 0x602 0x7fff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4029_0 : SubRefute (pF 4029) 0x6db 5 13 := uN 4029 0x6db 0xd9 0x602 0x7fff 0x0 0x0 5 [] bN p4029_0_h
lemma p4029_1_h : uNB 4029 0x1b6c0 0x90c0 0x12600 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4029_1 : SubRefute (pF 4029) 0x1b6c0 5 13 := uN 4029 0x1b6c0 0x90c0 0x12600 0xffff 0x0 0x0 5 [] bN p4029_1_h
lemma p4029_2_h : uNB 4029 0xb2cb 0x90c9 0x2202 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4029_2 : SubRefute (pF 4029) 0xb2cb 5 13 := uN 4029 0xb2cb 0x90c9 0x2202 0x3ffff 0x0 0x0 5 [] bN p4029_2_h
lemma p4029_3_h : uNB 4029 0x134d3 0x10d1 0x12402 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4029_3 : SubRefute (pF 4029) 0x134d3 5 13 := uN 4029 0x134d3 0x10d1 0x12402 0xfffff 0x0 0x0 5 [] bN p4029_3_h
lemma p4029_4 : SubRefute (pF 4029) 0x1a69a 6 13 := tP (pF 4093) (pF 4029) 0x1a69a 6 6 (by decide +kernel) (by decide +kernel) p4093_1
lemma p4029_5_h : uNB 4029 0x1b6db 0x90d9 0x12602 0x7ffffffff 0x20820820 0x228a28a1 8 [(0x1a69a,7),(0x134d3,6),(0xb2cb,6),(0x1b6c0,6),(0x6db,6)] = true := by decide +kernel
lemma p4029_5 : SubRefute (pF 4029) 0x1b6db 8 13 := uN 4029 0x1b6db 0x90d9 0x12602 0x7ffffffff 0x20820820 0x228a28a1 8 [(0x1a69a,7),(0x134d3,6),(0xb2cb,6),(0x1b6c0,6),(0x6db,6)] (bC p4029_4 (bC p4029_3 (bC p4029_2 (bC p4029_1 (bC p4029_0 bN))))) p4029_5_h
lemma closed_4029 : blockedPool (pF 4029) := bR (pF 4029) 0x1b6db 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4029_5
lemma p4027_0_h : uNB 4027 0x33033 0x21011 0x12022 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4027_0 : SubRefute (pF 4027) 0x33033 5 13 := uN 4027 0x33033 0x21011 0x12022 0xffff 0x0 0x0 5 [] bN p4027_0_h
lemma p4027_1_h : uNB 4027 0x33cc0 0x210c0 0x12c00 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4027_1 : SubRefute (pF 4027) 0x33cc0 5 13 := uN 4027 0x33cc0 0x210c0 0x12c00 0xffff 0x0 0x0 5 [] bN p4027_1_h
lemma p4027_2_h : uNB 4027 0x238e3 0x210c1 0x2822 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4027_2 : SubRefute (pF 4027) 0x238e3 5 13 := uN 4027 0x238e3 0x210c1 0x2822 0xfffff 0x0 0x0 5 [] bN p4027_2_h
lemma p4027_3_h : uNB 4027 0x31c71 0x21051 0x10c20 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4027_3 : SubRefute (pF 4027) 0x31c71 5 13 := uN 4027 0x31c71 0x21051 0x10c20 0xfffff 0x0 0x0 5 [] bN p4027_3_h
lemma p4027_4_h : uNB 4027 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4027_4 : SubRefute (pF 4027) 0x32cb2 5 13 := uN 4027 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 5 [] bN p4027_4_h
lemma p4027_5_h : uNB 4027 0x33cf3 0x210d1 0x12c22 0xfffffffff 0x20820820 0x228a28a2 8 [(0x32cb2,6),(0x31c71,6),(0x238e3,6),(0x33cc0,6),(0x33033,6)] = true := by decide +kernel
lemma p4027_5 : SubRefute (pF 4027) 0x33cf3 8 13 := uN 4027 0x33cf3 0x210d1 0x12c22 0xfffffffff 0x20820820 0x228a28a2 8 [(0x32cb2,6),(0x31c71,6),(0x238e3,6),(0x33cc0,6),(0x33033,6)] (bC p4027_4 (bC p4027_3 (bC p4027_2 (bC p4027_1 (bC p4027_0 bN))))) p4027_5_h
lemma closed_4027 : blockedPool (pF 4027) := bR (pF 4027) 0x33cf3 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4027_5
lemma p4023_0_h : uNB 4023 0x6c06c0 0x4400c0 0x280600 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4023_0 : SubRefute (pF 4023) 0x6c06c0 5 13 := uN 4023 0x6c06c0 0x4400c0 0x280600 0xffff 0x0 0x0 5 [] bN p4023_0_h
lemma p4023_1_h : uNB 4023 0x6db000 0x449000 0x292000 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4023_1 : SubRefute (pF 4023) 0x6db000 5 13 := uN 4023 0x6db000 0x449000 0x292000 0xffff 0x0 0x0 5 [] bN p4023_1_h
lemma p4023_2_h : uNB 4023 0x4d34c0 0x4410c0 0x92400 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4023_2 : SubRefute (pF 4023) 0x4d34c0 5 13 := uN 4023 0x4d34c0 0x4410c0 0x92400 0xfffff 0x0 0x0 5 [] bN p4023_2_h
lemma p4023_3_h : uNB 4023 0x659640 0x449040 0x210600 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4023_3 : SubRefute (pF 4023) 0x659640 5 13 := uN 4023 0x659640 0x449040 0x210600 0xfffff 0x0 0x0 5 [] bN p4023_3_h
lemma p4023_4_h : uNB 4023 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4023_4 : SubRefute (pF 4023) 0x69a680 5 13 := uN 4023 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 5 [] bN p4023_4_h
lemma p4023_5_h : uNB 4023 0x6db6c0 0x4490c0 0x292600 0xfffffffff 0x20820820 0x228a28a2 8 [(0x69a680,6),(0x659640,6),(0x4d34c0,6),(0x6db000,6),(0x6c06c0,6)] = true := by decide +kernel
lemma p4023_5 : SubRefute (pF 4023) 0x6db6c0 8 13 := uN 4023 0x6db6c0 0x4490c0 0x292600 0xfffffffff 0x20820820 0x228a28a2 8 [(0x69a680,6),(0x659640,6),(0x4d34c0,6),(0x6db000,6),(0x6c06c0,6)] (bC p4023_4 (bC p4023_3 (bC p4023_2 (bC p4023_1 (bC p4023_0 bN))))) p4023_5_h
lemma closed_4023 : blockedPool (pF 4023) := bR (pF 4023) 0x6db6c0 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4023_5
lemma p4015_0_h : uNB 4015 0x2b00002b 0x21000009 0xa000022 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4015_0 : SubRefute (pF 4015) 0x2b00002b 5 13 := uN 4015 0x2b00002b 0x21000009 0xa000022 0xffff 0x0 0x0 5 [] bN p4015_0_h
lemma p4015_1_h : uNB 4015 0x2b000ac0 0x210000c0 0xa000a00 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4015_1 : SubRefute (pF 4015) 0x2b000ac0 5 13 := uN 4015 0x2b000ac0 0x210000c0 0xa000a00 0xffff 0x0 0x0 5 [] bN p4015_1_h
lemma p4015_2_h : uNB 4015 0x230008e3 0x210000c1 0x2000822 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4015_2 : SubRefute (pF 4015) 0x230008e3 5 13 := uN 4015 0x230008e3 0x210000c1 0x2000822 0xfffff 0x0 0x0 5 [] bN p4015_2_h
lemma p4015_3_h : uNB 4015 0x29000a69 0x21000049 0x8000a20 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4015_3 : SubRefute (pF 4015) 0x29000a69 5 13 := uN 4015 0x29000a69 0x21000049 0x8000a20 0xfffff 0x0 0x0 5 [] bN p4015_3_h
lemma p4015_4_h : uNB 4015 0x2a000aaa 0x20000088 0xa000a22 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p4015_4 : SubRefute (pF 4015) 0x2a000aaa 5 13 := uN 4015 0x2a000aaa 0x20000088 0xa000a22 0x3ffff 0x0 0x0 5 [] bN p4015_4_h
lemma p4015_5_h : uNB 4015 0x2b000aeb 0x210000c9 0xa000a22 0xfffffffff 0x20820820 0x228a28a2 8 [(0x2a000aaa,6),(0x29000a69,6),(0x230008e3,6),(0x2b000ac0,6),(0x2b00002b,6)] = true := by decide +kernel
lemma p4015_5 : SubRefute (pF 4015) 0x2b000aeb 8 13 := uN 4015 0x2b000aeb 0x210000c9 0xa000a22 0xfffffffff 0x20820820 0x228a28a2 8 [(0x2a000aaa,6),(0x29000a69,6),(0x230008e3,6),(0x2b000ac0,6),(0x2b00002b,6)] (bC p4015_4 (bC p4015_3 (bC p4015_2 (bC p4015_1 (bC p4015_0 bN))))) p4015_5_h
lemma closed_4015 : blockedPool (pF 4015) := bR (pF 4015) 0x2b000aeb 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p4015_5
lemma p3999_0_h : uNB 3999 0x6c000001b 0xc0000019 0x600000002 0x7fff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3999_0 : SubRefute (pF 3999) 0x6c000001b 5 13 := uN 3999 0x6c000001b 0xc0000019 0x600000002 0x7fff 0x0 0x0 5 [] bN p3999_0_h
lemma p3999_1_h : uNB 3999 0x6c001b000 0xc0009000 0x600012000 0xffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3999_1 : SubRefute (pF 3999) 0x6c001b000 5 13 := uN 3999 0x6c001b000 0xc0009000 0x600012000 0xffff 0x0 0x0 5 [] bN p3999_1_h
lemma p3999_2_h : uNB 3999 0x2c000b00b 0xc0009009 0x200002002 0x3ffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3999_2 : SubRefute (pF 3999) 0x2c000b00b 5 13 := uN 3999 0x2c000b00b 0xc0009009 0x200002002 0x3ffff 0x0 0x0 5 [] bN p3999_2_h
lemma p3999_3_h : uNB 3999 0x4c0013013 0xc0001011 0x400012002 0xfffff 0x0 0x0 5 [] = true := by decide +kernel
lemma p3999_3 : SubRefute (pF 3999) 0x4c0013013 5 13 := uN 3999 0x4c0013013 0xc0001011 0x400012002 0xfffff 0x0 0x0 5 [] bN p3999_3_h
lemma p3999_4 : SubRefute (pF 3999) 0x68001a01a 6 13 := tP (pF 4063) (pF 3999) 0x68001a01a 6 6 (by decide +kernel) (by decide +kernel) p4063_1
lemma p3999_5_h : uNB 3999 0x6c001b01b 0xc0009019 0x600012002 0x7ffffffff 0x20820820 0x228a28a1 8 [(0x68001a01a,7),(0x4c0013013,6),(0x2c000b00b,6),(0x6c001b000,6),(0x6c000001b,6)] = true := by decide +kernel
lemma p3999_5 : SubRefute (pF 3999) 0x6c001b01b 8 13 := uN 3999 0x6c001b01b 0xc0009019 0x600012002 0x7ffffffff 0x20820820 0x228a28a1 8 [(0x68001a01a,7),(0x4c0013013,6),(0x2c000b00b,6),(0x6c001b000,6),(0x6c000001b,6)] (bC p3999_4 (bC p3999_3 (bC p3999_2 (bC p3999_1 (bC p3999_0 bN))))) p3999_5_h
lemma closed_3999 : blockedPool (pF 3999) := bR (pF 3999) 0x6c001b01b 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3999_5
lemma p3966_0_h : uNB 3966 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3966_0 : SubRefute (pF 3966) 0x32cb2 7 13 := uN 3966 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] bN p3966_0_h
lemma closed_3966 : blockedPool (pF 3966) := bR (pF 3966) 0x32cb2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3966_0
lemma p3965_0_h : uNB 3965 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3965_0 : SubRefute (pF 3965) 0x1a69a 7 13 := uN 3965 0x1a69a 0x8098 0x12602 0xfffff 0x0 0x0 7 [] bN p3965_0_h
lemma closed_3965 : blockedPool (pF 3965) := bR (pF 3965) 0x1a69a 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3965_0
lemma p3963_0_h : uNB 3963 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3963_0 : SubRefute (pF 3963) 0x32cb2 7 13 := uN 3963 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] bN p3963_0_h
lemma closed_3963 : blockedPool (pF 3963) := bR (pF 3963) 0x32cb2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3963_0
lemma p3959_0_h : uNB 3959 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3959_0 : SubRefute (pF 3959) 0x69a680 7 13 := uN 3959 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 7 [] bN p3959_0_h
lemma closed_3959 : blockedPool (pF 3959) := bR (pF 3959) 0x69a680 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3959_0
lemma p3951_0_h : uNB 3951 0x2a000aaa 0x20000088 0xa000a22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3951_0 : SubRefute (pF 3951) 0x2a000aaa 7 13 := uN 3951 0x2a000aaa 0x20000088 0xa000a22 0x3ffff 0x0 0x0 7 [] bN p3951_0_h
lemma closed_3951 : blockedPool (pF 3951) := bR (pF 3951) 0x2a000aaa 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3951_0
lemma p3935_0_h : uNB 3935 0x68001a01a 0x80008018 0x600012002 0xfffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3935_0 : SubRefute (pF 3935) 0x68001a01a 7 13 := uN 3935 0x68001a01a 0x80008018 0x600012002 0xfffff 0x0 0x0 7 [] bN p3935_0_h
lemma closed_3935 : blockedPool (pF 3935) := bR (pF 3935) 0x68001a01a 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3935_0
lemma p3838_0_h : uNB 3838 0x34d34 0x20110 0x14c24 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3838_0 : SubRefute (pF 3838) 0x34d34 7 13 := uN 3838 0x34d34 0x20110 0x14c24 0x3ffff 0x0 0x0 7 [] bN p3838_0_h
lemma closed_3838 : blockedPool (pF 3838) := bR (pF 3838) 0x34d34 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3838_0
lemma p3837_0_h : uNB 3837 0x1c71c 0x8118 0x14604 0xfffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3837_0 : SubRefute (pF 3837) 0x1c71c 7 13 := uN 3837 0x1c71c 0x8118 0x14604 0xfffff 0x0 0x0 7 [] bN p3837_0_h
lemma closed_3837 : blockedPool (pF 3837) := bR (pF 3837) 0x1c71c 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3837_0
lemma p3835_0_h : uNB 3835 0x34d34 0x20110 0x14c24 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3835_0 : SubRefute (pF 3835) 0x34d34 7 13 := uN 3835 0x34d34 0x20110 0x14c24 0x3ffff 0x0 0x0 7 [] bN p3835_0_h
lemma closed_3835 : blockedPool (pF 3835) := bR (pF 3835) 0x34d34 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3835_0
lemma p3831_0_h : uNB 3831 0x71c700 0x408100 0x314600 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3831_0 : SubRefute (pF 3831) 0x71c700 7 13 := uN 3831 0x71c700 0x408100 0x314600 0x3ffff 0x0 0x0 7 [] bN p3831_0_h
lemma closed_3831 : blockedPool (pF 3831) := bR (pF 3831) 0x71c700 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3831_0
lemma p3823_0_h : uNB 3823 0x2c000b2c 0x20000108 0xc000a24 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3823_0 : SubRefute (pF 3823) 0x2c000b2c 7 13 := uN 3823 0x2c000b2c 0x20000108 0xc000a24 0x3ffff 0x0 0x0 7 [] bN p3823_0_h
lemma closed_3823 : blockedPool (pF 3823) := bR (pF 3823) 0x2c000b2c 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3823_0
lemma p3807_0 : SubRefute (pF 3807) 0x78000079e 6 13 := tP (pF 4095) (pF 3807) 0x78000079e 6 6 (by decide +kernel) (by decide +kernel) p4095_5
lemma p3807_1 : SubRefute (pF 3807) 0x68001a01a 6 13 := tP (pF 4063) (pF 3807) 0x68001a01a 6 6 (by decide +kernel) (by decide +kernel) p4063_1
lemma p3807_2_h : uNB 3807 0x78001e01e 0x80008018 0x700016006 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3807_2 : SubRefute (pF 3807) 0x78001e01e 6 13 := uN 3807 0x78001e01e 0x80008018 0x700016006 0xffffffff 0x0 0x0 6 [] bN p3807_2_h
lemma p3807_3_h : uNB 3807 0x78001e780 0x80008180 0x700016600 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3807_3 : SubRefute (pF 3807) 0x78001e780 6 13 := uN 3807 0x78001e780 0x80008180 0x700016600 0xffffffff 0x0 0x0 6 [] bN p3807_3_h
lemma p3807_4 : SubRefute (pF 3807) 0x38000e38e 6 13 := tP (pF 4095) (pF 3807) 0x38000e38e 6 6 (by decide +kernel) (by decide +kernel) p4095_30
lemma p3807_5_h : uNB 3807 0x580016596 0x80000190 0x500016406 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3807_5 : SubRefute (pF 3807) 0x580016596 6 13 := uN 3807 0x580016596 0x80000190 0x500016406 0xffffffff 0x0 0x0 6 [] bN p3807_5_h
lemma p3807_6 : SubRefute (pF 3807) 0x68001a69a 6 13 := tP (pF 4095) (pF 3807) 0x68001a69a 6 6 (by decide +kernel) (by decide +kernel) p4095_20
lemma p3807_7_h : uNB 3807 0x70001c71c 0x8118 0x700014604 0xffffffff 0x0 0x0 6 [] = true := by decide +kernel
lemma p3807_7 : SubRefute (pF 3807) 0x70001c71c 6 13 := uN 3807 0x70001c71c 0x8118 0x700014604 0xffffffff 0x0 0x0 6 [] bN p3807_7_h
def p3807_8_w0 : W := ⟨0x1e,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x1000000,0x0,0x1000000⟩
def p3807_8_w1 : W := ⟨0x780,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x1040000000,0x0,0x1040000000⟩
def p3807_8_w2 : W := ⟨0x1e000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40000000000,0x0,0x40000000000⟩
def p3807_8_w3 : W := ⟨0x80002082,0xffc00003ff00000,0x44110441104411,0xfb800003ee00000,0xfb811047ee04411,0x1,0x0,0x1⟩
def p3807_8_w4 : W := ⟨0x200008208,0x3ff00000003ff,0x411044110441104,0x2fb00000002fb,0x412fb41104412fb,0x1000,0x0,0x1000⟩
def p3807_8_w5 : W := ⟨0x400010410,0xffc00,0x922489224892248,0x6dc00,0x92248922486de48,0x40000,0x0,0x40000⟩
def p3807_8_iw : List W := [p3807_8_w0,p3807_8_w1,p3807_8_w2,p3807_8_w3,p3807_8_w4,p3807_8_w5]
lemma p3807_8_s : cN (pF 3807) 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 0x8a28a28a28a2 9 [(0x70001c71c,7),(0x68001a69a,7),(0x580016596,7),(0x38000e38e,7),(0x78001e780,7),(0x78001e01e,7),(0x68001a01a,7),(0x78000079e,7)] p3807_8_iw = true := by decide +kernel
def p3807_8_r : List St := (((p3807_8_iw).sublists.filter (oR 0xfffffffffffffff 0x820820820820 0x8a28a28a28a2 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a2 (sumC l), l⟩))
def p3807_8_fr : St → Bool := fun s => !nF 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 9 13 s.ls s.pz s.ws
def p3807_8_st0 : St := ⟨0,0x8618618618a1,[p3807_8_w0,p3807_8_w1,p3807_8_w2,p3807_8_w3,p3807_8_w4,p3807_8_w5]⟩
def p3807_8_rl : List St := [p3807_8_st0]
lemma p3807_8_sub : (p3807_8_r).all (fun s => (p3807_8_rl).contains s) = true := by decide +kernel
def p3807_8_fb : St → Bool := fun s => !nF 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 8 13 s.ls s.pz s.ws
def p3807_8_fu : St → Bool := fun s => !nF 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 8 12 s.ls s.pz s.ws
lemma p3807_8_rg0 : ([p3807_8_st0]).all (fun s => !isGoalW 0x80008198 s.ws) = true := by decide +kernel
def p3807_8_lb0 : List St := ([p3807_8_st0]).flatMap (kidsLB 0x78001e79e 0xfffffffffffffff 0x820820820820 8)
def p3807_8_lu0 : List St := ([p3807_8_st0]).flatMap (kidsLU 0x78001e79e 0xfffffffffffffff 0x820820820820 8)
lemma p3807_8_b0_0 : (p3807_8_lb0).all p3807_8_fb = true := by decide +kernel
lemma p3807_8_u0_0 : (p3807_8_lu0).all p3807_8_fu = true := by decide +kernel
lemma p3807_8_rt0 : ([p3807_8_st0]).all p3807_8_fr = true := eR2 0x78001e79e 0x80008198 0x700016606 0xfffffffffffffff 0x820820820820 6 8 9 13 12 p3807_8_fr p3807_8_fb p3807_8_fu [p3807_8_st0] p3807_8_lb0 p3807_8_lu0 rfl rfl rfl rfl rfl rfl rfl rfl rfl p3807_8_rg0 p3807_8_b0_0 p3807_8_u0_0
lemma p3807_8 : SubRefute (pF 3807) 0x78001e79e 9 13 := pS (pF 3807) p3807_8_s (bC p3807_7 (bC p3807_6 (bC p3807_5 (bC p3807_4 (bC p3807_3 (bC p3807_2 (bC p3807_1 (bC p3807_0 bN)))))))) (Or.inl (uFR rfl (mAT p3807_8_sub (aCS p3807_8_rt0 (aNL p3807_8_fr)))))
lemma closed_3807 : blockedPool (pF 3807) := bR (pF 3807) 0x78001e79e 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3807_8
lemma p3582_0_h : uNB 3582 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3582_0 : SubRefute (pF 3582) 0x38038038 7 13 := uN 3582 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] bN p3582_0_h
lemma closed_3582 : blockedPool (pF 3582) := bR (pF 3582) 0x38038038 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3582_0
lemma p3581_0_h : uNB 3581 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3581_0 : SubRefute (pF 3581) 0x69a680 7 13 := uN 3581 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 7 [] bN p3581_0_h
lemma closed_3581 : blockedPool (pF 3581) := bR (pF 3581) 0x69a680 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3581_0
lemma p3579_0_h : uNB 3579 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3579_0 : SubRefute (pF 3579) 0x38038038 7 13 := uN 3579 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] bN p3579_0_h
lemma closed_3579 : blockedPool (pF 3579) := bR (pF 3579) 0x38038038 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3579_0
lemma p3575_0_h : uNB 3575 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3575_0 : SubRefute (pF 3575) 0x69a680 7 13 := uN 3575 0x69a680 0x408080 0x292600 0x3ffff 0x0 0x0 7 [] bN p3575_0_h
lemma closed_3575 : blockedPool (pF 3575) := bR (pF 3575) 0x69a680 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3575_0
lemma p3567_0_h : uNB 3567 0x2a000aaa 0x20000088 0xa000a22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3567_0 : SubRefute (pF 3567) 0x2a000aaa 7 13 := uN 3567 0x2a000aaa 0x20000088 0xa000a22 0x3ffff 0x0 0x0 7 [] bN p3567_0_h
lemma closed_3567 : blockedPool (pF 3567) := bR (pF 3567) 0x2a000aaa 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3567_0
lemma p3551_0_h : uNB 3551 0x68069a000 0x80408000 0x600292000 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3551_0 : SubRefute (pF 3551) 0x68069a000 7 13 := uN 3551 0x68069a000 0x80408000 0x600292000 0x3ffff 0x0 0x0 7 [] bN p3551_0_h
lemma closed_3551 : blockedPool (pF 3551) := bR (pF 3551) 0x68069a000 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3551_0
lemma p3070_0_h : uNB 3070 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3070_0 : SubRefute (pF 3070) 0x38038038 7 13 := uN 3070 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] bN p3070_0_h
lemma closed_3070 : blockedPool (pF 3070) := bR (pF 3070) 0x38038038 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3070_0
lemma p3069_0_h : uNB 3069 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3069_0 : SubRefute (pF 3069) 0x32cb2 7 13 := uN 3069 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] bN p3069_0_h
lemma closed_3069 : blockedPool (pF 3069) := bR (pF 3069) 0x32cb2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3069_0
lemma p3067_0_h : uNB 3067 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3067_0 : SubRefute (pF 3067) 0x32cb2 7 13 := uN 3067 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] bN p3067_0_h
lemma closed_3067 : blockedPool (pF 3067) := bR (pF 3067) 0x32cb2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3067_0
lemma p3063_0_h : uNB 3063 0x580580580 0x80400180 0x500180400 0xfffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3063_0 : SubRefute (pF 3063) 0x580580580 7 13 := uN 3063 0x580580580 0x80400180 0x500180400 0xfffff 0x0 0x0 7 [] bN p3063_0_h
lemma closed_3063 : blockedPool (pF 3063) := bR (pF 3063) 0x580580580 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3063_0
lemma p3055_0_h : uNB 3055 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3055_0 : SubRefute (pF 3055) 0x38038038 7 13 := uN 3055 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] bN p3055_0_h
lemma closed_3055 : blockedPool (pF 3055) := bR (pF 3055) 0x38038038 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3055_0
lemma p3039_0_h : uNB 3039 0xc80032032 0x80020010 0xc00012022 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p3039_0 : SubRefute (pF 3039) 0xc80032032 7 13 := uN 3039 0xc80032032 0x80020010 0xc00012022 0x3ffff 0x0 0x0 7 [] bN p3039_0_h
lemma closed_3039 : blockedPool (pF 3039) := bR (pF 3039) 0xc80032032 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p3039_0
lemma p2046_0_h : uNB 2046 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2046_0 : SubRefute (pF 2046) 0x32cb2 7 13 := uN 2046 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] bN p2046_0_h
lemma closed_2046 : blockedPool (pF 2046) := bR (pF 2046) 0x32cb2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2046_0
lemma p2045_0_h : uNB 2045 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2045_0 : SubRefute (pF 2045) 0x32cb2 7 13 := uN 2045 0x32cb2 0x20090 0x12c22 0x3ffff 0x0 0x0 7 [] bN p2045_0_h
lemma closed_2045 : blockedPool (pF 2045) := bR (pF 2045) 0x32cb2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2045_0
lemma p2043_0_h : uNB 2043 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2043_0 : SubRefute (pF 2043) 0x38038038 7 13 := uN 2043 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] bN p2043_0_h
lemma closed_2043 : blockedPool (pF 2043) := bR (pF 2043) 0x38038038 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2043_0
lemma p2039_0_h : uNB 2039 0xcb2c80 0x420080 0x892c00 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2039_0 : SubRefute (pF 2039) 0xcb2c80 7 13 := uN 2039 0xcb2c80 0x420080 0x892c00 0x3ffff 0x0 0x0 7 [] bN p2039_0_h
lemma closed_2039 : blockedPool (pF 2039) := bR (pF 2039) 0xcb2c80 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2039_0
lemma p2031_0_h : uNB 2031 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2031_0 : SubRefute (pF 2031) 0x38038038 7 13 := uN 2031 0x38038038 0x30028018 0x8010020 0x3ffff 0x0 0x0 7 [] bN p2031_0_h
lemma closed_2031 : blockedPool (pF 2031) := bR (pF 2031) 0x38038038 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2031_0
lemma p2015_0_h : uNB 2015 0xc80032032 0x80020010 0xc00012022 0x3ffff 0x0 0x0 7 [] = true := by decide +kernel
lemma p2015_0 : SubRefute (pF 2015) 0xc80032032 7 13 := uN 2015 0xc80032032 0x80020010 0xc00012022 0x3ffff 0x0 0x0 7 [] bN p2015_0_h
lemma closed_2015 : blockedPool (pF 2015) := bR (pF 2015) 0xc80032032 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p2015_0
def fullInputs : List W := [⟨63, 0xfffffffffffffff, 0x7000070000700007000070000700007000070000700007000070000700007000070000700007, 0xffff8ffff8ffff8, 0x7000070000700007000070000700007000070000700007000070000700007ffff8ffff8ffff8, 0, 0, 0⟩,
    ⟨4032, 0xfffffffffffffff000000000000000, 0x38000380003800038000380003800038000380003800038000380003800038000380003800038, 0xfffc7fffc7fffc7000000000000000, 0x38000380003800038000380003800038000380003800038fffc7fffc7fffc7000380003800038, 0, 0, 0⟩,
    ⟨258048, 0xfffffffffffffff000000000000000000000000000000, 0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0, 0xffe3fffe3fffe3f000000000000000000000000000000, 0x1c0001c0001c0001c0001c0001c0001c0ffe3fffe3fffe3f001c0001c0001c0001c0001c0001c0, 0, 0, 0⟩,
    ⟨16515072, 0xffffffffff000000000000000000000000000000000000000000000, 0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e00, 0xfe1fffe1ff000000000000000000000000000000000000000000000, 0x1e0001e0001e0001e0001e00fe1fffe1ff01e0001e0001e0001e0001e0001e0001e0001e0001e00, 0, 0, 0⟩,
    ⟨1056964608, 0xfffffffffffffff0000000000000000000000000000000000000000000000000000000, 0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e000, 0xf1ffff1ffff1fff0000000000000000000000000000000000000000000000000000000, 0xe0000e000f1ffff1ffff1fff0e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e000, 0, 0, 0⟩,
    ⟨67645734912, 0xffffffffff0000000000000000000000000000000000000000000000000000000000000000000000, 0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000, 0xffff0ffff0000000000000000000000000000000000000000000000000000000000000000000000, 0xffff0fffff0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000, 0, 0, 0⟩,
    ⟨1090785345, 0xfffff0000000000fffff00000fffff0000000000fffff0000000000fffff0000000000fffff, 0x0, 0xfffff0000000000fffff00000fffff0000000000fffff0000000000fffff0000000000fffff, 0xfffff0000000000fffff00000fffff0000000000fffff0000000000fffff0000000000fffff, 0, 0, 0⟩,
    ⟨2181570690, 0xfffff00000000000000000000000000000000000000000000000000fffff00000000000000000000, 0x2241022410224102241022410224102241022410224102241022410224102241022410224102241, 0xfddbe00000000000000000000000000000000000000000000000000fddbe00000000000000000000, 0xfddbe02241022410224102241022410224102241022410224102241fddbe02241022410224102241, 0, 0, 0⟩,
    ⟨4363141380, 0xfffff0000000000000000000000000, 0x14482144821448214482144821448214482144821448214482144821448214482144821448214482, 0xebb7d0000000000000000000000000, 0x14482144821448214482144821448214482144821448214482ebb7d1448214482144821448214482, 0, 0, 0⟩,
    ⟨8726282760, 0xfffff0000000000000000000000000fffff00000, 0x28808288082880828808288082880828808288082880828808288082880828808288082880828808, 0xd77f70000000000000000000000000d77f700000, 0x2880828808288082880828808288082880828808d77f72880828808288082880828808d77f728808, 0, 0, 0⟩,
    ⟨17452565520, 0xfffff00000fffff00000000000000000000000000000000000fffff0000000000, 0x40110401104011040110401104011040110401104011040110401104011040110401104011040110, 0xbfeef00000bfeef00000000000000000000000000000000000bfeef0000000000, 0x401104011040110bfeef40110bfeef40110401104011040110401104011040110bfeef4011040110, 0, 0, 0⟩,
    ⟨34905131040, 0xfffff00000000000000000000fffff0000000000000000000000000000000000000000, 0x81024810248102481024810248102481024810248102481024810248102481024810248102481024, 0x7efdb000000000000000000007efdb0000000000000000000000000000000000000000, 0x81024810247efdb810248102481024810247efdb8102481024810248102481024810248102481024, 0, 0, 0⟩]

def rootPools : List (List ℕ) := [[63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [4032, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040], [4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]]

def suffixChoices : List (List W) := (fullInputs.drop 6).sublists

def suffixAt (i : ℕ) : List W := suffixChoices[i]?.getD []

def coveredSuffix (s : List W) : Prop :=
  (fullInputs.take 6).sublists.all (fun a =>
    if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 (a ++ s) then rootPools.contains ((a ++ s).map W.tt) else true) = true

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

lemma fullCoverage (l : List W) (hl : l ∈ fullInputs.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13)) :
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
lemma fullSpec : checkNode INP_ALL 68719476735 4047933913 64671542822 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] fullInputs = true := by decide +kernel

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
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4047933913 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_125294__k14.Foudress

namespace PEqualNP.Outside.V_meta_125294__k14.Witness

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [3, 18]⟩,
    ⟨GateOp.or, [20, 19]⟩,
    ⟨GateOp.and, [17, 21]⟩,
    ⟨GateOp.or, [22, 16]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by decide
theorem size : witness.size ≤ 14 := by decide
theorem represents : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) witness := by decide +kernel

end PEqualNP.Outside.V_meta_125294__k14.Witness

open PEqualNP.Outside.V_meta_125294__k14.Witness in
theorem PEqualNP.Outside.V_meta_125294__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, legal, earlier, size, represents⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  have hs : C.size ≤ 13 := by omega
  have huc : PEqualNP.Outside.V_meta_125294__k14.Foudress.uCount C.gates ≤ 13 :=
    le_trans (PEqualNP.Outside.V_meta_125294__k14.Foudress.uCount_le_length C.gates) hs
  exact PEqualNP.Outside.V_meta_125294__k14.Foudress.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    hs huc hr
