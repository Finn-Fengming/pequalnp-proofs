import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7723

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def usedInputs (g : Gate) : List ℕ :=
  match g.op, g.inputs with
  | .not, i :: _ => [i]
  | .not, [] => []
  | _, l => l

theorem eval_eq_of_usedInputs (g : Gate) (w1 w2 : List Bool)
    (h : ∀ i ∈ usedInputs g, w1.getD i false = w2.getD i false) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) =
    g.op.eval (g.inputs.map fun i => w2.getD i false) := by
  cases hop : g.op <;> simp only [usedInputs, hop] at h
  · -- and
    simp only [GateOp.eval]
    congr 1; apply List.map_congr_left; exact h
  · -- or
    simp only [GateOp.eval]
    congr 1; apply List.map_congr_left; exact h
  · -- not
    cases hin : g.inputs with
    | nil => rfl
    | cons a tl =>
      simp only [hin] at h
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      rw [h a (List.mem_cons_self ..)]
  · simp only [GateOp.eval]; rw [List.map_congr_left h]
  · simp only [GateOp.eval]; rw [List.map_congr_left h]

-- Helper: wires foldl length
theorem wires_foldl_length (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
    x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega

theorem wires_foldl_prefix (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD i false =
    x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]).length := by simp; omega
    rw [ih _ hi', List.getD_append _ _ _ _ hi]

-- Symbolic wire value when restricting input k to constant c
inductive WVal where
  | const (b : Bool)
  | wire (w : ℕ)
  deriving DecidableEq

def WVal.eval (ws : List Bool) : WVal → Bool
  | .const b => b
  | .wire w => ws.getD w false

def getV (env : List WVal) (i : ℕ) : WVal := env.getD i (.const false)

def initEnv (n : ℕ) (k : Fin (n + 1)) (c : Bool) : List WVal :=
  List.ofFn fun i : Fin (n + 1) =>
    if i.val < k.val then WVal.wire i.val
    else if i.val = k.val then WVal.const c
    else WVal.wire (i.val - 1)

theorem initEnv_length (n : ℕ) (k : Fin (n + 1)) (c : Bool) :
    (initEnv n k c).length = n + 1 := by
  simp [initEnv]

theorem initEnv_bound (n : ℕ) (k : Fin (n + 1)) (c : Bool) :
    ∀ v ∈ initEnv n k c, ∀ w, v = .wire w → w < n := by
  intro v hv w hw
  simp only [initEnv, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  split_ifs at hw <;> cases hw <;> omega

theorem initEnv_getD_eval (n : ℕ) (k : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)).getD i false =
    (getV (initEnv n k c) i).eval (List.ofFn x) := by
  unfold getV initEnv
  by_cases hi : i < n + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hi, ↓reduceDIte, Option.getD_some]
    by_cases hlt : i < k.val
    · simp only [hlt, ↓reduceIte, WVal.eval]
      have hin : i < n := by omega
      have h1 : (⟨i, hi⟩ : Fin (n + 1)) = k.succAbove ⟨i, hin⟩ := by
        apply Fin.ext
        have hlt2 : (⟨i, hin⟩ : Fin n).castSucc < k := hlt
        simp [Fin.succAbove_of_castSucc_lt _ _ hlt2]
      rw [h1, Fin.insertNth_apply_succAbove, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hin]
    · by_cases heq : i = k.val
      · have hk : (⟨i, hi⟩ : Fin (n + 1)) = k := Fin.ext heq
        rw [hk, Fin.insertNth_apply_same]
        simp [heq, WVal.eval]
      · simp only [hlt, heq, ↓reduceIte, WVal.eval]
        have hi1 : i - 1 < n := by omega
        have hsucc : (⟨i, hi⟩ : Fin (n + 1)) = Fin.succ ⟨i - 1, hi1⟩ := by
          apply Fin.ext; simp; omega
        rw [hsucc]
        have hgt' : k < Fin.succ ⟨i - 1, hi1⟩ := by change k.val < i - 1 + 1; omega
        rw [Fin.insertNth_apply_above hgt']
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hi1, Fin.pred]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi, WVal.eval]

def simpGate (nw : ℕ) (env : List WVal) (g : Gate) : Option Gate × WVal :=
  match g.op with
  | .not =>
    match g.inputs with
    | [] => (none, .const true)
    | i :: _ =>
      match getV env i with
      | .const b => (none, .const (!b))
      | .wire w => (some ⟨.not, [w]⟩, .wire nw)
  | .and =>
    match g.inputs.map (getV env) with
    | [] => (none, .const true)
    | [v] => (none, v)
    | [.const false, _] => (none, .const false)
    | [_, .const false] => (none, .const false)
    | [.const true, v] => (none, v)
    | [v, .const true] => (none, v)
    | [.wire w1, .wire w2] =>
      if w1 = w2 then (none, .wire w1) else (some ⟨.and, [w1, w2]⟩, .wire nw)
    | _ => (none, .const false)
  | .or =>
    match g.inputs.map (getV env) with
    | [] => (none, .const false)
    | [v] => (none, v)
    | [.const true, _] => (none, .const true)
    | [_, .const true] => (none, .const true)
    | [.const false, v] => (none, v)
    | [v, .const false] => (none, v)
    | [.wire w1, .wire w2] =>
      if w1 = w2 then (none, .wire w1) else (some ⟨.or, [w1, w2]⟩, .wire nw)
    | _ => (none, .const false)
  | _ => (none, .const false)

theorem simpGate_sound (nw : ℕ) (env : List WVal) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (wOrig wSimp : List Bool)
    (hnw : wSimp.length = nw)
    (hinv : ∀ i, wOrig.getD i false = (getV env i).eval wSimp) :
    let res := simpGate nw env g
    let wSimp' := match res.1 with
      | none => wSimp
      | some g' => wSimp ++ [g'.op.eval (g'.inputs.map fun i => wSimp.getD i false)]
    g.op.eval (g.inputs.map fun i => wOrig.getD i false) = res.2.eval wSimp' := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · -- and
    cases hin : g.inputs with
    | nil => simp [simpGate, h, hin, GateOp.eval, WVal.eval]
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [simpGate, h, hin, List.map_cons, List.map_nil, GateOp.eval, List.all_cons,
          List.all_nil, Bool.and_true, id_eq]
        exact hinv a
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [hin] at hlen
        | nil =>
          simp only [simpGate, h, hin, List.map_cons, List.map_nil, GateOp.eval, List.all_cons,
            List.all_nil, Bool.and_true, id_eq]
          rw [hinv a, hinv b]
          cases ha : getV env a with
          | const ba =>
            cases ba <;> cases hb : getV env b with
            | const bb => cases bb <;> simp [WVal.eval]
            | wire wb => simp [WVal.eval]
          | wire wa =>
            cases hb : getV env b with
            | const bb => cases bb <;> simp [WVal.eval]
            | wire wb =>
              by_cases heq : wa = wb
              · subst heq; simp [WVal.eval]
              · simp only [heq, ↓reduceIte, WVal.eval, GateOp.eval, List.map_cons, List.map_nil,
                  List.all_cons, List.all_nil, Bool.and_true, id_eq]
                rw [List.getD_append_right _ _ _ _ (by omega), hnw, Nat.sub_self]; rfl
  · -- or
    cases hin : g.inputs with
    | nil => simp [simpGate, h, hin, GateOp.eval, WVal.eval]
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [simpGate, h, hin, List.map_cons, List.map_nil, GateOp.eval, List.any_cons,
          List.any_nil, Bool.or_false, id_eq]
        exact hinv a
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [hin] at hlen
        | nil =>
          simp only [simpGate, h, hin, List.map_cons, List.map_nil, GateOp.eval, List.any_cons,
            List.any_nil, Bool.or_false, id_eq]
          rw [hinv a, hinv b]
          cases ha : getV env a with
          | const ba =>
            cases ba <;> cases hb : getV env b with
            | const bb => cases bb <;> simp [WVal.eval]
            | wire wb => simp [WVal.eval]
          | wire wa =>
            cases hb : getV env b with
            | const bb => cases bb <;> simp [WVal.eval]
            | wire wb =>
              by_cases heq : wa = wb
              · subst heq; simp [WVal.eval]
              · simp only [heq, ↓reduceIte, WVal.eval, GateOp.eval, List.map_cons, List.map_nil,
                  List.any_cons, List.any_nil, Bool.or_false, id_eq]
                rw [List.getD_append_right _ _ _ _ (by omega), hnw, Nat.sub_self]; rfl
  · -- not
    cases hin : g.inputs with
    | nil => simp [simpGate, h, hin, GateOp.eval, WVal.eval]
    | cons a tl =>
      simp only [simpGate, h, hin, GateOp.eval, List.map_cons, List.headD_cons]
      rw [hinv a]
      cases ha : getV env a with
      | const ba => simp [WVal.eval]
      | wire wa =>
        simp only [WVal.eval, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
        rw [List.getD_append_right _ _ _ _ (by omega), hnw, Nat.sub_self]; rfl

theorem simpGate_fanInTwo (nw : ℕ) (env : List WVal) (g g' : Gate)
    (heq : (simpGate nw env g).1 = some g') :
    g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 ∧ g'.op = g.op := by
  unfold simpGate at heq
  cases hop : g.op <;> simp only [hop] at heq
  · cases h1 : g.inputs.map (getV env) with
    | nil => simp [h1] at heq
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [h1] at heq
      | cons v2 t2 =>
        cases t2 with
        | cons _ _ => simp [h1] at heq
        | nil =>
          cases v1 with
          | const b1 => cases b1 <;> cases v2 with | const b2 => cases b2 <;> simp [h1] at heq | wire _ => simp [h1] at heq
          | wire w1 => cases v2 with
            | const b2 => cases b2 <;> simp [h1] at heq
            | wire w2 => simp only [h1] at heq; split_ifs at heq; cases heq; simp
  · cases h1 : g.inputs.map (getV env) with
    | nil => simp [h1] at heq
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [h1] at heq
      | cons v2 t2 =>
        cases t2 with
        | cons _ _ => simp [h1] at heq
        | nil =>
          cases v1 with
          | const b1 => cases b1 <;> cases v2 with | const b2 => cases b2 <;> simp [h1] at heq | wire _ => simp [h1] at heq
          | wire w1 => cases v2 with
            | const b2 => cases b2 <;> simp [h1] at heq
            | wire w2 => simp only [h1] at heq; split_ifs at heq; cases heq; simp
  · cases h1 : g.inputs with
    | nil => simp [h1] at heq
    | cons i tl =>
      cases h2 : getV env i <;> simp [h1, h2] at heq
      · cases heq; simp
  · simp at heq
  · simp at heq

theorem simpGate_bound (nw : ℕ) (env : List WVal) (g : Gate)
    (hbound : ∀ v ∈ env, ∀ w, v = .wire w → w < nw) :
    let res := simpGate nw env g
    let nw' := match res.1 with | none => nw | some _ => nw + 1
    ∀ w, res.2 = .wire w → w < nw' := by
  have hget : ∀ i w, getV env i = .wire w → w < nw := by
    intro i w hw
    unfold getV at hw
    by_cases hi : i < env.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hw
      exact hbound _ (List.getElem_mem hi) w hw
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hw
      cases hw
  unfold simpGate
  cases hop : g.op <;> simp only []
  · cases h1 : g.inputs.map (getV env) with
    | nil => intro w hw; cases hw
    | cons v1 t1 =>
      cases t1 with
      | nil =>
        intro w hw
        have hmem : v1 ∈ g.inputs.map (getV env) := by rw [h1]; exact List.mem_cons_self ..
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
        exact hget i w (hi.trans hw)
      | cons v2 t2 =>
        cases t2 with
        | cons _ _ => intro w hw; cases hw
        | nil =>
          have hmem1 : v1 ∈ g.inputs.map (getV env) := by rw [h1]; exact List.mem_cons_self ..
          have hmem2 : v2 ∈ g.inputs.map (getV env) := by rw [h1]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          obtain ⟨i1, _, hi1⟩ := List.mem_map.mp hmem1
          obtain ⟨i2, _, hi2⟩ := List.mem_map.mp hmem2
          cases v1 with
          | const b1 =>
            cases b1 with
            | false => cases v2 with | const b2 => cases b2 <;> (intro w hw; cases hw) | wire w2 => intro w hw; cases hw
            | true => cases v2 with | const b2 => cases b2 <;> (intro w hw; cases hw) | wire w2 => intro w hw; cases hw; exact hget i2 w2 hi2
          | wire w1 =>
            cases v2 with
            | const b2 =>
              cases b2
              · intro w hw; cases hw
              · intro w hw; cases hw; exact hget i1 w1 hi1
            | wire w2 =>
              by_cases heq : w1 = w2
              · subst heq; simp only [↓reduceIte]; intro w hw; cases hw; exact hget i1 w1 hi1
              · simp only [heq, ↓reduceIte]; intro w hw; cases hw; exact Nat.lt_succ_self nw
  · cases h1 : g.inputs.map (getV env) with
    | nil => intro w hw; cases hw
    | cons v1 t1 =>
      cases t1 with
      | nil =>
        intro w hw
        have hmem : v1 ∈ g.inputs.map (getV env) := by rw [h1]; exact List.mem_cons_self ..
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
        exact hget i w (hi.trans hw)
      | cons v2 t2 =>
        cases t2 with
        | cons _ _ => intro w hw; cases hw
        | nil =>
          have hmem1 : v1 ∈ g.inputs.map (getV env) := by rw [h1]; exact List.mem_cons_self ..
          have hmem2 : v2 ∈ g.inputs.map (getV env) := by rw [h1]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          obtain ⟨i1, _, hi1⟩ := List.mem_map.mp hmem1
          obtain ⟨i2, _, hi2⟩ := List.mem_map.mp hmem2
          cases v1 with
          | const b1 =>
            cases b1 with
            | false => cases v2 with | const b2 => cases b2 <;> (intro w hw; cases hw) | wire w2 => intro w hw; cases hw; exact hget i2 w2 hi2
            | true => cases v2 with | const b2 => cases b2 <;> (intro w hw; cases hw) | wire w2 => intro w hw; cases hw
          | wire w1 =>
            cases v2 with
            | const b2 =>
              cases b2
              · intro w hw; cases hw; exact hget i1 w1 hi1
              · intro w hw; cases hw
            | wire w2 =>
              by_cases heq : w1 = w2
              · subst heq; simp only [↓reduceIte]; intro w hw; cases hw; exact hget i1 w1 hi1
              · simp only [heq, ↓reduceIte]; intro w hw; cases hw; exact Nat.lt_succ_self nw
  · cases h1 : g.inputs with
    | nil => simp only [h1]; intro w hw; cases hw
    | cons i tl =>
      cases h2 : getV env i with
      | const b => simp only [h1, h2]; intro w hw; cases hw
      | wire w1 => simp only [h1, h2]; intro w hw; cases hw; exact Nat.lt_succ_self nw
  · intro w hw; cases hw
  · intro w hw; cases hw

-- Key elimination lemmas for simpGate:
theorem simpGate_const_elim (nw : ℕ) (env : List WVal) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (i : ℕ) (hi : i ∈ usedInputs g) (b : Bool) (hconst : getV env i = .const b) :
    (simpGate nw env g).1 = none := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [usedInputs, h] at hi
    cases hin : g.inputs with
    | nil => simp [hin] at hi
    | cons a tl =>
      cases tl with
      | nil => simp [simpGate, h, hin]
      | cons b2 tl2 =>
        cases tl2 with
        | cons _ _ => simp [hin] at hlen
        | nil =>
          simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · simp only [simpGate, h, hin, List.map_cons, List.map_nil, hconst]
            cases b <;> cases getV env b2 with | const c => cases c <;> rfl | wire _ => rfl
          · simp only [simpGate, h, hin, List.map_cons, List.map_nil, hconst]
            cases b <;> cases getV env a with | const c => cases c <;> rfl | wire _ => rfl
  · simp only [usedInputs, h] at hi
    cases hin : g.inputs with
    | nil => simp [hin] at hi
    | cons a tl =>
      cases tl with
      | nil => simp [simpGate, h, hin]
      | cons b2 tl2 =>
        cases tl2 with
        | cons _ _ => simp [hin] at hlen
        | nil =>
          simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · simp only [simpGate, h, hin, List.map_cons, List.map_nil, hconst]
            cases b <;> cases getV env b2 with | const c => cases c <;> rfl | wire _ => rfl
          · simp only [simpGate, h, hin, List.map_cons, List.map_nil, hconst]
            cases b <;> cases getV env a with | const c => cases c <;> rfl | wire _ => rfl
  · simp only [usedInputs, h] at hi
    cases hin : g.inputs with
    | nil => simp [hin] at hi
    | cons a tl =>
      simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp [simpGate, h, hin, hconst]

theorem simpGate_not_none_is_const (nw : ℕ) (env : List WVal) (g : Gate)
    (hnot : g.op = .not) (hnone : (simpGate nw env g).1 = none) :
    ∃ b, (simpGate nw env g).2 = .const b := by
  unfold simpGate at hnone ⊢
  simp only [hnot] at hnone ⊢
  cases hin : g.inputs with
  | nil => exact ⟨true, rfl⟩
  | cons a tl =>
    simp only [hin] at hnone ⊢
    cases hv : getV env a with
    | const b => exact ⟨!b, rfl⟩
    | wire w => simp [hv] at hnone

theorem simpGate_const_kill (nw : ℕ) (env : List WVal) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (i : ℕ) (hi : i ∈ usedInputs g)
    (hc : (g.op = .and ∧ getV env i = .const false) ∨
          (g.op = .or ∧ getV env i = .const true) ∨
          (g.op = .not ∧ ∃ b, getV env i = .const b)) :
    (simpGate nw env g).1 = none ∧ ∃ b', (simpGate nw env g).2 = .const b' := by
  rcases hc with ⟨hop, hconst⟩ | ⟨hop, hconst⟩ | ⟨hop, b, hconst⟩
  · refine ⟨simpGate_const_elim nw env g hg i hi false hconst, ?_⟩
    simp only [usedInputs, hop] at hi
    cases hin : g.inputs with
    | nil => simp [hin] at hi
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
        subst hi; exact ⟨false, by simp [simpGate, hop, hin, hconst]⟩
      | cons b2 tl2 =>
        cases tl2 with
        | cons _ _ => simp [hin] at hg
        | nil =>
          simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨false, by simp [simpGate, hop, hin, hconst]⟩
          · refine ⟨false, ?_⟩
            simp only [simpGate, hop, hin, List.map_cons, List.map_nil, hconst]
            cases getV env a with | const c => cases c <;> rfl | wire _ => rfl
  · refine ⟨simpGate_const_elim nw env g hg i hi true hconst, ?_⟩
    simp only [usedInputs, hop] at hi
    cases hin : g.inputs with
    | nil => simp [hin] at hi
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
        subst hi; exact ⟨true, by simp [simpGate, hop, hin, hconst]⟩
      | cons b2 tl2 =>
        cases tl2 with
        | cons _ _ => simp [hin] at hg
        | nil =>
          simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨true, by simp [simpGate, hop, hin, hconst]⟩
          · refine ⟨true, ?_⟩
            simp only [simpGate, hop, hin, List.map_cons, List.map_nil, hconst]
            cases getV env a with | const c => cases c <;> rfl | wire _ => rfl
  · refine ⟨simpGate_const_elim nw env g hg i hi b hconst, ?_⟩
    exact simpGate_not_none_is_const nw env g hop (simpGate_const_elim nw env g hg i hi b hconst)

-- Full circuit symbolic simplification tracking eliminated gate indices
structure SimpSt where
  env : List WVal
  out : List Gate
  elims : List ℕ

def runSimpAux (n : ℕ) : ℕ → SimpSt → List Gate → SimpSt
  | _, st, [] => st
  | idx, st, g :: gs =>
    let res := simpGate (n + st.out.length) st.env g
    let st' : SimpSt := match res.1 with
      | none => ⟨st.env ++ [res.2], st.out, idx :: st.elims⟩
      | some g' => ⟨st.env ++ [res.2], st.out ++ [g'], st.elims⟩
    runSimpAux n (idx + 1) st' gs

theorem runSimpAux_append (n : ℕ) (gs1 gs2 : List Gate) :
    ∀ idx st, runSimpAux n idx st (gs1 ++ gs2) =
      runSimpAux n (idx + gs1.length) (runSimpAux n idx st gs1) gs2 := by
  induction gs1 with
  | nil => intro idx st; simp [runSimpAux]
  | cons g gs1 ih =>
    intro idx st
    simp only [List.cons_append, runSimpAux, List.length_cons]
    rw [ih]
    congr 1; omega

theorem runSimpAux_counts (n : ℕ) (gs : List Gate) :
    ∀ idx st,
      (runSimpAux n idx st gs).out.length + (runSimpAux n idx st gs).elims.length =
        st.out.length + st.elims.length + gs.length ∧
      (runSimpAux n idx st gs).env.length = st.env.length + gs.length := by
  induction gs with
  | nil => intro idx st; simp [runSimpAux]
  | cons g gs ih =>
    intro idx st
    simp only [runSimpAux, List.length_cons]
    cases hres : (simpGate (n + st.out.length) st.env g).1 with
    | none =>
      dsimp only
      have ⟨h1, h2⟩ := ih (idx + 1) ⟨st.env ++ [(simpGate (n + st.out.length) st.env g).2], st.out, idx :: st.elims⟩
      simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at h1 h2
      exact ⟨by rw [h1]; omega, by rw [h2]; omega⟩
    | some g' =>
      dsimp only
      have ⟨h1, h2⟩ := ih (idx + 1) ⟨st.env ++ [(simpGate (n + st.out.length) st.env g).2], st.out ++ [g'], st.elims⟩
      simp only [List.length_append, List.length_singleton] at h1 h2
      exact ⟨by omega, by omega⟩

theorem runSimpAux_elims_props (n : ℕ) (gs : List Gate) :
    ∀ idx st, (∀ e ∈ st.elims, e < idx) → st.elims.Nodup →
      (∀ e ∈ st.elims, e ∈ (runSimpAux n idx st gs).elims) ∧
      (∀ e ∈ (runSimpAux n idx st gs).elims, e < idx + gs.length) ∧
      (runSimpAux n idx st gs).elims.Nodup := by
  induction gs with
  | nil => intro idx st hlt hnd; exact ⟨fun _ h => h, by simpa [runSimpAux] using hlt, hnd⟩
  | cons g gs ih =>
    intro idx st hlt hnd
    simp only [runSimpAux, List.length_cons]
    cases hres : (simpGate (n + st.out.length) st.env g).1 with
    | none =>
      dsimp only
      have hlt' : ∀ e ∈ idx :: st.elims, e < idx + 1 := by
        intro e he; rcases List.mem_cons.mp he with rfl | he; omega; have := hlt e he; omega
      have hnd' : (idx :: st.elims).Nodup := List.nodup_cons.mpr ⟨fun hc => by have := hlt idx hc; omega, hnd⟩
      have ⟨hsub, hlt2, hnd2⟩ := ih (idx + 1) ⟨st.env ++ [(simpGate (n + st.out.length) st.env g).2], st.out, idx :: st.elims⟩ hlt' hnd'
      refine ⟨fun e he => hsub e (List.mem_cons_of_mem _ he), fun e he => by have := hlt2 e he; omega, hnd2⟩
    | some g' =>
      dsimp only
      have hlt' : ∀ e ∈ st.elims, e < idx + 1 := fun e he => by have := hlt e he; omega
      have ⟨hsub, hlt2, hnd2⟩ := ih (idx + 1) ⟨st.env ++ [(simpGate (n + st.out.length) st.env g).2], st.out ++ [g'], st.elims⟩ hlt' hnd
      refine ⟨hsub, fun e he => by have := hlt2 e he; omega, hnd2⟩

theorem runSimpAux_env_prefix (n : ℕ) (gs : List Gate) :
    ∀ idx st i, i < st.env.length →
      getV (runSimpAux n idx st gs).env i = getV st.env i := by
  induction gs with
  | nil => intro idx st i _; rfl
  | cons g gs ih =>
    intro idx st i hi
    simp only [runSimpAux]
    cases hres : (simpGate (n + st.out.length) st.env g).1 with
    | none =>
      have hi' : i < (st.env ++ [(simpGate (n + st.out.length) st.env g).2]).length := by simp; omega
      rw [ih (idx + 1) _ i hi']
      unfold getV; exact List.getD_append _ _ _ _ hi
    | some g' =>
      have hi' : i < (st.env ++ [(simpGate (n + st.out.length) st.env g).2]).length := by simp; omega
      rw [ih (idx + 1) _ i hi']
      unfold getV; exact List.getD_append _ _ _ _ hi

theorem runSimpAux_out_sub (n : ℕ) (gs : List Gate) :
    ∀ idx st g, g ∈ st.out → g ∈ (runSimpAux n idx st gs).out := by
  induction gs with
  | nil => intro idx st g hg; exact hg
  | cons g0 gs ih =>
    intro idx st g hg
    simp only [runSimpAux]
    cases hres : (simpGate (n + st.out.length) st.env g0).1 with
    | none => exact ih (idx + 1) _ g hg
    | some g' => exact ih (idx + 1) _ g (List.mem_append_left _ hg)

theorem runSimpAux_fanInTwo (n : ℕ) (gs : List Gate) :
    ∀ idx st,
      (∀ g ∈ st.out, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ g ∈ (runSimpAux n idx st gs).out,
        g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs with
  | nil => intro idx st h; exact h
  | cons g0 gs ih =>
    intro idx st h
    simp only [runSimpAux]
    cases hres : (simpGate (n + st.out.length) st.env g0).1 with
    | none => exact ih (idx + 1) _ h
    | some g' =>
      apply ih (idx + 1)
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact h g h1
      · simp only [List.mem_singleton] at h2; subst h2
        have ⟨h1, h2, _⟩ := simpGate_fanInTwo _ _ _ _ hres
        exact ⟨h1, h2⟩

theorem runSimpAux_sound (n : ℕ) (gs : List Gate) :
    ∀ idx st (wOrig wSimp : List Bool),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      wOrig.length = st.env.length →
      wSimp.length = n + st.out.length →
      (∀ v ∈ st.env, ∀ w, v = .wire w → w < n + st.out.length) →
      (∀ i, wOrig.getD i false = (getV st.env i).eval wSimp) →
      let st' := runSimpAux n idx st gs
      ∃ newOut : List Gate, st'.out = st.out ++ newOut ∧
        ∀ i,
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) wOrig).getD i false =
          (getV st'.env i).eval (newOut.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) wSimp) := by
  induction gs with
  | nil =>
    intro idx st wOrig wSimp _ _ _ _ hinv
    exact ⟨[], by simp [runSimpAux], hinv⟩
  | cons g gs ih =>
    intro idx st wOrig wSimp hfan hlo hls hbd hinv
    have hg := hfan g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hsnd := simpGate_sound (n + st.out.length) st.env g hg wOrig wSimp hls hinv
    have hbd1 := simpGate_bound (n + st.out.length) st.env g hbd
    set res := simpGate (n + st.out.length) st.env g
    set wOrig' := wOrig ++ [g.op.eval (g.inputs.map fun j => wOrig.getD j false)]
    have hlo' : wOrig'.length = (st.env ++ [res.2]).length := by simp [wOrig', hlo]
    cases hres : res.1 with
    | none =>
      simp only [hres] at hsnd hbd1
      have hinv' : ∀ i, wOrig'.getD i false = (getV (st.env ++ [res.2]) i).eval wSimp := by
        intro i
        by_cases hi : i < wOrig.length
        · rw [List.getD_append _ _ _ _ hi, hinv i]
          unfold getV; rw [List.getD_append _ _ _ _ (by omega)]
        · by_cases heq : i = wOrig.length
          · subst heq
            rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            unfold getV; rw [hlo, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            exact hsnd
          · have hgt : wOrig'.length ≤ i := by simp [wOrig']; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt, Option.getD_none]
            unfold getV; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl
      have hbd' : ∀ v ∈ st.env ++ [res.2], ∀ w, v = .wire w → w < n + st.out.length := by
        intro v hv w hw
        rcases List.mem_append.mp hv with h1 | h2
        · exact hbd v h1 w hw
        · simp only [List.mem_singleton] at h2; subst h2; exact hbd1 w hw
      have ⟨newOut, hout, hev⟩ := ih (idx + 1) ⟨st.env ++ [res.2], st.out, idx :: st.elims⟩ wOrig' wSimp hrest hlo' hls hbd' hinv'
      refine ⟨newOut, ?_, ?_⟩
      · simpa [runSimpAux, res, hres] using hout
      · intro i; simpa [runSimpAux, res, hres, wOrig', List.foldl_cons] using hev i
    | some g' =>
      simp only [hres] at hsnd hbd1
      set wSimp' := wSimp ++ [g'.op.eval (g'.inputs.map fun j => wSimp.getD j false)]
      have hls' : wSimp'.length = n + (st.out ++ [g']).length := by simp [wSimp', hls]; omega
      have hinv' : ∀ i, wOrig'.getD i false = (getV (st.env ++ [res.2]) i).eval wSimp' := by
        intro i
        by_cases hi : i < wOrig.length
        · rw [List.getD_append _ _ _ _ hi, hinv i]
          unfold getV; rw [List.getD_append _ _ _ _ (by omega)]
          cases hv : st.env.getD i (.const false) with
          | const b => rfl
          | wire w =>
            have hmem : WVal.wire w ∈ st.env := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hv
              rw [← hv]; exact List.getElem_mem (by omega)
            have hwlt := hbd _ hmem w rfl
            simp only [WVal.eval, wSimp']
            rw [List.getD_append _ _ _ _ (by omega)]
        · by_cases heq : i = wOrig.length
          · subst heq
            rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            unfold getV; rw [hlo, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            exact hsnd
          · have hgt : wOrig'.length ≤ i := by simp [wOrig']; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt, Option.getD_none]
            unfold getV; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl
      have hbd' : ∀ v ∈ st.env ++ [res.2], ∀ w, v = .wire w → w < n + (st.out ++ [g']).length := by
        intro v hv w hw
        simp only [List.length_append, List.length_singleton]
        rcases List.mem_append.mp hv with h1 | h2
        · have := hbd v h1 w hw; omega
        · simp only [List.mem_singleton] at h2; subst h2; have := hbd1 w hw; omega
      have ⟨newOut, hout, hev⟩ := ih (idx + 1) ⟨st.env ++ [res.2], st.out ++ [g'], st.elims⟩ wOrig' wSimp' hrest hlo' hls' hbd' hinv'
      refine ⟨g' :: newOut, ?_, ?_⟩
      · simp only [runSimpAux, res, hres]; rw [hout]; simp
      · intro i; simpa [runSimpAux, res, hres, wOrig', wSimp', List.foldl_cons] using hev i

def simpRun (n : ℕ) (k : Fin (n + 1)) (c : Bool) (C : Circuit) : SimpSt :=
  runSimpAux n 0 ⟨initEnv n k c, [], []⟩ C.gates

theorem simpRun_eval (n : ℕ) (k : Fin (n + 1)) (c : Bool) (C : Circuit) (hC : FanInTwo C) (x : Fin n → Bool) :
    C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)) =
    (getV (simpRun n k c C).env C.output).eval ((Circuit.mk (simpRun n k c C).out 0).wires (List.ofFn x)) := by
  have h1 := runSimpAux_sound n C.gates 0 ⟨initEnv n k c, [], []⟩
    (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)) (List.ofFn x)
    hC (by simp [initEnv_length]) (by simp) (initEnv_bound n k c) (initEnv_getD_eval n k c x)
  obtain ⟨newOut, hout, hev⟩ := h1
  simp only [List.nil_append] at hout
  have := hev C.output
  simpa [simpRun, Circuit.eval, Circuit.wires, hout] using this

theorem simpRun_to_circuit (n : ℕ) (k : Fin (n + 1)) (c : Bool) (C : Circuit) (hC : FanInTwo C)
    (hnc : ∃ x y : Fin n → Bool,
      C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)) ≠
      C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c y))) :
    ∃ w : ℕ, getV (simpRun n k c C).env C.output = .wire w ∧
      let C' : Circuit := ⟨(simpRun n k c C).out, w⟩
      FanInTwo C' ∧
      C'.size + (simpRun n k c C).elims.length = C.size ∧
      (∀ x : Fin n → Bool, C'.eval (List.ofFn x) = C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x))) := by
  cases hout : getV (simpRun n k c C).env C.output with
  | const b =>
    obtain ⟨x, y, hxy⟩ := hnc
    rw [simpRun_eval n k c C hC x, simpRun_eval n k c C hC y, hout] at hxy
    exact absurd rfl hxy
  | wire w =>
    refine ⟨w, rfl, ?_, ?_, ?_⟩
    · exact runSimpAux_fanInTwo n C.gates 0 ⟨initEnv n k c, [], []⟩ (by simp)
    · have ⟨hc, _⟩ := runSimpAux_counts n C.gates 0 ⟨initEnv n k c, [], []⟩
      simpa [simpRun, Circuit.size] using hc
    · intro x
      rw [simpRun_eval n k c C hC x, hout]
      rfl

theorem simpRun_at_gate (n : ℕ) (k : Fin (n + 1)) (c : Bool) (C : Circuit)
    (j : ℕ) (hj : j < C.gates.length) :
    let stj := runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j)
    let g := C.gates[j]
    let res := simpGate (n + stj.out.length) stj.env g
    getV (simpRun n k c C).env (n + 1 + j) = res.2 ∧
    (res.1 = none → j ∈ (simpRun n k c C).elims) ∧
    (∀ g', res.1 = some g' → g' ∈ (simpRun n k c C).out) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlen_take : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  set stj := runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j)
  have hstj_env : stj.env.length = n + 1 + j := by
    have ⟨_, h2⟩ := runSimpAux_counts n (C.gates.take j) 0 ⟨initEnv n k c, [], []⟩
    simpa [stj, initEnv_length, hlen_take] using h2
  set g := C.gates[j]
  set res := simpGate (n + stj.out.length) stj.env g
  have hrun : simpRun n k c C =
      runSimpAux n (j + 1)
        (match res.1 with
         | none => ⟨stj.env ++ [res.2], stj.out, j :: stj.elims⟩
         | some g' => ⟨stj.env ++ [res.2], stj.out ++ [g'], stj.elims⟩)
        (C.gates.drop (j + 1)) := by
    unfold simpRun
    conv_lhs => rw [hsplit]
    rw [runSimpAux_append, Nat.zero_add, hlen_take]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]
    cases hres : res.1 with
    | none =>
      dsimp only
      rw [runSimpAux_env_prefix n _ (j + 1) _ (n + 1 + j) (by simp only [List.length_append, List.length_singleton, hstj_env]; omega)]
      unfold getV; rw [List.getD_append_right _ _ _ _ (by omega), hstj_env, Nat.sub_self]; rfl
    | some g' =>
      dsimp only
      rw [runSimpAux_env_prefix n _ (j + 1) _ (n + 1 + j) (by simp only [List.length_append, List.length_singleton, hstj_env]; omega)]
      unfold getV; rw [List.getD_append_right _ _ _ _ (by omega), hstj_env, Nat.sub_self]; rfl
  · intro hnone
    rw [hrun, hnone]; dsimp only
    have ⟨_, hlt_j, hnd_j⟩ := runSimpAux_elims_props n (C.gates.take j) 0 ⟨initEnv n k c, [], []⟩ (by simp) (by simp)
    rw [Nat.zero_add, hlen_take] at hlt_j
    have hlt' : ∀ e ∈ j :: stj.elims, e < j + 1 := by
      intro e he; rcases List.mem_cons.mp he with rfl | he; omega; have := hlt_j e he; omega
    have hnd' : (j :: stj.elims).Nodup := List.nodup_cons.mpr ⟨fun hc => by have := hlt_j j hc; omega, hnd_j⟩
    exact (runSimpAux_elims_props n (C.gates.drop (j + 1)) (j + 1) _ hlt' hnd').1 j (List.mem_cons_self ..)
  · intro g' hsome
    rw [hrun, hsome]; dsimp only
    exact runSimpAux_out_sub n (C.gates.drop (j + 1)) (j + 1) _ g' (List.mem_append_right _ (List.mem_singleton_self _))

theorem simpRun_env_before (n : ℕ) (k : Fin (n + 1)) (c : Bool) (C : Circuit)
    (j i : ℕ) (hj : j < C.gates.length) (hi : i < n + 1 + j) :
    getV (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j)).env i =
    getV (simpRun n k c C).env i := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hlen_take : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have ⟨_, hstj_env⟩ := runSimpAux_counts n (C.gates.take j) 0 ⟨initEnv n k c, [], []⟩
  rw [initEnv_length, hlen_take] at hstj_env
  unfold simpRun
  conv_rhs => rw [hsplit]
  rw [runSimpAux_append, Nat.zero_add, hlen_take]
  exact (runSimpAux_env_prefix n (C.gates.drop j) j _ i (by omega)).symm

-- Dead gate removal
def shiftIdx (w i : ℕ) : ℕ := if w < i then i - 1 else i

def shiftGate (w : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shiftIdx w)⟩

theorem shift_eval_eq (w : ℕ) (g : Gate) (ws1 ws2 : List Bool)
    (hne : w ∉ usedInputs g)
    (hagree : ∀ i, i ≠ w → ws1.getD i false = ws2.getD (shiftIdx w i) false) :
    g.op.eval (g.inputs.map fun i => ws1.getD i false) =
    (shiftGate w g).op.eval ((shiftGate w g).inputs.map fun i => ws2.getD i false) := by
  unfold shiftGate
  simp only [List.map_map]
  cases hop : g.op <;> simp only [usedInputs, hop] at hne
  · simp only [GateOp.eval]; congr 1; apply List.map_congr_left
    intro i hi; exact hagree i (fun h => hne (h ▸ hi))
  · simp only [GateOp.eval]; congr 1; apply List.map_congr_left
    intro i hi; exact hagree i (fun h => hne (h ▸ hi))
  · cases hin : g.inputs with
    | nil => rfl
    | cons a tl =>
      simp only [hin, List.mem_singleton] at hne
      simp only [GateOp.eval, List.map_cons, List.headD_cons, Function.comp_apply]
      rw [hagree a (Ne.symm hne)]
  · simp only [GateOp.eval]; have hm : g.inputs.map (fun i => ws1.getD i false) = g.inputs.map ((fun i => ws2.getD i false) ∘ shiftIdx w) := List.map_congr_left (fun i hi => hagree i (fun h => hne (h ▸ hi))); rw [hm]
  · simp only [GateOp.eval]; have hm : g.inputs.map (fun i => ws1.getD i false) = g.inputs.map ((fun i => ws2.getD i false) ∘ shiftIdx w) := List.map_congr_left (fun i hi => hagree i (fun h => hne (h ▸ hi))); rw [hm]

theorem remove_dead_gate (m : ℕ) (C : Circuit) (hC : FanInTwo C)
    (j : ℕ) (hj : j < C.gates.length)
    (hout : C.output ≠ m + j)
    (hdead : ∀ j', j < j' → (hj' : j' < C.gates.length) → m + j ∉ usedInputs C.gates[j']) :
    ∃ C' : Circuit, FanInTwo C' ∧ C'.size = C.size - 1 ∧
      ∀ x : List Bool, x.length = m → C'.eval x = C.eval x := by
  let w := m + j
  let gs1 := C.gates.take j
  let gs2 := C.gates.drop (j + 1)
  let C' : Circuit := ⟨gs1 ++ gs2.map (shiftGate w), shiftIdx w C.output⟩
  refine ⟨C', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hC g (List.mem_of_mem_take h1)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h2
      have ⟨hop, hlen⟩ := hC g0 (List.mem_of_mem_drop hg0)
      exact ⟨hop, by simp [shiftGate, hlen]⟩
  · simp only [Circuit.size, C', gs1, gs2, List.length_append, List.length_map,
      List.length_take_of_le (Nat.le_of_lt hj), List.length_drop]
    omega
  · intro x hx
    have hsplit : C.gates = gs1 ++ C.gates[j] :: gs2 := by
      simp only [gs1, gs2]; rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    let base := gs1.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) x
    have hblen : base.length = w := by
      simp only [base, wires_foldl_length, hx, gs1, List.length_take_of_le (Nat.le_of_lt hj), w]
    have hdead2 : ∀ g ∈ gs2, w ∉ usedInputs g := by
      intro g hg
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
      have ht' : j + 1 + t < C.gates.length := by
        simp only [gs2, List.length_drop] at ht; omega
      have heq : gs2[t] = C.gates[j + 1 + t] := List.getElem_drop
      rw [heq]; exact hdead (j + 1 + t) (by omega) ht'
    have hstep : ∀ (ls : List Gate) (w1 w2 : List Bool),
        (∀ g ∈ ls, w ∉ usedInputs g) →
        w1.length = w2.length + 1 →
        w ≤ w2.length →
        (∀ i, i ≠ w → w1.getD i false = w2.getD (shiftIdx w i) false) →
        ∀ i, i ≠ w →
          (ls.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun idx => a.getD idx false)]) w1).getD i false =
          ((ls.map (shiftGate w)).foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun idx => a.getD idx false)]) w2).getD (shiftIdx w i) false := by
      intro ls
      induction ls with
      | nil => intro w1 w2 _ _ _ hag i hi; exact hag i hi
      | cons g ls ih =>
        intro w1 w2 hd hl hw hag
        simp only [List.map_cons, List.foldl_cons]
        have hg_ne := hd g (List.mem_cons_self ..)
        have hv_eq := shift_eval_eq w g w1 w2 hg_ne hag
        apply ih _ _ (fun g' hg' => hd g' (List.mem_cons_of_mem _ hg'))
          (by simp [hl]) (by simp; omega)
        intro i hi
        by_cases hlt : i < w1.length
        · have hlt2 : shiftIdx w i < w2.length := by unfold shiftIdx; split_ifs <;> omega
          rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hlt2]
          exact hag i hi
        · by_cases heq : i = w1.length
          · subst heq
            have hsh : shiftIdx w (w2.length + 1) = w2.length := by unfold shiftIdx; split_ifs <;> omega
            rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero,
                hl, hsh, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero]
            exact hv_eq
          · have hgt1 : (w1 ++ [g.op.eval (g.inputs.map fun idx => w1.getD idx false)]).length ≤ i := by simp; omega
            have hgt2 : (w2 ++ [(shiftGate w g).op.eval ((shiftGate w g).inputs.map fun idx => w2.getD idx false)]).length ≤ shiftIdx w i := by
              unfold shiftIdx; simp; split_ifs <;> omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt1, Option.getD_none,
                List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt2, Option.getD_none]
    unfold Circuit.eval Circuit.wires
    simp only [C']
    conv_rhs => rw [hsplit, List.foldl_append, List.foldl_cons]
    conv_lhs => rw [List.foldl_append]
    symm
    apply hstep gs2 (base ++ [C.gates[j].op.eval (C.gates[j].inputs.map fun i => base.getD i false)]) base
      hdead2 (by simp) (by omega)
    · intro i hi
      by_cases hlt : i < w
      · have hsh : shiftIdx w i = i := by unfold shiftIdx; split_ifs <;> omega
        rw [hsh, List.getD_append _ _ _ _ (by omega)]
      · have hgt : w < i := by omega
        have hsh : shiftIdx w i = i - 1 := by unfold shiftIdx; simp [hgt]
        rw [hsh, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hblen]; omega), Option.getD_none,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    · exact hout

theorem eval_indep_of_no_read (n : ℕ) (k : Fin (n + 1)) (C : Circuit)
    (hout : C.output ≠ k.val)
    (hno : ∀ g ∈ C.gates, k.val ∉ usedInputs g) (x : Fin n → Bool) :
    C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k false x)) =
    C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k true x)) := by
  have hfold : ∀ (gs : List Gate) (w1 w2 : List Bool),
      (∀ g ∈ gs, k.val ∉ usedInputs g) →
      w1.length = w2.length →
      (∀ i, i ≠ k.val → w1.getD i false = w2.getD i false) →
      ∀ i, i ≠ k.val →
        (gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun idx => a.getD idx false)]) w1).getD i false =
        (gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun idx => a.getD idx false)]) w2).getD i false := by
    intro gs
    induction gs with
    | nil => intro w1 w2 _ _ hag i hi; exact hag i hi
    | cons g gs ih =>
      intro w1 w2 hn hl hag
      simp only [List.foldl_cons]
      have hge := eval_eq_of_usedInputs g w1 w2 (fun idx hidx => hag idx (fun he => hn g (List.mem_cons_self ..) (he ▸ hidx)))
      apply ih _ _ (fun g' hg' => hn g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
      intro i hi
      by_cases hlt : i < w1.length
      · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]; exact hag i hi
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl, hge]
  unfold Circuit.eval Circuit.wires
  apply hfold C.gates _ _ hno (by simp) _ C.output hout
  intro i hi
  by_cases hlt : i < n + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
    by_cases h1 : i < k.val
    · have h1' : (⟨i, hlt⟩ : Fin (n + 1)) < k := h1
      rw [Fin.insertNth_apply_below h1', Fin.insertNth_apply_below h1']
    · have hgt : k.val < i := by omega
      have hi1 : i - 1 < n := by omega
      have hsucc : (⟨i, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨i - 1, hi1⟩ := by apply Fin.ext; simp; omega
      rw [hsucc]
      have hgt' : k < Fin.succ ⟨i - 1, hi1⟩ := by change k.val < i - 1 + 1; omega
      rw [Fin.insertNth_apply_above hgt', Fin.insertNth_apply_above hgt']
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hlt, Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hlt, Option.getD_none]

theorem const_gate_kills_consumer (n : ℕ) (k : Fin (n + 1)) (c : Bool) (C : Circuit) (hC : FanInTwo C)
    (hnc : ∃ x y : Fin n → Bool,
      C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)) ≠
      C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c y)))
    (hlive : ∀ j (hj : j < C.gates.length), C.output = n + 1 + j ∨ ∃ j', j < j' ∧ ∃ (hj' : j' < C.gates.length), n + 1 + j ∈ usedInputs C.gates[j'])
    (j : ℕ) (hj : j < C.gates.length) (b : Bool)
    (hconst : getV (simpRun n k c C).env (n + 1 + j) = .const b) :
    ∃ j', j < j' ∧ ∃ (hj' : j' < C.gates.length), n + 1 + j ∈ usedInputs C.gates[j'] ∧ j' ∈ (simpRun n k c C).elims := by
  rcases hlive j hj with hout | ⟨j', hjj', hj', hmem⟩
  · exfalso
    obtain ⟨w, hw, _⟩ := simpRun_to_circuit n k c C hC hnc
    rw [hout, hconst] at hw; cases hw
  · refine ⟨j', hjj', hj', hmem, ?_⟩
    have ⟨_, hel, _⟩ := simpRun_at_gate n k c C j' hj'
    apply hel
    have hprev := simpRun_env_before n k c C j' (n + 1 + j) hj' (by omega)
    exact simpGate_const_elim _ _ C.gates[j'] (hC _ (List.getElem_mem hj')) (n + 1 + j) hmem b (hprev.trans hconst)

theorem nodup_len_ge2 {l : List ℕ} (hnd : l.Nodup) {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  have hsub : [a, b].Sublist l ∨ [b, a].Sublist l := by
    induction l with
    | nil => simp at ha
    | cons x xs ih =>
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hne
      · exact Or.inl (List.Sublist.cons₂ _ (List.singleton_sublist.mpr hb))
      · exact Or.inr (List.Sublist.cons₂ _ (List.singleton_sublist.mpr ha))
      · rcases ih (List.nodup_cons.mp hnd).2 ha hb with h | h
        · exact Or.inl (List.Sublist.cons _ h)
        · exact Or.inr (List.Sublist.cons _ h)
  rcases hsub with h | h <;> exact h.length_le

theorem nodup_len_ge3 {l : List ℕ} (hnd : l.Nodup) {a b c : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ l.length := by
  have h1 : ({a, b, c} : Finset ℕ) ⊆ l.toFinset := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have h2 := Finset.card_le_card h1
  rw [hcard, List.toFinset_card_of_nodup hnd] at h2
  exact h2

theorem nodup_eq_of_len1 {l : List ℕ} {a b : ℕ} (hl : l.length ≤ 1) (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil => simp only [List.mem_singleton] at ha hb; rw [ha, hb]
    | cons _ _ => simp at hl

theorem nodup_mem_of_len2 {l : List ℕ} (hnd : l.Nodup) {a b c : ℕ}
    (hl : l.length ≤ 2) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra h
  push_neg at h
  have := nodup_len_ge3 hnd ha hb hc hab h.1.symm h.2.symm
  omega

theorem exists_k_reader (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (C : Circuit)
    (heval : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hnc0 : ∃ x y : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k false x) ≠ f (Fin.insertNth (α := fun _ => Bool) k false y))
    (hdep : ∃ x : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k false x) ≠ f (Fin.insertNth (α := fun _ => Bool) k true x)) :
    ∃ j, ∃ hj : j < C.gates.length, k.val ∈ usedInputs C.gates[j] := by
  have hout : C.output ≠ k.val := by
    intro hok
    obtain ⟨x, y, hxy⟩ := hnc0
    have heq : ∀ z : Fin n → Bool, C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k false z)) = false := by
      intro z
      unfold Circuit.eval Circuit.wires
      rw [hok, wires_foldl_prefix C.gates _ k.val (by simp; exact Nat.lt_succ_iff.mp k.isLt)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]
      exact Fin.insertNth_apply_same (α := fun _ => Bool) k false z
    rw [← heval, ← heval, heq x, heq y] at hxy
    exact hxy rfl
  by_contra hno
  push_neg at hno
  have hall : ∀ g ∈ C.gates, k.val ∉ usedInputs g := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact hno j hj
  obtain ⟨x, hx⟩ := hdep
  have := eval_indep_of_no_read n k C hout hall x
  rw [heval, heval] at this
  exact hx this

theorem size_ge_b (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ)
    (hnc0 : ∃ x y : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k false x) ≠ f (Fin.insertNth (α := fun _ => Bool) k false y))
    (hnc1 : ∃ x y : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k true x) ≠ f (Fin.insertNth (α := fun _ => Bool) k true y))
    (hdep : ∃ x : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k false x) ≠ f (Fin.insertNth (α := fun _ => Bool) k true x))
    (hlb0 : ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k false x)) → a0 ≤ C.size)
    (hlb1 : ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k true x)) → a1 ≤ C.size) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) →
      max (min a0 a1 + 2) (max a0 a1 + 1) ≤ C.size := by
  intro C
  induction hs : C.size using Nat.strong_induction_on generalizing C with
  | _ s ih =>
    intro hC heval
    by_cases hlive : ∀ j (hj : j < C.gates.length), C.output = n + 1 + j ∨ ∃ j', j < j' ∧ ∃ (hj' : j' < C.gates.length), n + 1 + j ∈ usedInputs C.gates[j']
    · obtain ⟨j0, hj0, hmem0⟩ := exists_k_reader n f k C heval hnc0 hdep
      have hk_env : ∀ c : Bool, getV (simpRun n k c C).env k.val = .const c := by
        intro c
        unfold simpRun
        rw [runSimpAux_env_prefix n C.gates 0 _ k.val (by simp [initEnv_length]; exact Nat.lt_succ_iff.mp k.isLt)]
        unfold getV initEnv
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]
        simp
      have hge1 : ∀ c : Bool, j0 ∈ (simpRun n k c C).elims := by
        intro c
        have ⟨_, hel, _⟩ := simpRun_at_gate n k c C j0 hj0
        apply hel
        have hprev := simpRun_env_before n k c C j0 k.val hj0 (by omega)
        exact simpGate_const_elim _ _ C.gates[j0] (hC _ (List.getElem_mem hj0)) k.val hmem0 c (hprev.trans (hk_env c))
      have hnc0' : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k false x)) ≠ C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k false y)) := by
        obtain ⟨x, y, hxy⟩ := hnc0; exact ⟨x, y, by rw [heval, heval]; exact hxy⟩
      have hnc1' : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k true x)) ≠ C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k true y)) := by
        obtain ⟨x, y, hxy⟩ := hnc1; exact ⟨x, y, by rw [heval, heval]; exact hxy⟩
      obtain ⟨w0, _, hF0, hsz0, hev0⟩ := simpRun_to_circuit n k false C hC hnc0'
      obtain ⟨w1, _, hF1, hsz1, hev1⟩ := simpRun_to_circuit n k true C hC hnc1'
      have ha0_le : a0 ≤ (Circuit.mk (simpRun n k false C).out w0).size := hlb0 _ hF0 (fun x => by rw [hev0, heval])
      have ha1_le : a1 ≤ (Circuit.mk (simpRun n k true C).out w1).size := hlb1 _ hF1 (fun x => by rw [hev1, heval])
      have hel0_ge1 : 1 ≤ (simpRun n k false C).elims.length := List.length_pos_of_mem (hge1 false)
      have hel1_ge1 : 1 ≤ (simpRun n k true C).elims.length := List.length_pos_of_mem (hge1 true)
      have hg0 := hC _ (List.getElem_mem hj0)
      have hkill2 : ∃ c : Bool, 2 ≤ (simpRun n k c C).elims.length := by
        have hop := hg0.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        have do_kill : ∀ c : Bool,
            ((C.gates[j0].op = .and ∧ c = false) ∨ (C.gates[j0].op = .or ∧ c = true) ∨ C.gates[j0].op = .not) →
            2 ≤ (simpRun n k c C).elims.length := by
          intro c hcond
          have hprev := simpRun_env_before n k c C j0 k.val hj0 (by omega)
          have hkc : getV (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j0)).env k.val = .const c := hprev.trans (hk_env c)
          have ⟨hnone, b', hcb⟩ := simpGate_const_kill (n + (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j0)).out.length) (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j0)).env C.gates[j0] hg0 k.val hmem0 (by
            rcases hcond with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | h1
            · exact Or.inl ⟨h1, hkc⟩
            · exact Or.inr (Or.inl ⟨h1, hkc⟩)
            · exact Or.inr (Or.inr ⟨h1, c, hkc⟩))
          have ⟨heq_v, _, _⟩ := simpRun_at_gate n k c C j0 hj0
          have hnc_c : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)) ≠ C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c y)) := by
            cases c; exact hnc0'; exact hnc1'
          obtain ⟨j1, hj01, hj1, _, hel1⟩ := const_gate_kills_consumer n k c C hC hnc_c hlive j0 hj0 b' (heq_v.trans hcb)
          have hnd := (runSimpAux_elims_props n C.gates 0 ⟨initEnv n k c, [], []⟩ (by simp) (by simp)).2.2
          exact nodup_len_ge2 hnd (hge1 c) hel1 (by omega)
        rcases hop with h | h | h
        · exact ⟨false, do_kill false (Or.inl ⟨h, rfl⟩)⟩
        · exact ⟨true, do_kill true (Or.inr (Or.inl ⟨h, rfl⟩))⟩
        · exact ⟨false, do_kill false (Or.inr (Or.inr h))⟩
      obtain ⟨ck, hck⟩ := hkill2
      have hmin2 : min a0 a1 + 2 ≤ C.size := by
        cases ck <;> omega
      omega
    · push_neg at hlive
      obtain ⟨j, hj, hout, hdead⟩ := hlive
      obtain ⟨C', hFC', hszC', hevC'⟩ := remove_dead_gate (n + 1) C hC j hj hout hdead
      have hpos : 0 < C.size := by simp [Circuit.size]; omega
      have hih := ih C'.size (by omega) C' rfl hFC' (fun x => by rw [hevC' _ (by simp), heval])
      omega

-- Main rigidity proof at size <= b!
theorem rigid_at_b (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ)
    (hnc0 : ∃ x y : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k false x) ≠ f (Fin.insertNth (α := fun _ => Bool) k false y))
    (hnc1 : ∃ x y : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k true x) ≠ f (Fin.insertNth (α := fun _ => Bool) k true y))
    (hdep : ∃ x : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) k false x) ≠ f (Fin.insertNth (α := fun _ => Bool) k true x))
    (hlb0 : ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k false x)) → a0 ≤ C.size)
    (hlb1 : ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k true x)) → a1 ≤ C.size)
    (hrig0 : a1 ≤ a0 → ∀ C : Circuit, FanInTwo C → C.size ≤ a0 → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k false x)) → Monotone2 C)
    (hrig1 : a0 ≤ a1 → ∀ C : Circuit, FanInTwo C → C.size ≤ a1 → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k true x)) → Monotone2 C) :
    ∀ C : Circuit, FanInTwo C → C.size ≤ max (min a0 a1 + 2) (max a0 a1 + 1) →
      (∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) → Monotone2 C := by
  intro C hC hszB heval
  have hgeB := size_ge_b n f k a0 a1 hnc0 hnc1 hdep hlb0 hlb1 C hC heval
  have hlive : ∀ j (hj : j < C.gates.length), C.output = n + 1 + j ∨ ∃ j', j < j' ∧ ∃ (hj' : j' < C.gates.length), n + 1 + j ∈ usedInputs C.gates[j'] := by
    by_contra h
    push_neg at h
    obtain ⟨j, hj, hout, hdead⟩ := h
    obtain ⟨C', hFC', hszC', hevC'⟩ := remove_dead_gate (n + 1) C hC j hj hout hdead
    have hgeC' := size_ge_b n f k a0 a1 hnc0 hnc1 hdep hlb0 hlb1 C' hFC' (fun x => by rw [hevC' _ (by simp), heval])
    have hpos : 0 < C.size := by simp [Circuit.size]; omega
    omega
  -- Suppose C is not Monotone2 -> there exists a NOT gate jn < C.gates.length!
  by_contra hnm
  unfold Monotone2 at hnm
  push_neg at hnm
  obtain ⟨gn, hgn_mem, hgn_bad⟩ := hnm
  obtain ⟨jn, hjn, rfl⟩ := List.getElem_of_mem hgn_mem
  have hjn_not : C.gates[jn].op = .not := by
    have ⟨hop, hlen⟩ := hC _ hgn_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h
    · exfalso; have := hgn_bad (by simp [h]); omega
    · exfalso; have := hgn_bad (by simp [h]); omega
    · exact h
  -- Common helpers for both restrictions c = false and c = true
  obtain ⟨j0, hj0, hmem0⟩ := exists_k_reader n f k C heval hnc0 hdep
  have hk_env : ∀ c : Bool, getV (simpRun n k c C).env k.val = .const c := by
    intro c; unfold simpRun
    rw [runSimpAux_env_prefix n C.gates 0 _ k.val (by simp [initEnv_length]; exact Nat.lt_succ_iff.mp k.isLt)]
    unfold getV initEnv
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]; simp
  have hge1 : ∀ c : Bool, j0 ∈ (simpRun n k c C).elims := by
    intro c
    have ⟨_, hel, _⟩ := simpRun_at_gate n k c C j0 hj0
    apply hel
    have hprev := simpRun_env_before n k c C j0 k.val hj0 (by omega)
    exact simpGate_const_elim _ _ C.gates[j0] (hC _ (List.getElem_mem hj0)) k.val hmem0 c (hprev.trans (hk_env c))
  have hnd : ∀ c : Bool, (simpRun n k c C).elims.Nodup := fun c =>
    (runSimpAux_elims_props n C.gates 0 ⟨initEnv n k c, [], []⟩ (by simp) (by simp)).2.2
  have hnc_c : ∀ c : Bool, ∃ x y : Fin n → Bool,
      C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c x)) ≠
      C.eval (List.ofFn (Fin.insertNth (α := fun _ => Bool) k c y)) := by
    intro c; cases c
    · obtain ⟨x, y, hxy⟩ := hnc0; exact ⟨x, y, by rw [heval, heval]; exact hxy⟩
    · obtain ⟨x, y, hxy⟩ := hnc1; exact ⟨x, y, by rw [heval, heval]; exact hxy⟩
  have hnot_elim_const : ∀ c : Bool, Monotone2 ⟨(simpRun n k c C).out, 0⟩ →
      jn ∈ (simpRun n k c C).elims ∧ ∃ bn, getV (simpRun n k c C).env (n + 1 + jn) = .const bn := by
    intro c hmono
    have ⟨heq_v, hel, hout_m⟩ := simpRun_at_gate n k c C jn hjn
    cases hres : (simpGate (n + (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take jn)).out.length)
        (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take jn)).env C.gates[jn]).1 with
    | none =>
      obtain ⟨bn, hbn⟩ := simpGate_not_none_is_const _ _ C.gates[jn] hjn_not hres
      exact ⟨hel hres, bn, heq_v.trans hbn⟩
    | some g' =>
      have hg'm := hout_m g' hres
      have ⟨_, _, hop'⟩ := simpGate_fanInTwo _ _ _ _ hres
      have hm := (hmono g' hg'm).1
      rw [hop', hjn_not] at hm
      simp at hm
  obtain ⟨w0, _, hF0, hsz0, hev0⟩ := simpRun_to_circuit n k false C hC (hnc_c false)
  obtain ⟨w1, _, hF1, hsz1, hev1⟩ := simpRun_to_circuit n k true C hC (hnc_c true)
  have ha0_le : a0 ≤ (Circuit.mk (simpRun n k false C).out w0).size := hlb0 _ hF0 (fun x => by rw [hev0, heval])
  have ha1_le : a1 ≤ (Circuit.mk (simpRun n k true C).out w1).size := hlb1 _ hF1 (fun x => by rw [hev1, heval])
  have hel0_ge1 : 1 ≤ (simpRun n k false C).elims.length := List.length_pos_of_mem (hge1 false)
  have hel1_ge1 : 1 ≤ (simpRun n k true C).elims.length := List.length_pos_of_mem (hge1 true)
  -- Helper for strict inequality a_other < a_big -> elims on big has length 1, contradiction!
  have hstrict : ∀ (c : Bool) (abig : ℕ),
      (∀ C' : Circuit, FanInTwo C' → C'.size ≤ abig →
        (∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Fin.insertNth (α := fun _ => Bool) k c x)) → Monotone2 C') →
      abig ≤ (Circuit.mk (simpRun n k c C).out (if c then w1 else w0)).size →
      C.size ≤ abig + 1 → False := by
    intro c abig hrig hle hcb
    have hszc : (Circuit.mk (simpRun n k c C).out (if c then w1 else w0)).size + (simpRun n k c C).elims.length = C.size := by
      cases c <;> simp [hsz0, hsz1]
    have hge1c : 1 ≤ (simpRun n k c C).elims.length := List.length_pos_of_mem (hge1 c)
    have hlen1 : (simpRun n k c C).elims.length ≤ 1 := by omega
    have hmono : Monotone2 ⟨(simpRun n k c C).out, 0⟩ := by
      have hm := hrig ⟨(simpRun n k c C).out, if c then w1 else w0⟩
        (by cases c; exact hF0; exact hF1) (by omega)
        (fun x => by cases c; exact (hev0 x).trans (heval _); exact (hev1 x).trans (heval _))
      exact hm
    obtain ⟨hjn_el, bn, hbn⟩ := hnot_elim_const c hmono
    obtain ⟨jc, hjnc, _, _, hjc_el⟩ := const_gate_kills_consumer n k c C hC (hnc_c c) hlive jn hjn bn hbn
    have hge2 := nodup_len_ge2 (hnd c) hjn_el hjc_el (by omega)
    omega
  -- Split on a1 < a0, a0 < a1, a0 = a1!
  by_cases hlt01 : a1 < a0
  · exact hstrict false a0 (hrig0 (by omega)) ha0_le (by omega)
  · by_cases hlt10 : a0 < a1
    · exact hstrict true a1 (hrig1 (by omega)) ha1_le (by omega)
    · -- a0 = a1! So b = a0 + 2 and BOTH f0 and f1 are rigid at a0!
      have heq : a0 = a1 := by omega
      have hCeq : C.size = a0 + 2 := by omega
      have hg0 := hC _ (List.getElem_mem hj0)
      have hop0 := hg0.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop0
      -- Helper: if c kills j0 to const b', and j0 is NOT a NOT gate, we get >= 3 elims -> False!
      have hkill_non_not : ∀ c : Bool, C.gates[j0].op ≠ .not →
          ((C.gates[j0].op = .and ∧ c = false) ∨ (C.gates[j0].op = .or ∧ c = true)) → False := by
        intro c hne_not hcond
        have hprev := simpRun_env_before n k c C j0 k.val hj0 (by omega)
        have hkc := hprev.trans (hk_env c)
        have ⟨_, b', hcb⟩ := simpGate_const_kill (n + (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j0)).out.length) (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j0)).env C.gates[j0] hg0 k.val hmem0 (by
          rcases hcond with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · exact Or.inl ⟨h1, hkc⟩
          · exact Or.inr (Or.inl ⟨h1, hkc⟩))
        have ⟨heq_v, _, _⟩ := simpRun_at_gate n k c C j0 hj0
        obtain ⟨j1, hj01, hj1, _, hel1⟩ := const_gate_kills_consumer n k c C hC (hnc_c c) hlive j0 hj0 b' (heq_v.trans hcb)
        have hge2 := nodup_len_ge2 (hnd c) (hge1 c) hel1 (by omega)
        have hszc : (Circuit.mk (simpRun n k c C).out (if c then w1 else w0)).size + (simpRun n k c C).elims.length = C.size := by
          cases c <;> simp [hsz0, hsz1]
        have hac : a0 ≤ (Circuit.mk (simpRun n k c C).out (if c then w1 else w0)).size := by
          cases c; exact ha0_le; omega
        have hlen2 : (simpRun n k c C).elims.length ≤ 2 := by omega
        have hmono : Monotone2 ⟨(simpRun n k c C).out, 0⟩ := by
          cases c
          · exact hrig0 (by omega) ⟨(simpRun n k false C).out, w0⟩ hF0 (by omega) (fun x => (hev0 x).trans (heval _))
          · exact hrig1 (by omega) ⟨(simpRun n k true C).out, w1⟩ hF1 (by omega) (fun x => (hev1 x).trans (heval _))
        obtain ⟨hjn_el, bn, hbn⟩ := hnot_elim_const c hmono
        obtain ⟨j2, hjn2, _, _, hj2_el⟩ := const_gate_kills_consumer n k c C hC (hnc_c c) hlive jn hjn bn hbn
        have hjn_ne_j0 : jn ≠ j0 := fun h => hne_not (h ▸ hjn_not)
        rcases nodup_mem_of_len2 (hnd c) hlen2 (hge1 c) hel1 hjn_el (by omega) with rfl | rfl
        · exact hjn_ne_j0 rfl
        · -- jn = j1! So j0 < j1 = jn < j2 -> 3 distinct elims {j0, j1, j2}!
          have hge3 := nodup_len_ge3 (hnd c) (hge1 c) hel1 hj2_el (by omega) (by omega) (by omega)
          omega
      rcases hop0 with h | h | h
      · exact hkill_non_not false (by rw [h]; intro hc; cases hc) (Or.inl ⟨h, rfl⟩)
      · exact hkill_non_not true (by rw [h]; intro hc; cases hc) (Or.inr ⟨h, rfl⟩)
      · -- C.gates[j0].op = .not! It is const (!c) under BOTH c = false and c = true!
        -- Take its live consumer j1 > j0!
        have hconst_j0 : ∀ c : Bool, getV (simpRun n k c C).env (n + 1 + j0) = .const (!c) := by
          intro c
          have ⟨heq_v, _, _⟩ := simpRun_at_gate n k c C j0 hj0
          have hprev := simpRun_env_before n k c C j0 k.val hj0 (by omega)
          have hkc := hprev.trans (hk_env c)
          rw [heq_v]
          simp only [usedInputs, h] at hmem0
          cases hin : C.gates[j0].inputs with
          | nil => simp [hin] at hmem0
          | cons a tl =>
            simp only [hin, List.mem_cons, List.not_mem_nil, or_false] at hmem0
            subst hmem0
            simp [simpGate, h, hin, hkc]
        obtain ⟨j1, hj01, hj1, hmem1, _⟩ := const_gate_kills_consumer n k false C hC (hnc_c false) hlive j0 hj0 true (hconst_j0 false)
        have hg1 := hC _ (List.getElem_mem hj1)
        have hop1 := hg1.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop1
        -- Pick c so that !c kills j1 to a const -> then j1's live consumer j2 > j1 is a 3rd elim!
        have hkill3 : ∀ c : Bool,
            ((C.gates[j1].op = .and ∧ c = true) ∨ (C.gates[j1].op = .or ∧ c = false) ∨ C.gates[j1].op = .not) → False := by
          intro c hcond
          have hprev1 := simpRun_env_before n k c C j1 (n + 1 + j0) hj1 (by omega)
          have hcj0 : getV (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j1)).env (n + 1 + j0) = .const (!c) :=
            hprev1.trans (hconst_j0 c)
          have ⟨hnone1, b1, hcb1⟩ := simpGate_const_kill (n + (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j1)).out.length) (runSimpAux n 0 ⟨initEnv n k c, [], []⟩ (C.gates.take j1)).env C.gates[j1] hg1 (n + 1 + j0) hmem1 (by
            rcases hcond with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | h1
            · exact Or.inl ⟨h1, hcj0⟩
            · exact Or.inr (Or.inl ⟨h1, hcj0⟩)
            · exact Or.inr (Or.inr ⟨h1, !c, hcj0⟩))
          have ⟨heq_v1, hel1_fn, _⟩ := simpRun_at_gate n k c C j1 hj1
          have hel1 : j1 ∈ (simpRun n k c C).elims := hel1_fn hnone1
          obtain ⟨j2, hj12, _, _, hel2⟩ := const_gate_kills_consumer n k c C hC (hnc_c c) hlive j1 hj1 b1 (heq_v1.trans hcb1)
          have hge3 := nodup_len_ge3 (hnd c) (hge1 c) hel1 hel2 (by omega) (by omega) (by omega)
          cases c <;> omega
        rcases hop1 with h1 | h1 | h1
        · exact hkill3 true (Or.inl ⟨h1, rfl⟩)
        · exact hkill3 false (Or.inr (Or.inl ⟨h1, rfl⟩))
        · exact hkill3 false (Or.inr (Or.inr h1))

end PEqualNP.Outside.L_lib_7723

theorem PEqualNP.Outside.L_lib_7723 :
  ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ),
    let f0 : (Fin n → Bool) → Bool := fun x => f (Fin.insertNth (α := fun _ => Bool) k false x);
    let f1 : (Fin n → Bool) → Bool := fun x => f (Fin.insertNth (α := fun _ => Bool) k true x);
    let b : ℕ := max (min a0 a1 + 2) (max a0 a1 + 1);
    (∃ x y : Fin n → Bool, f0 x ≠ f0 y) →
    (∃ x y : Fin n → Bool, f1 x ≠ f1 y) →
    (∃ x : Fin n → Bool, f0 x ≠ f1 x) →
    (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f0 x) → a0 ≤ C.size) →
    (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f1 x) → a1 ≤ C.size) →
    (a1 ≤ a0 → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ a0 →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f0 x) →
      PEqualNP.MetaComplexity.Monotone2 C) →
    (a0 ≤ a1 → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ a1 →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f1 x) →
      PEqualNP.MetaComplexity.Monotone2 C) →
    (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ b →
      (∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) →
      PEqualNP.MetaComplexity.Monotone2 C) ∧
    ((∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ b + 1 ∧ ∀ x : Fin (n + 1) → Bool, M.eval (List.ofFn x) = f x) →
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (n + 1) f s →
      ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
        M.size ≤ s ∧ ∀ x : Fin (n + 1) → Bool, M.eval (List.ofFn x) = f x) := by
  intro n f k a0 a1 f0 f1 b hnc0 hnc1 hdep hlb0 hlb1 hrig0 hrig1
  have hrig := PEqualNP.Outside.L_lib_7723.rigid_at_b n f k a0 a1 hnc0 hnc1 hdep hlb0 hlb1 hrig0 hrig1
  refine ⟨hrig, ?_⟩
  rintro ⟨M, hMm, hMsz, hMev⟩ s ⟨C, hFC, hCsz, hCev⟩
  by_cases hs : s ≤ b
  · exact ⟨C, hrig C hFC (le_trans hCsz hs) hCev, hCsz, hCev⟩
  · exact ⟨M, hMm, le_trans hMsz (by omega), hMev⟩
