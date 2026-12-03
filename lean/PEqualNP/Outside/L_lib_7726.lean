import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7726

open PEqualNP.UniformTemplate

theorem iter_add (n r m : Nat) (rules : List Rule) (a b : Nat) (s : List Nat) :
    iter n r m rules (a + b) s = iter n r m rules b (iter n r m rules a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.succ_add, iter, ih]
    rfl

theorem iter_fixed (n r m : Nat) (rules : List Rule) (s : List Nat)
    (h : UniformTemplate.round n r m rules s = s) : ∀ k, iter n r m rules k s = s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, h, ih]

def rowM (k : Nat) : Nat := 511 <<< (9 * k)
def colBase : Nat :=
  1 + (1 <<< 9) + (1 <<< 18) + (1 <<< 27) + (1 <<< 36) + (1 <<< 45) + (1 <<< 54) + (1 <<< 63) + (1 <<< 72)
def colM (k : Nat) : Nat := colBase <<< k

def fastEx1 (w : Nat) : Nat :=
  (if w &&& rowM 0 != 0 then rowM 0 else 0) |||
  (if w &&& rowM 1 != 0 then rowM 1 else 0) |||
  (if w &&& rowM 2 != 0 then rowM 2 else 0) |||
  (if w &&& rowM 3 != 0 then rowM 3 else 0) |||
  (if w &&& rowM 4 != 0 then rowM 4 else 0) |||
  (if w &&& rowM 5 != 0 then rowM 5 else 0) |||
  (if w &&& rowM 6 != 0 then rowM 6 else 0) |||
  (if w &&& rowM 7 != 0 then rowM 7 else 0) |||
  (if w &&& rowM 8 != 0 then rowM 8 else 0)

def fastEx2 (w : Nat) : Nat :=
  (if w &&& colM 0 != 0 then colM 0 else 0) |||
  (if w &&& colM 1 != 0 then colM 1 else 0) |||
  (if w &&& colM 2 != 0 then colM 2 else 0) |||
  (if w &&& colM 3 != 0 then colM 3 else 0) |||
  (if w &&& colM 4 != 0 then colM 4 else 0) |||
  (if w &&& colM 5 != 0 then colM 5 else 0) |||
  (if w &&& colM 6 != 0 then colM 6 else 0) |||
  (if w &&& colM 7 != 0 then colM 7 else 0) |||
  (if w &&& colM 8 != 0 then colM 8 else 0)

theorem testBit_maskOf_aux (p : Nat → Bool) :
    ∀ (l : List Nat) (acc i : Nat),
      (l.foldl (fun a t => if p t then a ||| (1 <<< t) else a) acc).testBit i =
      (acc.testBit i || l.any (fun t => p t && (t == i))) := by
  intro l
  induction l with
  | nil => intro acc i; simp
  | cons x xs ih =>
    intro acc i
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hxi : x = i
      · subst hxi; simp
      · have h1 : (x == i) = false := beq_false_of_ne hxi
        have h2 : (decide (x ≤ i) && Nat.testBit 1 (i - x)) = false := by
          by_cases hle : x ≤ i
          · have h1lt : 1 < 2 ^ (i - x) := by
              have hge : 1 ≤ i - x := by omega
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (i - x) := Nat.pow_le_pow_right (by decide) hge
            simp [hle, Nat.testBit_lt_two_pow h1lt]
          · simp [hle]
        simp [h1, h2]
    · simp [hpx]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (i : Nat) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hi : i < N
  · simp only [hi, decide_true, Bool.true_and]
    cases hpi : p i
    · simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      rintro t _ ⟨ht, rfl⟩
      rw [hpi] at ht; exact Bool.false_ne_true ht
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      exact ⟨i, hi, hpi, rfl⟩
  · simp only [hi, decide_false, Bool.false_and, List.any_eq_false, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    rintro t ht ⟨_, rfl⟩
    exact hi ht

theorem band_ne_zero_iff (a b : Nat) : (a &&& b != 0) = true ↔ ∃ j, a.testBit j = true ∧ b.testBit j = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    apply Classical.byContradiction; intro hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit j
    · rfl
    · cases hb : b.testBit j
      · rfl
      · exfalso; exact hall ⟨j, ha, hb⟩
  · rintro ⟨j, ha, hb⟩ h0
    have := congrArg (fun x => x.testBit j) h0
    rw [Nat.testBit_and, ha, hb, Nat.zero_testBit] at this
    exact Bool.noConfusion this

theorem rowM_testBit (k j : Nat) (hk : k < 9) :
    (rowM k).testBit j = decide (9 * k ≤ j ∧ j < 9 * k + 9) := by
  unfold rowM
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : 9 * k ≤ j
  · simp only [h1, decide_true, Bool.true_and, true_and]
    by_cases h2 : j < 9 * k + 9
    · have : j - 9 * k < 9 := by omega
      simp only [h2, decide_true]
      revert this
      generalize j - 9 * k = d
      intro hd
      have : ∀ d : Fin 9, (511 : Nat).testBit d.val = true := by decide
      exact this ⟨d, hd⟩
    · have hge9 : 9 ≤ j - 9 * k := by omega
      simp only [h2, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (511 : Nat) < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hge9))
  · simp [h1]

theorem colM_testBit (k j : Nat) (hk : k < 9) :
    (colM k).testBit j = decide (j < 81 ∧ j % 9 = k) := by
  by_cases hj : j < 81
  · have hcheck : ∀ (k : Fin 9) (j : Fin 81), (colM k.val).testBit j.val = decide (j.val < 81 ∧ j.val % 9 = k.val) := by
      decide +kernel
    exact hcheck ⟨k, hk⟩ ⟨j, hj⟩
  · simp only [hj, false_and, decide_false]
    have hlt : colM k < 2 ^ 81 := by
      have : ∀ k : Fin 9, colM k.val < 2 ^ 81 := by decide
      exact this ⟨k, hk⟩
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem fastEx1_eq (w : Nat) :
    fastEx1 w = maskOf 81 (fun t => (List.range 9).any fun v => w.testBit (setDig 9 t 1 v)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOf]
  unfold fastEx1
  simp only [Nat.testBit_or]
  by_cases hj : j < 81
  · simp only [hj, decide_true, Bool.true_and]
    have hk : j / 9 < 9 := by omega
    have hset : ∀ v < 9, setDig 9 j 1 v = 9 * (j / 9) + v := by
      intro v _; unfold setDig dig; simp; omega
    have hterm : ∀ k < 9, (if w &&& rowM k != 0 then rowM k else 0).testBit j =
        (decide (j / 9 = k) && (List.range 9).any (fun v => w.testBit (setDig 9 j 1 v))) := by
      intro k hk9
      by_cases heq : j / 9 = k
      · subst heq
        simp only [decide_true, Bool.true_and]
        have hrm : (rowM (j / 9)).testBit j = true := by
          rw [rowM_testBit _ _ hk]; simp; omega
        by_cases hnz : (w &&& rowM (j / 9) != 0) = true
        · simp only [hnz, ↓reduceIte, hrm]
          obtain ⟨u, huw, hur⟩ := (band_ne_zero_iff w (rowM (j / 9))).mp hnz
          rw [rowM_testBit _ _ hk] at hur
          have hu1 : 9 * (j / 9) ≤ u ∧ u < 9 * (j / 9) + 9 := of_decide_eq_true hur
          symm; rw [List.any_eq_true]
          refine ⟨u - 9 * (j / 9), List.mem_range.mpr (by omega), ?_⟩
          rw [hset _ (by omega)]
          have hu2 : 9 * (j / 9) + (u - 9 * (j / 9)) = u := by omega
          rw [hu2]; exact huw
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          symm; rw [List.any_eq_false]
          intro v hv; have hv9 := List.mem_range.mp hv
          cases hwv : w.testBit (setDig 9 j 1 v)
          · exact Bool.false_ne_true
          · exfalso; apply hnz; rw [band_ne_zero_iff]
            refine ⟨setDig 9 j 1 v, hwv, ?_⟩
            rw [rowM_testBit _ _ hk, hset v hv9]; simp; omega
      · simp only [heq, decide_false, Bool.false_and]
        have hrm : (rowM k).testBit j = false := by
          rw [rowM_testBit _ _ hk9]; simp; omega
        split <;> simp [hrm]
    rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
        hterm 4 (by decide), hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide),
        hterm 8 (by decide)]
    have hdiv : j / 9 = 0 ∨ j / 9 = 1 ∨ j / 9 = 2 ∨ j / 9 = 3 ∨ j / 9 = 4 ∨
                j / 9 = 5 ∨ j / 9 = 6 ∨ j / 9 = 7 ∨ j / 9 = 8 := by omega
    rcases hdiv with h | h | h | h | h | h | h | h | h <;> simp [h]
  · simp only [hj, decide_false, Bool.false_and]
    have h0 : ∀ k < 9, (if w &&& rowM k != 0 then rowM k else 0).testBit j = false := by
      intro k hk9; split
      · rw [rowM_testBit _ _ hk9]; simp; omega
      · exact Nat.zero_testBit j
    rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
        h0 4 (by decide), h0 5 (by decide), h0 6 (by decide), h0 7 (by decide), h0 8 (by decide)]; rfl

theorem fastEx2_eq (w : Nat) :
    fastEx2 w = maskOf 81 (fun t => (List.range 9).any fun v => w.testBit (setDig 9 t 2 v)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOf]
  unfold fastEx2
  simp only [Nat.testBit_or]
  by_cases hj : j < 81
  · simp only [hj, decide_true, Bool.true_and]
    have hk : j % 9 < 9 := Nat.mod_lt j (by decide)
    have hset : ∀ v < 9, setDig 9 j 2 v = j % 9 + 9 * v := by
      intro v _; unfold setDig dig; simp; omega
    have hterm : ∀ k < 9, (if w &&& colM k != 0 then colM k else 0).testBit j =
        (decide (j % 9 = k) && (List.range 9).any (fun v => w.testBit (setDig 9 j 2 v))) := by
      intro k hk9
      by_cases heq : j % 9 = k
      · subst heq
        simp only [decide_true, Bool.true_and]
        have hcm : (colM (j % 9)).testBit j = true := by
          rw [colM_testBit _ _ hk]; simp [hj]
        by_cases hnz : (w &&& colM (j % 9) != 0) = true
        · simp only [hnz, ↓reduceIte, hcm]
          obtain ⟨u, huw, huc⟩ := (band_ne_zero_iff w (colM (j % 9))).mp hnz
          rw [colM_testBit _ _ hk] at huc
          have hu1 : u < 81 ∧ u % 9 = j % 9 := of_decide_eq_true huc
          symm; rw [List.any_eq_true]
          refine ⟨u / 9, List.mem_range.mpr (by omega), ?_⟩
          rw [hset _ (by omega)]
          have hu2 : j % 9 + 9 * (u / 9) = u := by omega
          rw [hu2]; exact huw
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          symm; rw [List.any_eq_false]
          intro v hv; have hv9 := List.mem_range.mp hv
          cases hwv : w.testBit (setDig 9 j 2 v)
          · exact Bool.false_ne_true
          · exfalso; apply hnz; rw [band_ne_zero_iff]
            refine ⟨setDig 9 j 2 v, hwv, ?_⟩
            rw [colM_testBit _ _ hk, hset v hv9]; simp; omega
      · simp only [heq, decide_false, Bool.false_and]
        have hcm : (colM k).testBit j = false := by
          rw [colM_testBit _ _ hk9]; simp [hj, heq]
        split <;> simp [hcm]
    rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
        hterm 4 (by decide), hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide),
        hterm 8 (by decide)]
    have hmod : j % 9 = 0 ∨ j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 3 ∨ j % 9 = 4 ∨
                j % 9 = 5 ∨ j % 9 = 6 ∨ j % 9 = 7 ∨ j % 9 = 8 := by omega
    rcases hmod with h | h | h | h | h | h | h | h | h <;> simp [h]
  · simp only [hj, decide_false, Bool.false_and]
    have h0 : ∀ k < 9, (if w &&& colM k != 0 then colM k else 0).testBit j = false := by
      intro k hk9; split
      · rw [colM_testBit _ _ hk9]; simp [hj]
      · exact Nat.zero_testBit j
    rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
        h0 4 (by decide), h0 5 (by decide), h0 6 (by decide), h0 7 (by decide), h0 8 (by decide)]; rfl

def full81 : Nat := 2 ^ 81 - 1

def fastEval (mE mEq mLt : Nat) (prv cur : List Nat) : Rule → Nat
  | .E 1 2 => mE
  | .eq 1 2 => mEq
  | .lt 2 1 => mLt
  | .and i k => getRel cur i &&& getRel cur k
  | .or i k => getRel cur i ||| getRel cur k
  | .not i => full81 ^^^ getRel cur i
  | .ex 1 i => fastEx1 (getRel cur i)
  | .ex 2 i => fastEx2 (getRel cur i)
  | .prev i => getRel prv i
  | rl => evalRule 9 2 0 prv cur rl

def okRule : Rule → Bool
  | .E 1 2 => true
  | .eq 1 2 => true
  | .lt 2 1 => true
  | .and _ _ => true
  | .or _ _ => true
  | .not _ => true
  | .ex 1 _ => true
  | .ex 2 _ => true
  | .prev _ => true
  | _ => false

theorem fastEval_eq (m mE mEq mLt : Nat)
    (hE : mE = maskOf 81 (fun t => adj m (dig 9 t 1) (dig 9 t 2)))
    (hEq : mEq = maskOf 81 (fun t => dig 9 t 1 == dig 9 t 2))
    (hLt : mLt = maskOf 81 (fun t => decide (dig 9 t 2 < dig 9 t 1)))
    (prv cur : List Nat) (rl : Rule) (hok : okRule rl = true) :
    evalRule 9 2 m prv cur rl = fastEval mE mEq mLt prv cur rl := by
  cases rl with
  | E a b =>
    cases a with | zero => simp [okRule] at hok | succ a' =>
    cases a' with | succ _ => simp [okRule] at hok | zero =>
    cases b with | zero => simp [okRule] at hok | succ b' =>
    cases b' with | zero => simp [okRule] at hok | succ b'' =>
    cases b'' with | succ _ => simp [okRule] at hok | zero =>
    exact hE.symm
  | eq a b =>
    cases a with | zero => simp [okRule] at hok | succ a' =>
    cases a' with | succ _ => simp [okRule] at hok | zero =>
    cases b with | zero => simp [okRule] at hok | succ b' =>
    cases b' with | zero => simp [okRule] at hok | succ b'' =>
    cases b'' with | succ _ => simp [okRule] at hok | zero =>
    exact hEq.symm
  | lt a b =>
    cases a with | zero => simp [okRule] at hok | succ a' =>
    cases a' with | zero => simp [okRule] at hok | succ a'' =>
    cases a'' with | succ _ => simp [okRule] at hok | zero =>
    cases b with | zero => simp [okRule] at hok | succ b' =>
    cases b' with | succ _ => simp [okRule] at hok | zero =>
    exact hLt.symm
  | and i k => rfl
  | or i k => rfl
  | not i => rfl
  | prev i => rfl
  | ex a i =>
    cases a with | zero => simp [okRule] at hok | succ a' =>
    cases a' with
    | zero => exact (fastEx1_eq _).symm
    | succ a'' =>
      cases a'' with
      | zero => exact (fastEx2_eq _).symm
      | succ _ => simp [okRule] at hok

def fastRound (mE mEq mLt : Nat) (rules : List Rule) (prv : List Nat) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [fastEval mE mEq mLt prv cur rl]) []

theorem fastRound_eq (m mE mEq mLt : Nat)
    (hE : mE = maskOf 81 (fun t => adj m (dig 9 t 1) (dig 9 t 2)))
    (hEq : mEq = maskOf 81 (fun t => dig 9 t 1 == dig 9 t 2))
    (hLt : mLt = maskOf 81 (fun t => decide (dig 9 t 2 < dig 9 t 1)))
    (rules : List Rule) (hok : rules.all okRule = true) (prv : List Nat) :
    UniformTemplate.round 9 2 m rules prv = fastRound mE mEq mLt rules prv := by
  unfold UniformTemplate.round fastRound
  have hfold : ∀ (rs : List Rule) (acc : List Nat), rs.all okRule = true →
      rs.foldl (fun cur rl => cur ++ [evalRule 9 2 m prv cur rl]) acc =
      rs.foldl (fun cur rl => cur ++ [fastEval mE mEq mLt prv cur rl]) acc := by
    intro rs
    induction rs with
    | nil => intro acc _; rfl
    | cons r rs ih =>
      intro acc ha
      simp only [List.all_cons, Bool.and_eq_true] at ha
      simp only [List.foldl_cons]
      rw [fastEval_eq m mE mEq mLt hE hEq hLt prv acc r ha.1]
      exact ih _ ha.2
  exact hfold rules [] hok

def fastIter (mE mEq mLt : Nat) (rules : List Rule) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => fastIter mE mEq mLt rules k (fastRound mE mEq mLt rules s)

theorem fastIter_eq (m mE mEq mLt : Nat)
    (hE : mE = maskOf 81 (fun t => adj m (dig 9 t 1) (dig 9 t 2)))
    (hEq : mEq = maskOf 81 (fun t => dig 9 t 1 == dig 9 t 2))
    (hLt : mLt = maskOf 81 (fun t => decide (dig 9 t 2 < dig 9 t 1)))
    (rules : List Rule) (hok : rules.all okRule = true) :
    ∀ k s, iter 9 2 m rules k s = fastIter mE mEq mLt rules k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    simp only [iter, fastIter, fastRound_eq m mE mEq mLt hE hEq hLt rules hok s]
    exact ih _



def getRelRev (len : Nat) (rev : List Nat) (i : Nat) : Nat :=
  if i - 1 < len then rev.getD (len - 1 - (i - 1)) 0 else 0

theorem getRel_reverse (rev : List Nat) (i : Nat) :
    getRel rev.reverse i = getRelRev rev.length rev i := by
  unfold getRel getRelRev
  by_cases hi : i - 1 < rev.length
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    have h1 : i - 1 < rev.reverse.length := by simp; omega
    have h2 : rev.length - 1 - (i - 1) < rev.length := by omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp only [Option.getD_some, List.getElem_reverse]
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD]
    have hge : rev.reverse.length ≤ i - 1 := by simp; omega
    rw [List.getElem?_eq_none hge]; rfl

def fastEvalRev (mE mEq mLt : Nat) (prv : List Nat) (len : Nat) (rev : List Nat) : Rule → Nat
  | .E 1 2 => mE
  | .eq 1 2 => mEq
  | .lt 2 1 => mLt
  | .and i k => getRelRev len rev i &&& getRelRev len rev k
  | .or i k => getRelRev len rev i ||| getRelRev len rev k
  | .not i => full81 ^^^ getRelRev len rev i
  | .ex 1 i => fastEx1 (getRelRev len rev i)
  | .ex 2 i => fastEx2 (getRelRev len rev i)
  | .prev i => getRel prv i
  | rl => evalRule 9 2 0 prv rev.reverse rl

theorem fastEvalRev_eq (mE mEq mLt : Nat) (prv rev : List Nat) (rl : Rule) :
    fastEval mE mEq mLt prv rev.reverse rl = fastEvalRev mE mEq mLt prv rev.length rev rl := by
  cases rl <;> simp only [fastEval, fastEvalRev, getRel_reverse]

def fastRoundRev (mE mEq mLt : Nat) (prv : List Nat) : List Rule → Nat → List Nat → List Nat
  | [], _, rev => rev
  | rl :: rs, len, rev => fastRoundRev mE mEq mLt prv rs (len + 1) (fastEvalRev mE mEq mLt prv len rev rl :: rev)

theorem fastRoundRev_len (mE mEq mLt : Nat) (prv : List Nat) :
    ∀ rs len rev, (fastRoundRev mE mEq mLt prv rs len rev).length = rev.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro len rev; simp [fastRoundRev]
  | cons r rs ih => intro len rev; simp only [fastRoundRev, ih, List.length_cons]; omega

theorem fastRoundRev_eq (mE mEq mLt : Nat) (prv : List Nat) :
    ∀ rs rev,
      rs.foldl (fun cur rl => cur ++ [fastEval mE mEq mLt prv cur rl]) rev.reverse =
      (fastRoundRev mE mEq mLt prv rs rev.length rev).reverse := by
  intro rs
  induction rs with
  | nil => intro rev; rfl
  | cons r rs ih =>
    intro rev
    simp only [List.foldl_cons, fastRoundRev]
    rw [fastEvalRev_eq]
    have hrev : rev.reverse ++ [fastEvalRev mE mEq mLt prv rev.length rev r] =
                (fastEvalRev mE mEq mLt prv rev.length rev r :: rev).reverse := by
      simp [List.reverse_cons]
    rw [hrev]
    exact ih (fastEvalRev mE mEq mLt prv rev.length rev r :: rev)


def fastStep (mE mEq mLt : Nat) (rules : List Rule) (prv : List Nat) : List Nat :=
  (fastRoundRev mE mEq mLt prv rules 0 []).reverse

theorem fastStep_eq (mE mEq mLt : Nat) (rules : List Rule) (prv : List Nat) :
    fastRound mE mEq mLt rules prv = fastStep mE mEq mLt rules prv :=
  fastRoundRev_eq mE mEq mLt prv rules []

def fastIterStep (mE mEq mLt : Nat) (rules : List Rule) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => fastIterStep mE mEq mLt rules k (fastStep mE mEq mLt rules s)

theorem fastIterStep_eq (mE mEq mLt : Nat) (rules : List Rule) :
    ∀ k s, fastIter mE mEq mLt rules k s = fastIterStep mE mEq mLt rules k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; simp only [fastIter, fastIterStep, fastStep_eq, ih]

theorem fastIterStep_add (mE mEq mLt : Nat) (rules : List Rule) (a b : Nat) (s : List Nat) :
    fastIterStep mE mEq mLt rules (a + b) s = fastIterStep mE mEq mLt rules b (fastIterStep mE mEq mLt rules a s) := by
  induction a generalizing s with
  | zero => simp [fastIterStep]
  | succ k ih => rw [Nat.succ_add, fastIterStep, ih]; rfl

theorem fastIterStep_fixed (mE mEq mLt : Nat) (rules : List Rule) (s : List Nat)
    (h : fastStep mE mEq mLt rules s = s) : ∀ k, fastIterStep mE mEq mLt rules k s = s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [fastIterStep, h, ih]

theorem answer_of_fastStepFix (m mE mEq mLt k : Nat) (rules : List Rule) (ans : Bool)
    (hE : mE = maskOf 81 (fun t => adj m (dig 9 t 1) (dig 9 t 2)))
    (hEq : mEq = maskOf 81 (fun t => dig 9 t 1 == dig 9 t 2))
    (hLt : mLt = maskOf 81 (fun t => decide (dig 9 t 2 < dig 9 t 1)))
    (hok : rules.all okRule = true)
    (hle : k ≤ rules.length * 81)
    (hcheck : (let s := fastIterStep mE mEq mLt rules k (rules.map fun _ => 0)
               (fastStep mE mEq mLt rules s == s) && ((getRel s rules.length == full81) == ans)) = true) :
    answer 9 2 m rules = ans := by
  dsimp only at hcheck
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcheck
  unfold answer
  rw [fastIter_eq m mE mEq mLt hE hEq hLt rules hok, fastIterStep_eq]
  have hsplit : rules.length * 9 ^ 2 = k + (rules.length * 81 - k) := by omega
  rw [hsplit, fastIterStep_add, fastIterStep_fixed mE mEq mLt rules _ hcheck.1]
  exact hcheck.2

end PEqualNP.Outside.L_lib_7726

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_7726 :
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]; let c : List Nat := [0,1,1,2,2,2,0,0,1]; let s := fun v : Nat => if v = 5 then 6 else if v = 6 then 5 else v; PEqualNP.UniformTemplate.answer 9 2 58046486794 T = false ∧ PEqualNP.UniformTemplate.answer 9 2 49456298250 T = true ∧ ((List.range 9).all (fun u => (List.range 9).all (fun v => !(PEqualNP.UniformTemplate.adj 58046486794 u v) || c.getD u 3 != c.getD v 3)) = true ∧ (List.range 9).all (fun u => (List.range 9).all (fun v => PEqualNP.UniformTemplate.adj 58046486794 u v == PEqualNP.UniformTemplate.adj 49456298250 (s u) (s v))) = true) := by
  dsimp only
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · exact PEqualNP.Outside.L_lib_7726.answer_of_fastStepFix 58046486794 1022674487540363225841676 1210107565283851686118401 2368116566113212692990 45 _ false
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_7726.answer_of_fastStepFix 49456298250 871554013575998012243980 1210107565283851686118401 2368116566113212692990 41 _ true
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel)

