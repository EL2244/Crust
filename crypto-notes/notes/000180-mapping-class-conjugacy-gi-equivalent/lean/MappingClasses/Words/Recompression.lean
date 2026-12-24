import MappingClasses.Words.Rounds

/-!
# A canonical program for every word

Replace a word by the word of its runs, and repeat. The length is halved in each round, so soon at most one letter is
left. The alphabets of all the rounds then make up a program for the word. It depends on the word alone, and yet it can
be computed in polynomial time from any other program for it. This is a variant of Jeż's recompression, and it contains
Plandowski's theorem that compressed words can be compared in polynomial time.
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace StraightLine

variable {α : Type*} {e : α → Tree} {ι β : Type}

/-! ## From alphabets to a program

The register `(k, j, b)` is to hold `2 ^ b` copies of what the `j`-th letter of round `k` stands for. -/

/-- The registers of a canonical program. -/
abbrev Register : Type := ℕ × ℕ × ℕ

section
variable (N H : ℕ) (t : List β) (tables : List (List Run))

/-- The run with the description `r`, if its letters are less than `N` and its length is less than `2 ^ H`. -/
def unpack (r : Run) : List ℕ := (List.range N).flatMap fun j => List.replicate ((r.2.2.getD j ⟨0⟩).val % 2 ^ H) j

/-- A phrase for a run in the letters of round `k`. -/
def runPhrase (k : ℕ) (r : Run) : Phrase Register β := (List.range N).flatMap fun j =>
  ((List.range H).filter fun b => (r.2.2.getD j ⟨0⟩).val.testBit b).map fun b => .inl (k, j, b)

/-- The rule of a register, where `t` is the first alphabet and `tables` lists the later ones. -/
def ruleOf (i : Register) : Phrase Register β :=
  if i.2.2 ≠ 0 then [.inl (i.1, i.2.1, i.2.2 - 1), .inl (i.1, i.2.1, i.2.2 - 1)]
  else if i.1 = 0 then t[i.2.1]?.toList.map .inr
  else (tables.getD (i.1 - 1) [])[i.2.1]?.toList.flatMap (runPhrase N H (i.1 - 1))

/-- The registers that `H` rounds need. -/
def allRegisters : List Register :=
  (List.range (H + 1)).flatMap fun k => (List.range N).flatMap fun j => (List.range H).map fun b => (k, j, b)

/-- A program for what the letters of the last alphabet stand for. -/
def assemble : Program Register β :=
  (passes (allRegisters N H) (ruleOf N H t tables), (tables.getD H []).flatMap (runPhrase N H H))

/-- What the `j`-th letter of round `k` stands for. -/
def meaning : (k j : ℕ) → List β
  | 0, j => t[j]?.toList
  | k + 1, j => ((tables.getD k [])[j]?.toList.flatMap (unpack N H)).flatMap (meaning k)

theorem spell_flatMap {γ : Type} (val : ι → List β) (l : List γ) (f : γ → Phrase ι β) :
    spell val (l.flatMap f) = l.flatMap fun x => spell val (f x) := List.flatMap_assoc

theorem spell_runPhrase (E : ℕ → ℕ → List β) (k : ℕ) (l : List Run) :
    spell (fun i : Register => (List.replicate (2 ^ i.2.2) i.2.1).flatMap (E i.1)) (l.flatMap (runPhrase N H k)) =
      (l.flatMap (unpack N H)).flatMap (E k) := by
  simp only [runPhrase, unpack, spell_flatMap, List.flatMap_assoc]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun j _ => ?_
  generalize (r.2.2.getD j ⟨0⟩).val = n
  induction H with
  | zero => simp [Nat.mod_one]
  | succ H ih =>
    rw [List.range_succ, List.filter_append, List.map_append, spell_append, ih, Nat.mod_pow_succ,
      ← List.replicate_append_replicate, List.flatMap_append]
    obtain h | h := Nat.mod_two_eq_zero_or_one (n / 2 ^ H) <;> simp [Nat.testBit_eq_decide_div_mod_eq, h]

theorem word_assemble :
    word (assemble N H t tables) = ((tables.getD H []).flatMap (unpack N H)).flatMap (meaning N H t tables H) := by
  have mem (k j b) : (k, j, b) ∈ allRegisters N H ↔ k < H + 1 ∧ j < N ∧ b < H := by simp [allRegisters]
  have run {k k' j b} {l : List Run} (h : .inl (k', j, b) ∈ l.flatMap (runPhrase (β := β) N H k)) :
      k' = k ∧ j < N ∧ b < H := by
    simp only [runPhrase, List.mem_flatMap, List.mem_map] at h
    grind
  rw [← spell_runPhrase]
  refine spell_congr fun (k, j, b) used => contents_passes
    (fun i : Register => (List.replicate (2 ^ i.2.2) i.2.1).flatMap (meaning N H t tables i.1))
    (fun i => i.1 * H + i.2.2) ?_ ?_ ((mem ..).2 (by have := run used; omega))
  · rintro ⟨k, j, b⟩ hi ⟨k', j', b'⟩ h
    simp only [ruleOf, mem] at h hi ⊢
    split_ifs at h
    · simp at h; grind
    · simp at h
    · obtain ⟨rfl, _⟩ := run h
      obtain _ | k := k <;> grind
  · rintro ⟨k, j, _ | b⟩ -
    · cases k
      · simp only [ruleOf]; simp [meaning]
      · simp [ruleOf, spell_runPhrase, meaning]
    · simp [ruleOf, ← List.flatMap_append, Nat.pow_succ, Nat.mul_two]

variable {N H t} [DecidableEq β]

/-- The runs determine the word. -/
theorem flatMap_unpack_runs {u : List β} (sub : u ⊆ t) (few : t.length ≤ N) (short : u.length < 2 ^ H) :
    (runs t u).flatMap (unpack N H) = u.map t.idxOf := by
  obtain ⟨L, eq, flatten, sorted⟩ := exists_runs_eq t u
  rw [eq, ← flatten, List.flatMap_map, List.flatMap_def]
  refine congrArg _ ((List.map_congr_left fun l mem => ?_).trans L.map_id)
  have part := flatten ▸ List.sublist_flatten_of_mem mem
  have absent {j} (h : ¬ j < t.length) : l.count j = 0 := List.count_eq_zero.2 fun hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (part.subset hj)
    exact h (List.idxOf_lt_length_of_mem (sub hx))
  have counts (j) : ((describe t.length l).2.2.getD j ⟨0⟩).val % 2 ^ H = l.count j := by
    have : l.count j < 2 ^ H := (List.count_le_length.trans part.length_le).trans_lt (by simpa using short)
    by_cases h : j < t.length <;> simp [describe, h, Nat.mod_eq_of_lt this, absent]
  simp only [unpack, counts, id]
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) ?_ (sorted l mem).2
    (List.perm_iff_count.2 fun j => ?_)
  · exact List.pairwise_flatMap.2 ⟨by simp [List.pairwise_replicate], List.pairwise_lt_range.imp (by grind)⟩
  · simpa [List.count_flatMap, List.count_replicate, ← List.sum_toFinset _ List.nodup_range] using
      fun le : N ≤ j => (absent (by omega)).symm

theorem flatMap_getElem?_idxOf {u : List β} (sub : u ⊆ t) : (u.map t.idxOf).flatMap (t[·]?.toList) = u := by
  rw [List.flatMap_map, List.flatMap_congr fun x mem => by rw [List.getElem?_idxOf (sub mem)]]
  exact u.flatMap_singleton'

end

/-! ## The rounds -/

variable [DecidableEq β] [Coded β]

/-- The letters of `u`, in increasing or decreasing order, whichever gives fewer runs. -/
def alphabet (u : List β) : List β :=
  let t := sorted u.toFinset
  if (runs t u).length ≤ (runs t.reverse u).length then t else t.reverse

/-- One round replaces a word by its runs. -/
def shrink (u : List β) : List Run := runs (alphabet u) u

theorem subset_alphabet (u : List β) : u ⊆ alphabet u := fun x h => by
  simp only [alphabet]
  split_ifs <;> simpa using h

theorem length_alphabet (u : List β) : (alphabet u).length = u.toFinset.card := by
  simp only [alphabet]
  split_ifs <;> simp [length_sorted]

theorem alphabet_eq_self {u : List β} (h : u.length ≤ 1) : alphabet u = u := by
  obtain _ | ⟨x, _ | _⟩ := u
  · exact List.eq_nil_of_length_eq_zero (by simp [length_alphabet])
  · obtain ⟨y, eq⟩ := List.length_eq_one_iff.1 (show (alphabet [x]).length = 1 by simp [length_alphabet])
    have := subset_alphabet [x]
    simp_all
  · simp at h

/-- A round halves the length, rounding up. -/
theorem length_shrink_le (u : List β) : 2 * (shrink u).length ≤ u.length + 1 := by
  have opposite (t : List β) (nodup : t.Nodup) :
      ∀ x ∈ t, ∀ y ∈ t, t.idxOf x ≤ t.idxOf y ∨ t.reverse.idxOf x ≤ t.reverse.idxOf y := by
    have (x) (h : x ∈ t) : t.idxOf x + t.reverse.idxOf x + 1 = t.length := by
      obtain ⟨p, q, rfl⟩ := List.append_of_mem h
      have : x ∉ p ∧ x ∉ q := by grind
      simp [List.idxOf_append, this]; omega
    exact fun x hx y hy => by have := this x hx; have := ‹∀ x ∈ t, _› y hy; omega
  have := length_runs_add_le (u := u) fun x hx y hy =>
    opposite _ (nodup_sorted u.toFinset) x (by simpa using hx) y (by simpa using hy)
  simp only [shrink, alphabet]
  split_ifs <;> omega

/-- The canonical program of a word. -/
def canonical (w : List β) : Program Register β :=
  let H := w.length.log2 + 1
  let tables := (List.range (H + 1)).map fun k => alphabet (shrink^[k] (shrink w))
  assemble ((alphabet w).length + tables.flatten.length) H (alphabet w) tables

/-- The canonical program of a word spells that word. -/
@[simp] theorem word_canonical (w : List β) : word (canonical w) = w := by
  have short : w.length < 2 ^ (w.length.log2 + 1) := Nat.lt_log2_self
  simp only [canonical, word_assemble]
  generalize w.length.log2 + 1 = H at short
  obtain ⟨u, zero, succ, eq⟩ : ∃ u : ℕ → List Run, u 0 = shrink w ∧ (∀ k, u (k + 1) = shrink (u k)) ∧
      ∀ k, shrink^[k] (shrink w) = u k :=
    ⟨fun k => shrink^[k] (shrink w), rfl, fun _ => Function.iterate_succ_apply' .., fun _ => rfl⟩
  simp only [eq]
  generalize hT : ((List.range (H + 1)).map fun k => alphabet (u k)) = tables
  have table (k) (h : k ≤ H) : tables.getD k [] = alphabet (u k) ∧ (alphabet (u k)).length ≤ tables.flatten.length := by
    subst hT
    exact ⟨by simp [Nat.lt_succ_of_le h],
      (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun k => alphabet (u k))
        (List.mem_range.2 (Nat.lt_succ_of_le h)))).length_le⟩
  generalize hN : (alphabet w).length + tables.flatten.length = N
  -- In every round the word stands for `w`, and with `d` rounds to go it has at most `2 ^ d` letters.
  have round (k d) (h : k + d = H) : ((u k).flatMap (unpack N H)).flatMap (meaning N H (alphabet w) tables k) = w ∧
      (u k).length ≤ w.length ∧ (u k).length ≤ 2 ^ d := by
    induction k generalizing d with
    | zero =>
      obtain rfl : d = H := by omega
      refine ⟨?_, by have := length_shrink_le w; rw [zero]; omega⟩
      rw [zero, shrink, flatMap_unpack_runs (subset_alphabet w) (by omega) short]
      exact flatMap_getElem?_idxOf (subset_alphabet w)
    | succ k ih =>
      obtain ⟨spelt, le, le'⟩ := ih (d + 1) (by omega)
      obtain ⟨get, few⟩ := table k (by omega)
      refine ⟨.trans ?_ spelt, by have := length_shrink_le (u k); rw [succ]; omega⟩
      rw [succ, shrink, flatMap_unpack_runs (subset_alphabet (u k)) (by omega) (by omega)]
      conv_rhs => rw [← flatMap_getElem?_idxOf (subset_alphabet (u k))]
      simp only [List.flatMap_assoc, meaning, get]
  obtain ⟨spelt, -, one⟩ := round H 0 rfl
  rw [(table H le_rfl).1, alphabet_eq_self one, spelt]

/-! ## Time -/

variable [DecidableEq ι]

/-- One round, on a program. -/
def shrinkProgram (P : Program ι β) : Program ι Run := runsProgram (alphabet (word P)) P

theorem grows_shrinkProgram {P : Program ι β} {n : ℕ} (h : (symbols P).length ≤ n) :
    Grows n (2 ^ n) 2 (symbols P) (symbols (shrinkProgram P)) := by
  obtain ⟨same, few, within⟩ := grows_runsProgram (alphabet (word P)) P
  have : (alphabet (word P)).length ≤ n := calc
    _ ≤ ((symbols P).filterMap Sum.getRight?).toFinset.card :=
      length_alphabet (word P) ▸ Finset.card_le_card fun x hx =>
        List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, mem_symbols_of_mem_word (List.mem_toFinset.1 hx), rfl⟩)
    _ ≤ n := (List.toFinset_card_le _).trans ((List.length_filterMap_le ..).trans h)
  refine ⟨same, few, fun r hr => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := within r hr
  exact ⟨by omega, by omega, by omega, fun c hc => (h₄ c hc).trans (Nat.pow_le_pow_right Nat.two_pos h)⟩

variable [Coded ι] {P : α → Program ι β}

theorem ptime_alphabet (hP : PTime e P) : PTime e fun a => alphabet (word (P a)) := by
  have ht : PTime e fun a => sorted (word (P a)).toFinset := ptime_toFinset_word hP
  have count {t} (ht : PTime e t) : BTime e fun a => (runs (t a) (word (P a))).length :=
    (btime_length_word (ptime_runsProgram ht hP)).congr fun a => by rw [word_runsProgram]
  exact .ite (.leBinary (count ht) (count ht.reverse)) ht ht.reverse

theorem ptime_shrinkProgram (hP : PTime e P) : PTime e fun a => shrinkProgram (P a) :=
  ptime_runsProgram (ptime_alphabet hP) hP

/-- Polynomially many rounds take polynomial time, since there is one bound on the number of letters that each adds. -/
theorem ptime_rounds {k : α → ℕ} (hP : PTime e P) (hk : PTime e k) :
    PTime e fun a => shrinkProgram^[k a] (shrinkProgram (P a)) := by
  obtain ⟨n, hn, eq⟩ : ∃ n : α → ℕ, PTime e n ∧
      ∀ a, n a = (symbols (P a)).length + (k a + 1) * (2 * (registers (symbols (P a))).length + 2) :=
    ⟨fun a => (symbols (P a)).length + (k a + 1) * (2 * (registers (symbols (P a))).length + 2), by polytime,
      fun _ => rfl⟩
  refine .iterate_of_invariant (f := fun _ => shrinkProgram)
    (smallIf_program hn.pbound (.mem (l := fun a => registers (symbols (P a))) (by polytime))
      (smallIf_within (n := fun a => 2 ^ n a) hn.pbound (by polytime)))
    (fun a i le => ?_) (ptime_shrinkProgram .var) hk (ptime_shrinkProgram hP)
  have below {i} (h : i ≤ k a) :=
    Nat.mul_le_mul_right (2 * (registers (symbols (P a))).length + 2) (Nat.add_le_add_right h 1)
  specialize eq a
  suffices ∀ S, S = symbols (shrinkProgram^[i] (shrinkProgram (P a))) → registers S = registers (symbols (P a)) ∧
      S.length ≤ (symbols (P a)).length + (i + 1) * (2 * (registers (symbols (P a))).length + 2) ∧
      ∀ r : Run, .inr r ∈ S → r.Within (n a) (2 ^ n a) by
    obtain ⟨same, few, within⟩ := this _ rfl
    exact ⟨by have := below le; omega, fun _ h => same ▸ mem_registers.2 h, within⟩
  rintro _ rfl
  induction i with
  | zero =>
    obtain ⟨same, few, within⟩ := grows_shrinkProgram (P := P a) (n := n a) (by omega)
    exact ⟨same, few.trans (by omega), within⟩
  | succ i ih =>
    obtain ⟨same', few', -⟩ := ih (by omega)
    obtain ⟨same, few, within⟩ :=
      grows_shrinkProgram (n := n a) (few'.trans (by have := below (Nat.le_of_succ_le le); omega))
    rw [Function.iterate_succ_apply', Nat.succ_mul (i + 1)]
    rw [same'] at same few
    exact ⟨same, by omega, within⟩

/-- **Recompression.** The canonical program of a word can be computed from any other. -/
theorem ptime_canonical (hP : PTime e P) : PTime e fun a => canonical (word (P a)) := by
  have first := ptime_alphabet hP
  have bits := (btime_length_word hP).log2
  have later : PTime (ext e fun _ => ℕ) fun p => alphabet (shrink^[p.2] (shrink (word (P p.1)))) :=
    (ptime_alphabet (ptime_rounds hP.weaken .var)).congr fun ⟨a, k⟩ => congrArg alphabet <| by
      induction k with
      | zero => exact (word_runsProgram ..).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact (word_runsProgram ..).symm
  have all {H : α → ℕ} {t : α → List β} {tables : α → List (List Run)} (hH : PTime e H) (ht : PTime e t)
      (htables : PTime e tables) :
      PTime e fun a => assemble ((t a).length + (tables a).flatten.length) (H a) (t a) (tables a) := by
    polytime
  exact all bits.succ first (bits.succ.succ.range.map later)

end StraightLine

end MappingClasses
