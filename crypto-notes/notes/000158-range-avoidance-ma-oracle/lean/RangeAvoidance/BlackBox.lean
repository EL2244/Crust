import RangeAvoidance.Algorithm
import RangeAvoidance.Statements
import RangeAvoidance.Oracles.Threshold
import Shared.Complexity.PolyTime.Machine.PolyBd

/-!
# The algorithm on a black box (Section 12)

The algorithm does nothing with `G` but evaluate it. So we let an oracle answer for the bits of `G`, and unfold the
algorithm, and each of Arthur's checks, into a decision tree.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

open Cryptography

theorem Dialogue.snoc {ok : List Bool → Bool → Prop} {l : List Bool} {b : Bool} (d : Dialogue ok l) (last : ok l b) :
    Dialogue ok (l ++ [b]) := fun k hk => by
  rcases Nat.lt_or_ge k l.length with lt | ge
  · rw [List.getElem_append_left lt, List.take_append_of_le_length lt.le]; exact d k lt
  · obtain rfl : k = l.length := by simp at hk; omega
    simpa using last

namespace Unfolding

variable {N : ℕ}

/-- The oracle that gives the bits of `G`. -/
def bitsOf (G : Str N → Str (N + 1)) (q : List F2 × ℕ) : Bool := decide (orZero (G (ofList N q.1)) q.2 = 1)

/-- The function whose bits an oracle gives. -/
def ofBits (N : ℕ) (O : List F2 × ℕ → Bool) (x : Str N) : Str (N + 1) := fun i => if O (List.ofFn x, i.val) = true then 1 else 0

theorem ofBits_bitsOf (G : Str N → Str (N + 1)) : ofBits N (bitsOf G) = G := by
  funext x i
  simp only [ofBits, bitsOf, ofList_ofFn, orZero, dite_eq_left i.2, decide_eq_true_iff]
  exact (F2.eq_ite _).symm

theorem evaluates_ofBits : Evaluates enc ofBits (.oracle fun O : List F2 × ℕ → Bool => O) := by
  refine ⟨.self, by ptime, (Finds.table (R := fun (p : Σ N, Str N) O i b => b = ofBits p.1 O p.2 i) (x := fun _ => 0)
    (by ptime) (.const _) (.const _) ?_).mono fun _ _ _ => funext⟩
  exact Computes.apply (f := fun (q : Σ p : Σ N, Str N, Fin (p.1 + 1)) (O : List F2 × ℕ → Bool) => O (List.ofFn q.1.2, q.2.val))
    (Finds.ask (K := .oracle fun O : List F2 × ℕ → Bool => O) ⟨fun q => (List.ofFn q.1.2, q.2.val), by ptime, fun _ _ => rfl⟩)
    (fun _ b => if b = true then (1 : F2) else 0) (by ptime)

/-- The tree of a check that has had the answers `l` and reads `k` more bits. -/
def checkTree (N : ℕ) (bit : List Bool → List F2 × ℕ) (out : List Bool → Bool) :
    ℕ → List Bool → QueryAlg (Str N) (Str (N + 1)) Bool
  | 0, l => .ret (out l)
  | k + 1, l => .ask (ofList N (bit l).1) fun y => checkTree N bit out k (l ++ [decide (orZero y (bit l).2 = 1)])

theorem checkTree_atMost {bit out} {k q : ℕ} (le : k ≤ q) (l : List Bool) : (checkTree N bit out k l).AtMost q := by
  induction k generalizing q l with
  | zero => trivial
  | succ k ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    exact fun _ => ih (Nat.le_of_succ_le_succ le) _

theorem checkTree_run {bit out} {ok : List Bool → Bool → Prop} {G : Str N → Str (N + 1)} (honest : ∀ l, ok l (bitsOf G (bit l)))
    (k : ℕ) {l : List Bool} (d : Dialogue ok l) :
    ∃ l', l'.length = l.length + k ∧ Dialogue ok l' ∧ (checkTree N bit out k l).run G = out l' := by
  induction k generalizing l with
  | zero => exact ⟨l, rfl, d, rfl⟩
  | succ k ih =>
    obtain ⟨l', len, rest⟩ := ih (d.snoc (honest l))
    exact ⟨l', by rw [len, List.length_append, List.length_singleton]; omega, rest⟩

/-- A numbering of the strings of `n` bits. -/
def numbering (n : ℕ) : Fin (2 ^ n - 1 + 1) ≃ Str n :=
  Fintype.equivOfCardEq (by simp [Nat.sub_add_cancel Nat.one_le_two_pow])

/-- The question with witnesses of `n` bits, `m` coins and the given checks. -/
def question {X Y : Type} (n m : ℕ) (check : List F2 → List F2 → QueryAlg X Y Bool) : Question X Y :=
  ⟨2 ^ n - 1, 2 ^ m - 1, fun τ r => check (List.ofFn (numbering n τ)) (List.ofFn (numbering m r))⟩

theorem mayAnswer_question {X Y : Type} {n m : ℕ} {check : List F2 → List F2 → QueryAlg X Y Bool} {G : X → Y} :
    (¬(question n m check).No G → MayAnswer n m (fun τ r => (check τ r).run G) true) ∧
      (¬(question n m check).Yes G → MayAnswer n m (fun τ r => (check τ r).run G) false) := by
  have same (τ) : (question n m check).accept G τ =
      (unif (Str m)).pr fun r => (check (List.ofFn (numbering n τ)) (List.ofFn r)).run G = true :=
    pr_unif_equiv (numbering m) fun r => (check (List.ofFn (numbering n τ)) (List.ofFn r)).run G = true
  refine ⟨fun h => ?_, fun h τ => ?_⟩
  · obtain ⟨τ, h⟩ := not_forall.1 h
    exact ⟨numbering n τ, (not_le.1 h).trans_eq (same τ)⟩
  · obtain ⟨τ, rfl⟩ := (numbering n).surjective τ
    exact (same τ).ge.trans_lt (not_le.1 fun le => h ⟨τ, le⟩)

variable {X Y : Type} (Q : List Bool → Question X Y) (out : List Bool → Y)

/-- The tree of an algorithm that has had the answers `l` and asks `k` more questions. -/
def tree : ℕ → List Bool → BlackBoxAlgorithm X Y
  | 0, l => .output (out l)
  | k + 1, l => .ask (Q l) fun b => tree k (l ++ [b])

variable {Q out}

theorem tree_small {n q : ℕ} (small : ∀ l : List Bool, l.length ≤ n →
    (∀ τ r, ((Q l).check τ r).AtMost q) ∧ (Q l).witnesses + 1 ≤ 2 ^ q ∧ (Q l).coins + 1 ≤ 2 ^ q) {k k' : ℕ} {l : List Bool}
    (len : l.length + k ≤ n) (le : k ≤ k') : (tree Q out k l).AtMost q q k' ∧ (tree Q out k l).Short q := by
  induction k generalizing k' l with
  | zero => exact ⟨trivial, trivial⟩
  | succ k ih =>
    have rest (b) := ih (k' := k' - 1) (l := l ++ [b]) (by rw [List.length_append, List.length_singleton]; omega) (by omega)
    obtain ⟨probes, witnesses, coins⟩ := small l (by omega)
    exact ⟨⟨by omega, probes, fun b => (rest b).1⟩, witnesses, coins, fun b => (rest b).2⟩

theorem tree_mayOutput {ok : List Bool → Bool → Prop} {G : X → Y} {y : Y}
    (answers : ∀ l, (¬(Q l).No G → ok l true) ∧ (¬(Q l).Yes G → ok l false)) (k : ℕ) {l : List Bool} (d : Dialogue ok l)
    (right : ∀ l', l.length + k ≤ l'.length → Dialogue ok l' → out l' = y) (y' : Y) :
    (tree Q out k l).MayOutput G y' ↔ y' = y := by
  induction k generalizing l with
  | zero => rw [← right l le_rfl d]; exact eq_comm
  | succ k ih =>
    have next {b} (h : ok l b) := ih (d.snoc h) fun l' le => right l' (by
      rw [List.length_append, List.length_singleton] at le; omega)
    refine ⟨fun h => h.elim (fun h => (next ((answers l).1 h.1)).1 h.2) fun h => (next ((answers l).2 h.1)).1 h.2, fun eq => ?_⟩
    by_cases no : (Q l).No G
    · have : ¬(Q l).Yes G := fun ⟨τ, h⟩ => by linarith [no τ]
      exact .inr ⟨this, (next ((answers l).2 this)).2 eq⟩
    · exact .inl ⟨no, (next ((answers l).1 no)).2 eq⟩

end Unfolding

open Unfolding in
/-- **The algorithm as a decision tree.** -/
theorem black_box : BlackBox := by
  obtain ⟨rounds, ok, out, hrounds, ⟨n, m, V, hn, hm, ⟨reads, ok', verdict, hreads, ⟨bit, -, honest⟩, -, checks⟩, may⟩, -,
    right⟩ := computes_missing evaluates_ofBits
  -- One polynomial bounds the questions, the witnesses, the coins and Arthur's probes.
  have dialogues := (Bounded.const (e := (enc : ℕ → Tree)) Bool).list hrounds.pbound
  obtain ⟨s, hs, short⟩ := exists_bound (m := fun p => n ⟨p.1, p.2.1⟩ + m ⟨p.1, p.2.1⟩)
    ((hn.addNat hm).pull (fun p : Σ N, {l : List Bool // l.length ≤ rounds N} => ⟨p.1, p.2.1⟩) .self) dialogues
  have strings := (Bounded.const (e := (enc : ℕ → Tree)) F2).list hs.pbound
  obtain ⟨t, ht, few⟩ := exists_bound (hreads.pull (fun p : Σ N, {l : List Bool // l.length ≤ rounds N} ×
      {l : List F2 // l.length ≤ s N} × {l : List F2 // l.length ≤ s N} => ⟨⟨p.1, p.2.1.1⟩, p.2.2.1.1, p.2.2.2.1⟩)
    (e' := ext enc _) (by ptree)) (dialogues.prod (strings.prod strings))
  obtain ⟨c, -, le⟩ := PBound.exists_le_poly (t := fun N => N) ((hrounds.addNat hs).addNat ht).pbound 0
  refine ⟨c, fun N => ?_⟩
  let Q (l : List Bool) := question (n ⟨N, l⟩) (m ⟨N, l⟩) fun τ r =>
    checkTree N (fun u => bit ⟨⟨⟨N, l⟩, τ, r⟩, u⟩) (verdict ⟨⟨N, l⟩, τ, r⟩) (reads ⟨⟨N, l⟩, τ, r⟩) []
  have empty {ok} : Dialogue ok [] := fun _ h => absurd h (Nat.not_lt_zero _)
  have le := le N
  refine ⟨tree Q (fun l => ofList _ (out N l)) (rounds N) [], and_assoc.1 ⟨tree_small (n := rounds N) (fun l len => ?_)
    (Nat.zero_add _).le (by omega), fun G => ⟨ofList _ (missing G), ?_, ?_⟩⟩⟩
  · have short : n ⟨N, l⟩ + m ⟨N, l⟩ ≤ s N := short N ⟨l, len⟩
    have fits {k} (h : k ≤ poly c N) : 2 ^ k - 1 + 1 ≤ 2 ^ poly c N :=
      (Nat.sub_add_cancel Nat.one_le_two_pow).trans_le (Nat.pow_le_pow_right Nat.two_pos h)
    exact ⟨fun τ r => checkTree_atMost ((few N (⟨l, len⟩, ⟨List.ofFn (numbering _ τ), by rw [List.length_ofFn]; omega⟩,
      ⟨List.ofFn (numbering _ r), by rw [List.length_ofFn]; omega⟩)).trans (by omega)) _, fits (by omega), fits (by omega)⟩
  · exact fun ⟨x, eq⟩ => (misses_missing G).2 x (by rw [eq, ofFn_ofList (misses_missing G).1])
  · refine tree_mayOutput (ok := fun l => ok N l (bitsOf G)) (fun l => ?_) _ empty fun l long d => by
      rw [right N (bitsOf G) l (by simpa using long) d]; dsimp only; rw [ofBits_bitsOf]
    have same : (fun τ r => (checkTree N (fun u => bit ⟨⟨⟨N, l⟩, τ, r⟩, u⟩) (verdict ⟨⟨N, l⟩, τ, r⟩)
        (reads ⟨⟨N, l⟩, τ, r⟩) []).run G) = V ⟨N, l⟩ (bitsOf G) := by
      funext τ r
      obtain ⟨u, len, d, eq⟩ := checkTree_run (out := verdict ⟨⟨N, l⟩, τ, r⟩)
        (ok := fun u => ok' ⟨⟨N, l⟩, τ, r⟩ u (bitsOf G)) (fun u => honest ⟨⟨⟨N, l⟩, τ, r⟩, u⟩ (bitsOf G))
        (reads ⟨⟨N, l⟩, τ, r⟩) empty
      exact eq.trans (checks _ _ u (by omega) d)
    exact ⟨fun h => may ⟨N, l⟩ _ _ (same ▸ mayAnswer_question.1 h), fun h => may ⟨N, l⟩ _ _ (same ▸ mayAnswer_question.2 h)⟩

end RangeAvoidance
