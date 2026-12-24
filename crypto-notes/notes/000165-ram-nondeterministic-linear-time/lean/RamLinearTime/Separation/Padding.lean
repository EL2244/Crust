import RamLinearTime.Separation.Spelling
import RamLinearTime.Programming.Subroutines
import RamLinearTime.Background.Growth
import RamLinearTime.Background.Polynomial
import RamLinearTime.Background.Verdict

/-!
# Removing a quantifier (Lemma 7.2)

If every language in `NTIME(n)` is easy, then any search for a string of `m` words that can be checked in time `O(m)` takes time
`o(m √(log* m))`. For we can hand the whole question to a machine for a suitable language, as an input of length `O(m)`. This is the step
at which it matters that inputs are counted in words.
-/

namespace RamLinearTime

open Complexity.WordRAM

/-- Some machine decides `L` in time `o(n √(log* n))`, at least on all long inputs. -/
def EventuallyEasy (L : Language) : Prop :=
  ∃ (M : Machine) (F : ℕ → ℕ) (n₀ : ℕ), Small F ∧ ∀ x : Input, n₀ ≤ x.length → M.Outputs x.entries (verdict (x ∈ L)) (F x.length)

/-- The string `r` answers the question `l = W :: R :: k :: z`: is there a string of `k` numbers less than `R` that the program `p`, with
`W` words, accepts together with `z` within `N` steps? -/
def Answers (p : Program) (N : ℕ) (l r : List ℕ) : Prop :=
  result p (l.getD 0 0).log2 (join (l.drop 3) ((List.range (l.getD 2 0)).map fun i => r.getD i 0 % l.getD 1 0)) N = 1 + 1

/-- The questions that have an answer, spelled with `c` digits to a word. -/
def solvable (p : Program) (c : ℕ) : Language :=
  {x | ∃ r ∈ strings (x.length ^ c) x.length, Answers p x.length (unspell c x.entries) r}

theorem decided_answers (p : Program) {α : Type} {input l r : α → List ℕ} {N : α → ℕ} (hN : Computed input N N) (hl : Listed input N l)
    (hr : Listed input N r) : Decided input N fun a => Answers p (N a) (l a) (r a) := by
  have words := Computed.two_pow_log2 (f := fun a => (l a).getD 0 0) (hl.getD (ConstTime.const _ 0))
  have call := computed_result p words
    (z := fun a => join ((l a).drop 3) ((List.range ((l a).getD 2 0)).map fun i => (r a).getD i 0 % (l a).getD 1 0))
    (by const_time) hN (.of_le fun _ => le_rfl)
  unfold Answers
  const_time

theorem solvable_mem_NTIME (p : Program) (c : ℕ) : solvable p c ∈ NTIME fun n => n := by
  let input (a : Input × List ℕ) := join a.1.entries a.2
  let T (a : Input × List ℕ) := a.1.length
  obtain ⟨hx, hr⟩ := (listed_input input T).unjoin
  have check := decided_answers p (input := input) (N := T) (l := fun a => unspell c a.1.entries) (r := fun a => a.2)
    hx.length (by const_time) hr
  simpa only [one_mul, solvable] using mem_NTIME_of_decided (c := c) (k := 1) (R := fun x => Answers p x.length (unspell c x.entries)) check

theorem exists_answers_iff {p : Program} {N B w R k : ℕ} {z : List ℕ} (pos : 0 < R) (hR : R ≤ B) (hk : k ≤ N) :
    (∃ r ∈ strings B N, Answers p N (2 ^ w :: R :: k :: z) r) ↔ ∃ r ∈ strings R k, p.Outputs w (join z r) [] [1] N := by
  simp only [Answers, result_eq_succ, List.getD_cons_zero, List.getD_cons_succ, Nat.log2_two_pow, List.drop_succ_cons, List.drop_zero]
  constructor
  · exact fun ⟨r, _, h⟩ => ⟨_, ⟨by simp, by simpa using fun i _ => Nat.mod_lt _ pos⟩, h⟩
  · rintro ⟨r, ⟨rfl, small⟩, h⟩
    refine ⟨r ++ List.replicate (N - r.length) 0, ⟨by simp [hk], by grind⟩, ?_⟩
    convert h using 2
    exact List.ext_getElem (by simp) fun i _ lt => by
      simp [List.getElem?_append_left lt, lt, Nat.mod_eq_of_lt (small _ (List.getElem_mem lt))]

/-- Given the data `z a`, we search for a string `r` of `k a` numbers less than `R a` such that `P a r`. The data and the string have
`O(m a)` words of `O(log (m a))` bits, and `P a r` is checked in time `O(m a)`. -/
structure Search {α : Type} (z : α → List ℕ) (R k m : α → ℕ) (P : α → List ℕ → Prop) : Prop where
  range : Computed z m R
  length : Computed z m k
  time : Computed z m m
  range_pos : ∀ a, 0 < R a
  few : Affords m fun a => (z a).length + k a
  short : (polynomial m).Num fun a => scale (z a)
  check : Decided (fun b : Σ a, strings (R a) (k a) => join (z b.1) b.2) (fun b => m b.1) fun b => P b.1 b.2

namespace Search

variable {α : Type} {z : α → List ℕ} {R k m : α → ℕ} {P : α → List ℕ → Prop} (search : Search z R k m P)
include search

theorem fits {f : α → ℕ} (h : Computed z m f) : (polynomial m).Num f :=
  have := search.short
  h.le_pow.elim fun _ le => polynomial_of_le _ le

/-- The check is made by a program, with a word length and a time limit that do not depend on `r`. -/
theorem exists_checker : ∃ (p : Program) (w : α → ℕ) (K : ℕ), (Computed z m fun a => 2 ^ w a) ∧
    ∀ a, ∀ r ∈ strings (R a) (k a), ∀ N, K * (m a + 1) ≤ N → (p.Outputs (w a) (join (z a) r) [] [1] N ↔ P a r) := by
  obtain ⟨p, K, checks⟩ := search.check.exists_program
  obtain ⟨e, reads⟩ : ∃ e, ∀ a, ∀ r ∈ strings (R a) (k a), scale (join (z a) r) + 2 ≤ (m a + 2) ^ e := by
    have := search.short
    have := search.fits search.range
    have := search.fits search.length
    obtain ⟨e, le⟩ : (polynomial m).Num fun a => 2 * scale (z a) + k a + R a + 3 := by const_time
    refine ⟨e, fun a r mem => le_trans ?_ (le a)⟩
    rw [join]
    linarith [scale_cons_le (z a).length (z a ++ r), scale_append_le (z a) r, scale_le_of_mem_strings mem, length_le_scale (z a)]
  have := search.time
  refine ⟨p, fun a => (((m a + 2) ^ e) ^ K).log2 + 1, K * (e + 1),
    (Computed.two_pow_log2 (f := fun a => ((m a + 2) ^ e) ^ K) (by const_time)).mul (ConstTime.const _ 2), fun a r mem N late => ?_⟩
  have log : (scale (join (z a) r)).log2 ≤ (m a + 1) * e := log2_le_of_le_two_pow <|
    (Nat.le_add_right ..).trans ((reads a r mem).trans (pow_mul 2 (m a + 1) e ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self e))
  exact outputs_one_iff ((checks ⟨a, r, mem⟩ _ ((Nat.pow_le_pow_left (reads a r mem) K).trans Nat.lt_log2_self.le)).mono
    (le_trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left K (by dsimp only; linarith)) late))

/-- The search reduces to a language in `NTIME(n)`, by inputs of length `O(m)` that are as long as we like. -/
theorem reduces : ∃ L ∈ NTIME fun n => n, ∀ n₀, ∃ x : α → Input, (Listed z m fun a => (x a).entries) ∧
    (Affords m fun a => (x a).length) ∧ ∀ a, n₀ ≤ (x a).length ∧ ((∃ r ∈ strings (R a) (k a), P a r) ↔ x a ∈ L) := by
  obtain ⟨p, w, K, words, checks⟩ := search.exists_checker
  obtain ⟨K', few⟩ := search.few
  -- The words of the question have at most `c + 1` digits.
  let question (a : α) := 2 ^ w a :: R a :: k a :: z a
  have listed : Listed z m question := .cons words (.cons search.range (.cons search.length (listed_input ..)))
  obtain ⟨c, digits⟩ : (polynomial m).Num fun a => scale (question a) :=
    polynomial_scale_cons (search.fits words) <| polynomial_scale_cons (search.fits search.range) <|
      polynomial_scale_cons (search.fits search.length) search.short
  refine ⟨_, solvable_mem_NTIME p (c + 1), fun n₀ => ?_⟩
  -- We pad it to the length `C (m + 1)`.
  obtain ⟨C, large⟩ : ∃ C, n₀ + 2 + K + (c + 1) * (K' + 4) ≤ C := ⟨_, le_rfl⟩
  have room (a) {b} (le : b ≤ C) : b * (m a + 1) ≤ C * (m a + 1) := Nat.mul_le_mul_right _ le
  have long (a) : n₀ + m a + 2 ≤ C * (m a + 1) := le_trans (by ring_nf; omega) (room a (b := n₀ + 2) (by omega))
  refine ⟨fun a => spell (c + 1) (C * (m a + 1)) ((Nat.le_add_left ..).trans (long a)) (question a),
    listed.spell c.succ_pos ((ConstTime.const _ C).mul (search.time.add (ConstTime.const _ 1))) _, ⟨C, fun _ => length_spell.le⟩,
    fun a => ?_⟩
  replace long := long a
  have fits : scale (question a) < (C * (m a + 1)) ^ (c + 1) :=
    ((digits a).trans_lt (Nat.pow_lt_pow_succ (by omega))).trans_le (Nat.pow_le_pow_left (by omega) _)
  have inside : (c + 1) * ((z a).length + k a + 4) ≤ C * (m a + 1) := le_trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by linarith [few a, (m a).zero_le])) (room a (b := (c + 1) * (K' + 4)) (by omega))
  simp only [solvable, Set.mem_ofPred_eq, Input.length, length_spell]
  rw [unspell_spell _ (le_trans (Nat.mul_le_mul_left _ (by simp [question])) inside)
    (List.forall_mem_cons.2 ⟨(length_le_scale _).trans_lt fits, fun _ mem => (le_scale mem).trans_lt fits⟩),
    exists_answers_iff (search.range_pos a) ((le_scale (by simp [question])).trans fits.le) (by rw [Nat.add_one_mul] at inside; omega)]
  exact ⟨by omega, exists_congr fun r => and_congr_right fun mem => (checks a r mem _ (room a (by omega))).symm⟩

/-- **Lemma 7.2.** -/
theorem remove_quantifier (easy : ∀ L ∈ NTIME fun n => n, EventuallyEasy L) :
    ∃ F, Small F ∧ Decided z (fun a => F (m a)) fun a => ∃ r ∈ strings (R a) (k a), P a r := by
  obtain ⟨L, mem, reduces⟩ := search.reduces
  obtain ⟨M, F, n₀, small, decides⟩ := easy L mem
  obtain ⟨x, listed, ⟨C, short⟩, asks⟩ := reduces n₀
  obtain ⟨G, small, covers⟩ := small.stretch C
  exact ⟨G, small, (decided_of_outputs (fun a => decides (x a) (asks a).1) (listed.mono (.of_le fun a => (covers (m a)).1))
    (.of_le fun a => (covers (m a)).2 _ (short a))).congr fun q => (asks q.1).2⟩

end Search

end RamLinearTime
