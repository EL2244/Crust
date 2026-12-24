import PrunedLedger.HidingCorollary
import Ledger.FixedHashStatements
import Ledger.ShortPairedPlays
import Ledger.SecretNodeCount
/-! The counter premises are met: from the written size of the plays, and on an example -/
namespace PrunedLedger.LedgerResults
open Hide KeyedHops
variable {P : Params} {S : Scheme Nat} {U N m c : Nat}
/-- the paired-game bound when every run has at most q queries of at most r words and at most c other steps on terms
of size at most m; it is linear in q -/
theorem indist_bound_short {q r : Nat} (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : Adv2 U)
    (h : ∀ s, Split r m (play P S (A.side P s)) q c) :
    let Q : Nat := q * (r + 2) + c * (2 * m + 2) + 1; let Z : Nat := c * (2 * m); ∃ s₀, ∀ s, s₀ ⊆ s →
    |Ex N s (fun ω => if gameR P S (envR S ω) (A.side P false) ⟨[], [], []⟩ ⟨[], []⟩ then 1 else 0)
      - Ex N s (fun ω => if gameR P S (envR S ω) (A.side P true) ⟨[], [], []⟩ ⟨[], []⟩ then 1 else 0)|
      ≤ 2 * Q * (Z + Z) / N :=
  have z := fun s => Split.sizes _ _ _ _ _ (h s) le_rfl le_rfl
  have b := fun s => split_bounded (N := N) _ _ _ (z s).1 (z s).2
  paired_game hP hS hN A (b false).1 (b false).2 (b true).1 (b true).2
/-- n queries at different points, then the moves of A -/
def queries (A : Adv2 U) : Nat → Adv2 U
  | 0 => A
  | n + 1 => .ask (.pub, [n]) fun _ => queries A n
/-- the premise is met by an adversary that makes any number n of queries and then plays the example below; at
n = 2^128 and N = 2^256 the bound is below 2^-85 -/
theorem many_queries :
    (∀ n s, Split 99999 99999 (play ToySizeRuns.P ToySizeRuns.S ((queries pairsStop n).side ToySizeRuns.P s)) (n + 60) 60) ∧
    2 * ((2 ^ 128 + 60) * (99999 + 2) + 60 * (2 * 99999 + 2) + 1) * (60 * (2 * 99999) + 60 * (2 * 99999)) * 2 ^ 85
      < 2 ^ 256 := by
  refine ⟨fun n s => ?_, by norm_num⟩
  have h : Short 99999 (play ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P s)) 60 := by
    cases s; exacts [short0, short1]
  have k : ∀ rs, Short 99999 (gameT ToySizeRuns.P ToySizeRuns.S rs (pairsStop.side ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩) 58 →
      ∀ n, Split 99999 99999 (gameT ToySizeRuns.P ToySizeRuns.S rs ((queries pairsStop n).side ToySizeRuns.P s)
        ⟨[], [], []⟩ ⟨[], []⟩) (n + 60) 58 := fun rs b n => by
    induction n with
    | zero => exact Short.split _ _ _ _ b (by omega) le_rfl
    | succ n ih => exact ⟨by omega, by simp, fun _ => ih⟩
  exact ⟨by omega, h.1.sz, fun u => ⟨by omega, (h.2 u).1.sz, fun v => k [u, v] ((h.2 u).2 v) n⟩⟩
/-- each account costs one step on a term of size 8: the premise is met with any number U of accounts and n of
queries, and at U = 2^40, n = 2^128 and N = 2^256 the bound is below 2^-80 -/
theorem many_accounts :
    (∀ U n s, Split 1 8 (play P S ((queries (U := U) (.out true) n).side P s)) n U) ∧
    2 * (2 ^ 128 * (1 + 2) + 2 ^ 40 * (2 * 8 + 2) + 1) * (2 ^ 40 * (2 * 8) + 2 ^ 40 * (2 * 8)) * 2 ^ 80 < 2 ^ 256 := by
  refine ⟨fun U n s => ?_, by norm_num⟩
  have g : ∀ rs n, Split 1 8 (gameT P S rs ((queries (U := U) (.out true) n).side P s) ⟨[], [], []⟩ ⟨[], []⟩) n 0 :=
    fun rs n => by
      induction n with
      | zero => trivial
      | succ n ih => exact ⟨by omega, by simp, fun _ => ih⟩
  have k : ∀ (l : List Nat) (k : List Nat → Play Tag), (∀ rs, Split 1 8 (k rs) n 0) →
      Split 1 8 (each (fun a => dec (sigKey .h (.atom (2 * a)))) l k) n l.length := fun l => by
    induction l with
    | nil => exact fun _ h => h _
    | cons a l ih => exact fun _ h => ⟨by simp, le_rfl, fun _ => ih _ fun _ => h _⟩
  simpa [play] using k (List.range U) _ fun rs => g rs n
/-- the bound with only ε and ε' left as premises; Q = cQ c and Z = cZ m c are polynomials -/
theorem fixed_hash_short (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash Nat) (A : Adv2 U) {ε ε' : ℚ} (h0 : 0 ≤ ε)
    (e : ∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩)
    (h : ∀ s, Short m (play' P S (A.side P s)) c)
    (prf : ∀ s b K T, K :: T <:+ keyList (cZ m c) →
      redAdv N H keyPos T K (vacant K.1) ((gameG P S H (cZ m c) (A.side P s)).pg b) ≤ ε)
    (ow : ∀ s j, avg N (fun y => (gameG P S H (cZ m c) (A.side P s)).find H N y (some j)) ≤ ε') :
    |realFixed P S N H (tbl (cZ m c)).atom (A.side P false) - realFixed P S N H (tbl (cZ m c)).atom (A.side P true)| ≤
      2 * cZ m c * (ε + ε' + 3 * cQ c / N) :=
  fixed_hash_full hP hS hN H A h0 (fun K => K.2.1 ≤ cB m c) keys_low e
    (fun s => (counters (h s)).1) (fun s => (counters (h s)).2.1)
    (fun s b K T t => by
      split
      · exact prf s b K T t
      · exact (counters (h s)).2.2 b T K (Nat.lt_of_not_le fun q => ‹¬ _ = true› (decide_eq_true q))) fun s j _ => ow s j
/-- the premise of fixed_hash_short counts a step for each account and sizes a seed by its number; with 2^49
accounts the last term of the bound is at least 1 at N = 2^256, whatever the adversary does -/
theorem short_accounts {A : Adv U} (h : Short m (play' P S A) c) :
    U ≤ c ∧ (0 < U → 2 * U + 6 ≤ m) ∧ (2 ^ 49 ≤ U → 2 ^ 256 ≤ 2 * cZ m c * (3 * cQ c)) := by
  have k : ∀ (l : List Nat) (k : List Nat → Play Tag) c,
      Short m (each (fun a => dec (sigKey .h (.atom (2 * a)))) l k) c → l.length ≤ c ∧ ∀ a ∈ l, 2 * a + 8 ≤ m := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k c h
      cases c with
      | zero => exact h.elim
      | succ c =>
        have i := ih _ c (h.2 0)
        have w : 2 * a + 3 + (0 + 0 + 1) + 1 + 3 ≤ m := h.1.le
        exact ⟨by simpa using i.1, List.forall_mem_cons.2 ⟨by omega, i.2⟩⟩
  have i := k _ _ _ h
  have a : U ≤ c := by simpa using i.1
  have b : 0 < U → 2 * U + 6 ≤ m := fun p => by
    have := i.2 (U - 1) (List.mem_range.2 (by omega)); omega
  refine ⟨a, b, fun u => ?_⟩
  have a : 2 ^ 49 ≤ c := u.trans a
  have b : 2 ^ 50 ≤ m := by have := b (by omega); omega
  calc 2 ^ 256 ≤ 2 * cZ (2 ^ 50) (2 ^ 49) * (3 * cQ (2 ^ 49)) := by norm_num [cZ, cB, cQ]
    _ ≤ _ := by unfold cZ cB cQ; gcongr
/-- an adversary that meets all these premises and that the rule does not stop on the toy hash -/
theorem short_example :
    (∀ s, pairsStop.Keeps Past.Admitted s ⟨[], [], [], false⟩) ∧
    (∀ s, Short 99999 (play ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P s)) 60) ∧
    (∀ s, Short 99999 (play' ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P s)) 60) ∧ cZ 99999 60 * cQ 60 < 2 ^ 49 ∧
    ∀ s, gameR ToySizeRuns.P ToySizeRuns.S (envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a)
      (pairsStop.side ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩ = true :=
  ⟨pairsStop_keeps, fun | false => short0 | true => short1, fun | false => short0' | true => short1', by decide, pairsStop_run⟩
end PrunedLedger.LedgerResults
