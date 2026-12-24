import PrunedLedger.BoxGameJoin
import PrunedLedger.ReleaseRows
import PrunedLedger.TinyAdversary
/-! Handles and the real game: lifts, merges, cuts and mints -/
namespace PrunedLedger.LedgerResults
open Hide M
variable {U N Q Z0 Z1 : Nat} {P : Rows} {T : Table} (S' : Scheme Nat) (dc : Nat)
/-- On a clean list, in a reachable box, with these premises: handles Hd are no answers, released descriptors are handles that name plan and cell,
and the ot shown are handles. Then a form with a handle has tx, e, pairs, fee, cm* of a release. -/
theorem privacy_handles (hP : P.Ok) (hT : T.Ok) (H : Hash Nat) (b : Bx) (c ch x) (Hd : Nat → Prop) : UpTo H b.L
    (Reach P T S' dc H b → Derived P T (on H b.L) b c ch → x ∈ forms ch → Rels P b.rel Hd [] →
      (∀ w ∈ 0 :: b.L.map (·.val H), ¬ Hd w) → (∀ ot ∈ b.ots, Hd ot) →
      (∃ w ∈ x.2.eff.A ++ x.2.shows ++ [x.2.cms], Hd w) → Copy b x.2) := upTo_iff.2 fun C r d m R no k =>
  held hP hT (r.good C) (clean_ag (on_ag _) C) d R (fun w a => no w (a.mono (on_ag' _) fun _ => id)) m k
open Classical in
/-- privacy_handles in the real game of privacy_merge_game, all modes -/
theorem privacy_handles_game {S : Setup} (hP : P.Ok) (hS : S.Correct) (hT : T.Ok) (hN : 0 < N) (A : AdvStep U)
    (b : ∀ s, Bounded N Q (if s then Z1 else Z0) (ideal (playB P T S' dc S A s) .init) fun _ => none)
    (c : ∀ s, Counted N Q (ideal (playB P T S' dc S A s) .init) fun _ => none)
    (a : Asks N (real (playStep P T S' dc S true A false)) (fun _ => none) Q) : ∃ s₀, ∀ s, s₀ ⊆ s →
    Ex N s (fun ω => if realStep P T S' dc S (fun H _ R b => Twisted P T H R b) A false ω then 1 else 0) ≤
      2 * Q * (Z0 + Z1) / N + Q * (Q / N) := twisted_le hP hS hT hN A b c a
/-- the real game with a box of steps, side against side. Z0 + Z1 counts both sides. -/
theorem privacy_merge_game {S : Setup} (hP : P.Ok) (hS : S.Correct) (hT : T.Ok) (hN : 0 < N) (A : AdvStep U)
    (b : ∀ s, Bounded N Q (if s then Z1 else Z0) (ideal (playStep P T S' dc S false A s) .init) fun _ => none)
    (c : ∀ s, Counted N Q (ideal (playStep P T S' dc S false A s) .init) fun _ => none)
    (a : ∀ s, Asks N (real (playStep P T S' dc S true A s)) (fun _ => none) Q) : ∃ s₀, ∀ s, s₀ ⊆ s →
    |Ex N s (fun ω => if realStep P T S' dc S (fun _ v _ _ => v) A false ω then 1 else 0)
      - Ex N s (fun ω => if realStep P T S' dc S (fun _ v _ _ => v) A true ω then 1 else 0)| ≤ 2 * (Q * (Z0 + Z1) + Q ^ 2) / N := by
  obtain ⟨s0, h⟩ := PrunedLedger.paired_game hP hS hN _ (b false) (c false) (b true) (c true)
  refine ⟨s0 ++ ((real (playStep P T S' dc S true A false)).supp N ++ (real (playStep P T S' dc S true A true)).supp N), fun s hs => ?_⟩
  simp only [List.append_subset] at hs
  have h := abs_le.1 (h s hs.1)
  have h0 := abs_le.1 (one_side_step hP hS hT hN A (a false) s hs.2.1); have h1 := abs_le.1 (one_side_step hP hS hT hN A (a true) s hs.2.2)
  simp only [Bool.false_eq_true, if_false, if_true] at h
  rw [show (2 * (Q * (Z0 + Z1) + Q ^ 2) / N : ℚ) = 2 * Q * (Z0 + Z1) / N + 2 * (Q * (Q / N)) by ring, abs_le]
  constructor <;> linarith
/-- the counters hold with the written size of the plays -/
theorem privacy_merge_game_counters {S : Setup} (A : AdvStep U) (s) (h : ∀ f, Small (playStep P T S' dc S f A s) Q) :
    (Bounded N (Q + 1) (Q + 1) (ideal (playStep P T S' dc S false A s) .init) (fun _ => none) ∧
      Counted N (Q + 1) (ideal (playStep P T S' dc S false A s) .init) fun _ => none) ∧
    Asks N (real (playStep P T S' dc S true A s)) (fun _ => none) (Q + 1) :=
  ⟨small_bounded _ _ (h _), Asks.mono _ _ _ _ (Nat.le_succ _) (small_asks _ _ (h _) _)⟩
open ToyReleases in
/-- an adversary that meets the counters of privacy_handles_game and privacy_merge_game with Q = Z = 100000 and is not stopped on the toy hash -/
theorem privacy_merge_game_example (s) : (∀ f, Small (playStep PR ToyReleases.T ToySizeRuns.S 1 Z f tiny s) 99999) ∧
    Small (playB PR ToyReleases.T ToySizeRuns.S 1 Z tiny s) 99999 ∧ realStep PR ToyReleases.T ToySizeRuns.S 1 Z (fun _ v _ _ => v) tiny s ω = true := by
  cases s
  exacts [⟨fun | false => small_ff | true => small_tf, smallB_f, tiny_run _⟩,
    ⟨fun | false => small_ft | true => small_tt, smallB_t, tiny_run _⟩]
open Classical in
/-- the test on ot at the entry of a root refuses no release -/
theorem privacy_entry_test (S : Setup) (A : AdvStep U) (s ω) : gameStep P T S' dc S (fun _ _ b => ¬ Enter (envR (U := U) S ω) b)
    (envR S ω) s A ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ .init [] = false := enter A _ _ _ _ ⟨rfl, nofun, nofun⟩
/-- the rows read from a table are fit for honest code, with the table's anchors and sizes -/
theorem privacy_table_rows (hT : T.Ok) {w} (m : w ∈ T.rows) (g : ∀ r ∈ T.rows, r.ν ≤ w.ν) : (T.rowsAt w).Ok ∧
    (∀ H ch ℓ, an (tab (T.rowsAt w)) H ch ℓ = an T H ch ℓ) ∧
    ∀ r ∈ T.rows, ∀ ext, ext.getD 0 0 = r.br → (T.rowsAt w).of ext = { T.par r with ν := w.ν } :=
  ⟨M.rows_ok hT m g, fun H ch ℓ => (ancs_tab hT w H ch ℓ).2, fun r m ext e => by
    simp only [Rows.of, Table.rowsAt, e, pick_eq hT m]; rfl⟩
end PrunedLedger.LedgerResults
