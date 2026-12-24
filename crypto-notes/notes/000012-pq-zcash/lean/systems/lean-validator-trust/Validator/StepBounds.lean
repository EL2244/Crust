import Validator.LoopCounts
import Validator.Statement
import Authority.AuthorityProofs.KeyPairWires
import Acceptance.WalletRows.Full
import Acceptance.WalletRows.LoadTests
/-! The bounds on steps under `joined`, beyond those of `LoopCounts.lean`. -/
namespace ByteValidator.StepBounds
open ParserCount LoopCounts

/-! The statement's parser. -/
section
variable (c : Cfg) (N : Str → Nat)
/-- `moves`, `Chain.add` and `parse` with the count N b in place of the length of block b. -/
def movesN (b : Str) (t : Nat) : Rd (List (Form × Signed) × List (Nat × Move)) := do
  let cb ← leb 0 5 >>= many (get 0 52); let f ← forms c t (N b); let l ← f.mapM (·.clear c)
  let z := Move.mk [frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52 * cb.length) cb.flatten] [] cb
  return (f.zip (l.map Prod.fst), (l.map Prod.snd ++ [z]).map (val (b.take 4), ·))
def addN (ch : Chain) (b : Str) : Option Chain := do
  let (m, f) ← (return (← mints ch.len, ← forms c ch.len (N b)) : Rd _).run' (← cols b)
  let z ← cols b >>= (movesN c N b ch.len).run'
  return ⟨ch.len + 1, ch.mints ++ m, ch.forms ++ f, ch.txs ++ z.1, ch.moves ++ z.2⟩
def parseN (bs : List Str) : Option Chain := bs.foldlM (addN c N) ⟨0, [], [], [], []⟩
theorem parseN_length : parseN c List.length = parse c := rfl
variable {N} (l : ∀ b, b.length ≤ N b)
include l
theorem moves_count {b u t} (h : cols b = some u) : movesN c N b t u = moves c b t u := forms_after h (before (t := 0)).2.1 (l b)
/-- The chain that the statement reads from the bytes is the same for every larger count. -/
theorem parse_count : parseN c N = parse c := by
  have : addN c N = Chain.add c := funext₂ fun ch b => Option.bind_congr fun u h => by
    have a := rdBlk_count (c := c) (t := ch.len) h (l b)
    have m := moves_count c l (t := ch.len) h
    simp only [rdBlk] at a
    simp only [h, StateT.run', bind, Option.bind_some] at a m ⊢
    rw [m]
    exact congrArg (fun z => Option.bind (Prod.fst <$> z) _) a
  rw [funext (parseN.eq_1 c N), this]; rfl
end
/-- Accepted blocks that do not parse count as a loss, so a refusal of the parser cannot hide one. -/
theorem unparsed_lost {V U T} {P : Play V U} {ω : Tape T} {o R} (e : P.Ends ω o R) (h : parse o.c o.bs = none) : P.Broken ω ∧ P.Thf ω :=
  ⟨⟨o, R, e, fun _ m => by rw [h] at m; cases m⟩, o, R, e, fun _ m => by rw [h] at m; cases m⟩

/-! The test of the approval circuit. -/
theorem addF_count : ∀ n m (a b : Fm), a.length + b.length ≤ n → a.length + b.length ≤ m → addF n a b = addF m a b
  | n, m, [], _, _, _ => by cases n <;> cases m <;> simp only [addF]
  | n, m, _ :: _, [], _, _ => by cases n <;> cases m <;> simp only [addF]
  | 0, _, _ :: _, _ :: _, h, _ | _ + 1, 0, _ :: _, _ :: _, _, h => by simp at h
  | n + 1, m + 1, x :: a, y :: b, h, k => by
    have u := addF_count n m a (y :: b); have v := addF_count n m (x :: a) b; have w := addF_count n m a b
    simp only [List.length_cons] at h k u v
    rw [addF, addF, u (by omega) (by omega), v (by omega) (by omega), w (by omega) (by omega)]
attribute [local irreducible] tab in
open ApprovalWords in
/-- If the test passes, further passes over the gates change no wire. -/
theorem wires_count {T : ApTab} {hm} (t : T.test hm) (v) : ∀ n, T.run v (16 + n) = T.run v 16 := by
  have rg := (test_ok t).2.2.2.1
  have kn : (T.known 16).all id := by simp only [ApTab.test, Bool.and_eq_true] at t; exact t.2
  obtain ⟨j, e⟩ : ∃ j, 16 = j + 1 := ⟨15, rfl⟩
  rw [e] at kn ⊢
  have one : T.run v (j + 1 + 1) = T.run v (j + 1) := by
    have z : ∀ n, (T.run v (n + 1)).size = 2177 := fun n => by rw [ApTab.run, tab_size]
    refine Array.ext (by rw [z, z]) fun i a b => ?_
    have l : i < 2177 := by rwa [z] at b
    rw [← getElem!_pos _ i a, ← getElem!_pos _ i b]
    exact run_st v rg _ i l (all_id kn (by rw [ApTab.known, tab_size]; exact l))
  intro n
  induction n with
  | zero => rfl
  | succ n h => rw [← Nat.add_assoc, ApTab.run, h]; exact (ApTab.run.eq_2 ..).symm.trans one

/-! The payer's test of the files. -/
/-- If what a bit reads stands lower under some height ρ, all counts above the height give the same ranks. -/
theorem rank_count {o} {ρ : Atom → Nat} (d : ∀ a p, o.getD (aix a) none = some p → ∀ b ∈ p.reads, ρ b < ρ a) :
    ∀ f g m a, ρ a < f → ρ a < g → rank o f m a = rank o g m a
  | 0, _, _, _, h, _ | _ + 1, 0, _, _, _, h => nomatch h
  | f + 1, g + 1, m, a, h, k => by
    rw [rank, rank]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    split
    · rfl
    · next p e =>
      have : p.reads.foldl (rank o f) m = p.reads.foldl (rank o g) m :=
        List.foldl_ext _ _ _ fun m b i => have := d a p e b i; rank_count d f g m b (by omega) (by omega)
      simp only [this]
open SealFront in
/-- For lengths up to 2^f, the halvings reach the length at which they are to stop. -/
theorem halvings_reach {stop} (s : 0 < stop) : ∀ f n, n ≤ 2 ^ f → halve (halvings stop f n) n ≤ stop
  | 0, n, h => by simp only [halvings, halve]; omega
  | f + 1, n, h => by
    rw [halvings]; split
    · assumption
    · exact halvings_reach s f _ (by rw [Nat.pow_succ] at h; omega)
end ByteValidator.StepBounds
open ByteValidator LoopCounts StepBounds
#print axioms rdBlk_count
#print axioms leb_more
#print axioms leb_lt
#print axioms lebE_count
#print axioms tree_count
#print axioms leaves_fit
#print axioms halvings_count
#print axioms grind_more
#print axioms parse_count
#print axioms unparsed_lost
#print axioms addF_count
#print axioms wires_count
#print axioms rank_count
#print axioms halvings_reach
