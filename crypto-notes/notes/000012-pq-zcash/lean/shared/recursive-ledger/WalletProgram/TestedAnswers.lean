import WalletProgram.GroupKeys
import WalletProgram.PlayInduction
/-! Tested answers are presses. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
theorem sigOk_le (x : Le w v) {s} (h : sigOk E w s = true) : sigOk E v s = true := by
  simp only [sigOk, all_eq_true, Bool.or_eq_true, contains_iff_mem, World.issued, mem_flatMap] at h ⊢
  refine fun y m => (h y m).imp_left fun ⟨r, a, b⟩ => ?_; obtain ⟨t, c, d⟩ := x.mem a; exact ⟨t, c, by rwa [show t.ans = r.ans from (congrArg Rec.ans (d.2 fun e => by simp [e] at b) :)]⟩
theorem sigOk_ans {r y} (m : r ∈ w.recs) (a : r.ans = some (some y)) : sigOk E w y.2 = true :=
  all_eq_true.2 fun _ u => Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (mem_flatMap.2 ⟨r, m, by simpa [a] using u⟩)))
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open List LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} (L : Link N E) (S : Read (N := N) (E := E)) {U : Univ L.prog} {G : HushGames.Env N} {w : World L.prog} (A : LawL U G)
variable (U G) in
/-- keys made of cards that devices gave -/
def Crds (k : E.K) : Prop := (∃ g R d p q s y, (L.fn g).fit R d = true ∧ k = (L.fn g).keysR R ∧ Drew U G p q s (.card d, y)) ∨ ∃ g l p, (L.fn g).keys1 l = some k ∧ ∀ d ∈ l, ∃ q s y, Drew U G p q s (.card d, y)
/-- a plan has one account; a tested answer holds a pair under a key of its place -/
def LawG : Prop := ∀ {g k p}, U.host g k → Crds L U G k → U.plan k p → ∃ y, (S.ks k)[E.acct p]? = some y ∧ (Hon U G y → A.t y ≤ E.need k p ∧ ∀ e hs sg pf rd d x, E.good (L.ora e hs sg pf) k p rd d x = true →
  E.place d < A.n y ∧ ∃ vk m, (vk, m) ∈ sg ∧ A.At y (E.place d) vk ∧ A.Msg y m (L.up (E.txid p)))
variable {L S A}
/-- a file with enough tested answers was pressed by an honest holder, for an act of its account -/
theorem signed_pressed (B : LawG L S A) (i : WInv U G w) {g k p} (u : U.host g k) (cr : Crds L U G k) (o : U.plan k p) (ac : ∀ y ∈ S.ks k, ∃ a ∈ accs G w, a.1 = y) {l : List (Nat × E.G)} (n : (l.map (·.1)).Nodup) (c : E.need k p ≤ l.length)
    (h : ∀ y ∈ l, ∃ e hs sg pf rd d, E.good (L.ora e hs sg pf) k p rd d y.2 = true ∧ E.place d = y.1 ∧ sigOk G w sg = true) : w.pressed (L.up (E.txid p)) ≠ [] := by
  obtain ⟨y, e, b⟩ := B u cr o; obtain ⟨a, m, rfl⟩ := ac y (mem_of_getElem? e); obtain ⟨t, b⟩ := b (i.hon m)
  have := i.quo A i.wf (x := L.up (E.txid p)) m n (by simp; omega) fun j z => by
    obtain ⟨y, z', rfl⟩ := mem_map.1 z; obtain ⟨_, _, sg, _, _, d, q, r, s⟩ := h y z'; obtain ⟨x, vk, g, v, z⟩ := b _ _ _ _ _ _ _ q
    exact r ▸ ⟨x, vk, g, by simpa [sigOk] using all_eq_true.1 s _ v, z⟩
  intro z; have := (i.acc A i.wf m).2.2.1; simp [z] at *; omega
variable (L S U G) in
/-- signed_pressed as a law, for ports whose places are coded -/
def LawQuo : Prop := ∀ {w g k p} {l : List (Nat × E.G)}, WInv U G w → U.host g k → Crds L U G k → U.plan k p → (∀ y ∈ S.ks k, ∃ a ∈ accs G w, a.1 = y) → (l.map (·.1)).Nodup → E.need k p ≤ l.length →
  (∀ y ∈ l, ∃ e hs sg pf rd d, E.good (L.ora e hs sg pf) k p rd d y.2 = true ∧ E.place d = y.1 ∧ sigOk G w sg = true) → w.pressed (L.up (E.txid p)) ≠ []
theorem LawG.quo (B : LawG L S A) : LawQuo L S U G := fun i u c o a n m h => signed_pressed B i u c o a n m h
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.signed_pressed
