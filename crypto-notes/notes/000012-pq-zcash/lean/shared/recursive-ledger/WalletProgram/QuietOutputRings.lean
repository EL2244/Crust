import WalletProgram.KeysGame
import WalletProgram.QuietPairClauses
/-! What an output rings of QUIET, for any program: its own clauses, or a pair clause on the world after it. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} (E : Env N) (w : World P) (h : Host P) (c : Chain N)
/-- no dead request, form or job -/
def Loc : Out N P.Get P.Req P.Job → Prop
  | .ask m id q => ∀ y a l b, actOf E w h m id q = some (.pay y a l b) → h.fresh w c = true ∧ sub (P.ins q) (held E w h y.src c) = true ∧ (P.ins q).length ≤ N.maxIn ∧ (∀ r ∈ w.first (P.about q), (P.ins r.1.q).Perm (P.ins q)) ∧
      (l = false → h.ln.mix = false → ∀ z n, scr E w h m q = some (.pay z n) → z.till ≤ c.length + N.life + 8)
  | .send _ f => h.fresh w c = true ∧ valid E w c f = true ∧ ∀ r ∈ w.first (N.txid (N.tx f)), (N.spends f).Perm (P.ins r.1.q)
  | .job _ x => h.fresh w c = true ∧ c.length ≤ w.till (P.jobTx x) ∧ ∀ r ∈ w.first (P.jobTx x), ∃ a ∈ w.pay r.1.id, sub (P.ins r.1.q) (held E w h a.src c) = true
  | .serv .. => False
  | _ => True
def Pairs : Prop := Shape w ∧ Coins w ∧ Picks w
variable {E w h c} {v : World P} {i : Nat} {co : N.I}
theorem Pairs.le (x : Le w v) (f : w.forms ⊆ v.forms) (p : Pairs v) : Pairs w := ⟨fun a m b n => p.1 a (f m) b (f n), fun a m b n => p.2.1 a (f m) b (f n), fun s m r n => by
  obtain ⟨s', a, b⟩ := x.mem m; obtain ⟨r', d, e⟩ := x.mem n; have := p.2.2 s' a r' d
  have z {r s : Rec P} (a : r.le s) : (s.use, s.key, s.id, s.know, s.q) = (r.use, r.key, r.id, r.know, r.q) := (congrArg (fun r : Rec P => (r.use, r.key, r.id, r.know, r.q)) a.1 :)
  have b := z b; have e := z e; simp only [Prod.mk.injEq] at b e; simpa only [b, e] using this⟩
theorem emit_forms {o} : w.forms ⊆ (emit E i co w o).forms ∧ ∀ s f, o = .send s f → w.hosts[i]? ≠ none → f ∈ (emit E i co w o).forms.map (·.2) := by
  unfold emit; split; simp [*]
  cases o <;> simp only [onSend, onShow, ring_def, World.at]
  case ask => unfold onAsk; dsimp only; split <;> simp [ring_def, World.at]
  all_goals simp
theorem ask_quiet {m id q} (l : Loc E w h c (.ask m id q)) : let v := onAsk E w i h c co m id q; Picks v → .quiet ∈ v.alarm → .quiet ∈ w.alarm := by
  unfold onAsk; extract_lets who s arm x ks a new key w1 w2 w3 w4 w0 w5 owe w6 v; intro p z
  have e5 : w5.recs = w.recs ∧ Host.fresh w5 = Host.fresh w ∧ held E w5 = held E w ∧ w5.first = w.first := by simp only [w5, w0, w4, w3, w2, w1, ring_def]; exact ⟨rfl, rfl, rfl, rfl⟩
  suffices .quiet ∈ w5.alarm by simpa [w5, w0, w4, w3, w2, w1, ring_al] using this
  dsimp only [Loc] at l; rw [show actOf E w h m id q = a from rfl, show scr E w h m q = s from rfl] at l
  simp only [v, w6, Picks] at z p; generalize w5 = t at z p e5 ⊢; generalize a = b at z p l; generalize key = ky at z p; generalize s = s at z p l
  rcases b with _ | _ | _ | _ <;> try exact z
  obtain ⟨l1, l2, l3, l4, l5⟩ := l _ _ _ _ rfl; refine (ring_al.1 z).resolve_right fun u => Bool.eq_false_iff.1 u.2 ?_
  simp only [World.at, ring_def] at p; have p := fun r u => p _ (mem_append_right _ mem_cons_self) r (mem_append_left _ u) rfl
  simp only [e5, l1, l2, l3, Bool.and_eq_true, decide_true, true_and, Option.all_eq_true, isPerm_iff, all_eq_true, Bool.or_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at p ⊢
  refine ⟨⟨l4, ?_⟩, fun r u => by have := p r u; grind⟩
  refine Decidable.or_iff_not_imp_left.2 fun n => ?_; split; exact decide_eq_true (l5 (by grind) (by grind) _ _ rfl); rfl
theorem send_quiet {s f} (l : Loc E w h c (.send s f)) : let v := onSend E w i h c f; Shape v → Coins v → .quiet ∈ v.alarm → .quiet ∈ w.alarm := by
  unfold onSend; extract_lets x p key w1 fee n v; intro a b z; have e : v.forms = (key, f) :: w.forms := by simp only [v, w1, World.at, ring_def]
  have z : .quiet ∈ w1.alarm := z
  unfold Shape Coins at *; rw [e] at a b; clear e; clear_value key; refine ((ring_al.1 z).resolve_right fun u => Bool.eq_false_iff.1 u.2 ?_) |> ring_al.1 |>.resolve_right (nomatch ·.1)
  simp only [l.1, l.2.1, Bool.and_eq_true, true_and, Option.all_eq_true, isPerm_iff, all_eq_true, Bool.or_eq_true, bne_iff_ne, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨l.2.2, fun g u => ?_⟩; have a := a _ mem_cons_self g (mem_cons_of_mem _ u); have b := b _ mem_cons_self g (mem_cons_of_mem _ u); dsimp only at a b
  exact ⟨⟨by grind, Decidable.or_iff_not_imp_left.2 fun n => b.1 (Ne.symm n)⟩, fun y m t n => Decidable.or_iff_not_imp_left.2 fun k => b.2 y m t n (Decidable.not_not.1 k)⟩
theorem emit_quiet {o} (a : w.hosts[i]? = some h) (l : Loc E w h ((w.chain (P.tip h.st)).getD []) o) (p : Pairs (emit E i co w o)) : .quiet ∈ (emit E i co w o).alarm → .quiet ∈ w.alarm := by
  unfold emit at p ⊢; rw [a] at p ⊢; cases o <;> dsimp only at p ⊢
  case ask => exact ask_quiet l p.2.2
  case send => exact send_quiet l p.1 p.2.1
  case serv => exact l.elim
  case job => exact fun z => ((ring_al.1 z).resolve_right fun u => Bool.eq_false_iff.1 u.2 (by simpa only [Loc, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, Option.any_eq_true, and_assoc, Option.mem_def] using l)) |> ring_al.1 |>.resolve_right (nomatch ·.1)
  all_goals simp [onShow, ring_al]
end LedgerRules.HushGames
