import WalletProgram.ScreenLiveness
import WalletProgram.PaymentDebt
/-! What outputs do to the arm of one act. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P} {h g : Host P} {i : Nat} {co : N.I} {a : Arm N}
def The (l : List (Arm N)) (a : Arm N) : Prop := a ∈ l ∧ ∀ b ∈ l, b.id = a.id → b = a
theorem The.map {l} {f : Arm N → Arm N} (t : The l a) (e : ∀ b, (f b).id = b.id) : The (l.map f) (f a) := ⟨mem_map_of_mem t.1, fun b m x => by obtain ⟨c, u, rfl⟩ := mem_map.1 m; rw [t.2 c u (by rwa [e, e] at x)]⟩
theorem The.find {l} (t : The l a) : l.find? (·.id == a.id) = some a := by
  cases e : l.find? (·.id == a.id); exact absurd (find?_eq_none.1 e a t.1) (by simp); rw [t.2 _ (mem_of_find?_eq_some e) (by simpa using find?_some e)]
def goodF (E : Env N) (w : World P) (c : Chain N) (f : N.Form) (r : Arm N) : Bool := valid E w w.best f && (!(c.take P.bound.1).all N.full || r.top < N.fee f || N.top f ≤ N.fee f || match w.acts[r.id]? with | some (.pay a lane ..) => lane || a.cap < 2 * N.fee f | _ => true)
def oweA (E : Env N) (w : World P) (h : Host P) (c : Chain N) (id : Nat) (x : N.I) (z : Pay N.I) : Option Nat := if h.ready E w && (w.first x).isNone && (keyOf E w z.src).any (fun k => k.2.1.all fun p => w.means.contains (p, id)) then some (min z.till (c.length + N.life)) else none
/-- one output: f maps the arms -/
def Emy (E : Env N) (i : Nat) (w v : World P) (h g : Host P) (f : Arm N → Arm N) : Out N P.Get P.Req P.Job → Prop
  | .ask m j q => let s := ((h.who E m).bind (devB E w · q N.gen)).map (·.1); let c := (w.chain (P.tip h.st)).getD []
    ∃ r, v.recs = w.recs ++ [r] ∧ (r.h = i ∧ r.m = m ∧ r.id = j ∧ r.q = q ∧ r.who = h.who E m ∧ r.scr = s ∧ r.lie = false ∧ r.back = false ∧ r.ans = none) ∧ (∀ a, if a.id = j then m ∈ (f a).ms else f a = a) ∧
      (.consent ∉ v.alarm → (r.pay.isSome → r.use = true) ∧ (h.grp = none → h.shown.isSome → m = 0 ∧ ∀ a, The h.armed a → a.id = j → 0 ∉ a.ms)) ∧
      (∀ a, (f a).owe = a.owe ∨ a.owe = none ∧ (∃ y ln lg u, w.acts[j]? = some (.pay y ln lg u)) ∧ ∃ z n, s = some (.pay z n) ∧ (f a).owe = oweA E w h c j (P.about q) z) ∧
      ∀ a y ln lg u z n, The h.armed a → a.id = j → w.acts[j]? = some (.pay y ln lg u) → s = some (.pay z n) → r.use = true ∧ (j, P.about q) ∈ g.ln.know ∧ (f a).tx = some (P.about q) ∧ (f a).top = a.top ∧ (f a).t0 = if a.owe.isNone then c.length else a.t0
  | .send _ y => v.recs = w.recs ∧ (∀ a, (f a).owe = a.owe) ∧ ∀ a x, The h.armed a → a.tx = some x → if N.txid (N.tx y) = x then w.asked a.id x → (∀ j, w.asked j x → j = a.id) →
      f a = { a with top := max a.top (N.fee y), t0 := if goodF E w ((w.chain (P.tip h.st)).getD []) y a then w.best.length else a.t0 } else f a = a
  | _ => v.recs = w.recs ∧ ∀ a, f a = a
theorem ring_ok {g ok} (n : g ∉ (w.ring g ok).alarm) : ok = true := by cases ok; exact absurd mem_cons_self n; rfl
theorem pay_inv {r : Rec P} (t : r.pay.isSome) : ∃ z n, r.scr = some (.pay z n) := by unfold Rec.pay at t; split at t; exact ⟨_, _, ‹_›⟩; cases t
theorem emit_arm {o} (a : w.hosts[i]? = some h) : ∃ g f, (emit E i co w o).hosts[i]? = some g ∧ g.armed = h.armed.map f ∧ (∀ a, (f a).id = a.id) ∧ h.ln.know ⊆ g.ln.know ∧ w.alarm ⊆ (emit E i co w o).alarm ∧ Emy E i w (emit E i co w o) h g f o := by
  have dull {v : World P} (x : Kp (fun h => (h.armed, h.ln.know)) i w v) {p : Host P → (Arm N → Arm N) → Prop} (y : ∀ g, p g id) : ∃ g f, v.hosts[i]? = some g ∧ g.armed = h.armed.map f ∧ (∀ a, (f a).id = a.id) ∧ h.ln.know ⊆ g.ln.know ∧ p g f :=
    let ⟨g, b, c⟩ := x.get a; ⟨g, id, b, by simp [(Prod.mk.inj c).1], fun _ => rfl, (Prod.mk.inj c).2 ▸ fun _ => id, y g⟩
  unfold emit; rw [a]; cases o <;> dsimp only
  case ask m j q =>
    unfold onAsk; extract_lets who s arm x keyS ac new key w1 w2 w3 w4 w5 w6 owe w7
    have e6 : w6 = { w.at i (·.arms fun r => if r.id == j then { r with ms := m :: r.ms } else r) with alarm := w6.alarm } := by simp only [w6, w5, w4, w3, w2, w1, ring_def]; rfl
    have a6 : w6.hosts[i]? = some (h.arms fun r => if r.id == j then { r with ms := m :: r.ms } else r) := by rw [e6]; exact at_self a
    have r6 : w6.recs = w.recs := by rw [e6]; rfl
    have ow (z n) (e : s = some (.pay z n)) : owe = oweA E w h ((w.chain (P.tip h.st)).getD []) j x z := by unfold owe; rw [e, e6]; rfl
    have hp (b y ln lg u z n) (t : The h.armed b) (e : b.id = j) (p : w.acts[j]? = some (.pay y ln lg u)) (o : s = some (.pay z n)) : ac = some (.pay y ln lg u) := by
      simp only [ac, keyS, o, arm, ← e, t.find]; simpa [e] using p
    have ha (y) (e : ac = some y) : w.acts[j]? = some y := by unfold ac at e; split at e; cases e; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; exact e
    have al : w1.alarm ⊆ w6.alarm ∧ w.alarm ⊆ w1.alarm := by simp only [w6, w5, w4, w3, w2, w1, ring_def, World.at]; exact ⟨fun _ m => by simp only [mem_append] at m ⊢; simp only [m, or_true], subset_append_right ..⟩
    have cs (n : .consent ∉ w6.alarm) : ((∃ z n, s = some (.pay z n)) → ∃ y ln lg u, ac = some (.pay y ln lg u)) ∧ (h.grp = none → h.shown.isSome → m = 0 ∧ ∀ a, The h.armed a → a.id = j → 0 ∉ a.ms) := by
      obtain ⟨n1, n2⟩ := Bool.and_eq_true_iff.1 (ring_ok (mt (al.1 ·) n)); refine ⟨fun ⟨z, k, e⟩ => ?_, fun e t => ?_⟩
      · rw [if_neg (by simp [keyS, e]), e] at n2; have := (Bool.and_eq_true_iff.1 n2).2; rcases e' : ac with _ | _ | _ | _ <;> simp [e'] at this ⊢
      · have : m = 0 := by simpa [Host.g, e] using n1
        refine ⟨this, fun b u k => ?_⟩; split at n2; (revert t n2; cases h.shown <;> simp); have y := (Bool.and_eq_true_iff.1 n2).1; simp only [arm, ← k, u.find, this] at y; simpa using y
    by_cases e : ∃ y ln lg u, ac = some (.pay y ln lg u)
    · obtain ⟨_, _, _, _, e⟩ := e; simp only [w7, e, ring_def]; refine ⟨_, _, at_self a6, map_map .., fun b => by simp only [Function.comp]; (repeat' split) <;> rfl, by show _ ⊆ ite _ _ _; split <;> simp [Host.arms], (al.2.trans al.1).trans (subset_append_right ..), _, congrArg (· ++ _) r6, by simp [s, who], fun b => by by_cases k : b.id = j <;> simp [k], fun n => ⟨fun _ => rfl, (cs (mt (mem_append_right _) n)).2⟩, fun b => ?_, fun b y ln lg u z n t k p o => ?_⟩
      · by_cases k : b.id = j; rotate_left; simp [k]
        cases o : b.owe; rotate_left; simp [k, o]
        by_cases t : ∃ z n, s = some (.pay z n); obtain ⟨z, n, t⟩ := t; exact .inr ⟨rfl, ⟨_, _, _, _, ha _ e⟩, z, n, t, by simp [k, o, ow z n t, x]⟩
        left; simp only [Function.comp, k, beq_self_eq_true, ite_true, o]; show owe = none; unfold owe; cases s' : s; rfl; rename_i y; cases y <;> first | rfl | exact absurd ⟨_, _, s'⟩ t
      · refine ⟨rfl, ?_, by simp [k, x]⟩; show _ ∈ ite _ _ _; split; exact mem_cons_self; rename_i c; unfold new at c; simpa [Host.arms] using c
    · rw [show w7 = w6 by unfold w7; rcases e' : ac with _ | _ | _ | _ <;> first | rfl | exact absurd ⟨_, _, _, _, e'⟩ e]; refine ⟨_, _, a6, rfl, fun b => by split <;> rfl, fun _ => id, al.2.trans al.1, _, congrArg (· ++ _) r6, by simp [s, who], fun b => by by_cases k : b.id = j <;> simp [k], fun n => ⟨fun t => absurd ((cs n).1 (pay_inv t)) e, (cs n).2⟩, fun b => .inl (by dsimp only; split <;> rfl), fun b y ln lg u z n t k p o => absurd ⟨_, _, _, _, hp b y ln lg u z n t k p o⟩ e⟩
  case send y =>
    unfold onSend; extract_lets x p key w1 fee n; have e1 : w1 = { w with alarm := w1.alarm } := by simp only [w1, ring_def]
    refine ⟨_, _, at_self (by rw [e1]; exact a), rfl, fun b => by split <;> rfl, fun _ => id, by simp only [w1, ring_def, World.at, ← append_assoc]; exact subset_append_right .., by rw [e1]; rfl, fun b => by dsimp only; split <;> rfl, fun b z t e => ?_⟩; split
    · intro k o; subst z; cases u : p; exact absurd (find?_eq_none.1 u b t.1) (by simp [k, e, x])
      have := find?_some u; simp only [Bool.and_eq_true] at this; refine (if_neg (by simp [o _ this.1])).trans ?_; rw [e1]; simp only [e, x, ite_self]; rfl
    · refine if_pos ?_; cases u : p; rfl; have := find?_some u; simp only [Option.all_some, bne_iff_ne]; intro k; rw [t.2 _ (mem_of_find?_eq_some u) k, e] at this; simp_all [x]
  case get => exact dull (Kp.refl.at fun _ => by split <;> rfl) fun _ => ⟨fun _ => id, rfl, fun _ => rfl⟩
  case «show» => unfold onShow; simp only [ring_def]; exact dull (Kp.at Kp.refl.of) fun _ => ⟨fun _ m => by simp [World.at, m], rfl, fun _ => rfl⟩
  case keep => rw [ring_def]; exact ⟨h, id, a, by simp, fun _ => rfl, fun _ => id, subset_append_right .., rfl, fun _ => rfl⟩
  all_goals (try simp only [ring_def]); exact dull Kp.refl.of fun _ => ⟨fun _ m => by simp [m], rfl, fun _ => rfl⟩
end LedgerRules.HushGames
