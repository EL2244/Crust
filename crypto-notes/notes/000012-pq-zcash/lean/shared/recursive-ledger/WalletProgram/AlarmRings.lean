import WalletProgram.OnceWorldSide
import WalletProgram.LiveClauses
/-! LIVE, the two rings at a request: what they say, and what an output does to know and stop. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {E : Env N} {w v : World P} {h : Host P} {i m id : Nat} {q : P.Req} {c : Chain N} {co : N.I}
theorem liveOk_of (s : liveS E w h) (r : liveR E w h) (d : ∀ a ∈ h.armed, liveD E w h a) : liveOk E w h = true := by
  unfold liveOk; refine Bool.and_eq_true_iff.2 ⟨?_, all_eq_true.2 fun a u => ?_⟩
  · by_cases o : owedA E w h; rw [s o, r o]; simp
    unfold owedA at o; cases x : h.able E w; simp; simp only [x, true_and] at o; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inl (by simp; omega)
  · cases o : a.owe; rfl; have := d a u _ o; cases x : h.able E w; simp; simp only [x, true_imp_iff] at this; simp only [Option.all_some, Bool.or_eq_true, decide_eq_true_eq]; omega
theorem first_none {x} (f : w.first x = none) (j) : w.asked j x = false := by
  simp only [World.first, find?_eq_none] at f; refine Bool.eq_false_iff.2 fun a => ?_; obtain ⟨r, u, a⟩ := any_eq_true.1 a; obtain ⟨k, u⟩ := mem_iff_getElem?.1 u
  exact f (r, k) (mem_zipIdx_iff_getElem?.2 u) (by simp_all)
theorem ask_live (a : w.hosts[i]? = some h) : let v := onAsk E w i h c co m id q; let u : Bool := actOf E w h m id q matches some (.pay ..)
    (.live ∈ v.alarm → .live ∈ w.alarm ∨ ∃ y ln lg d, actOf E w h m id q = some (.pay y ln lg d) ∧
      (((id, P.about q) ∉ h.ln.know ∧ h.ln.mix = false ∧ ∃ r ∈ w.recs, r.use = true ∧ r.id ≠ id ∧ (r.id, P.about r.q) ∈ h.ln.know ∧ N.row r.seen.length = N.row c.length ∧ sub (P.ins r.q) (held E w h y.src c) = true ∧ c.length ≤ w.till (P.about r.q) ∧
        (r.id ∉ h.ln.stop ∧ (P.about r.q ∉ h.ln.nay ∨ (P.about r.q, h.own) ∈ h.ln.sig)) ∧ ∃ j ∈ P.ins r.q, j ∈ P.ins q) ∨ w.first (P.about q) = none ∧ lg = true ∧ ∃ z n, scr E w h m q = some (.pay z n) ∧ z.till + 8 < min y.till (c.length + 4 * N.life))) ∧
    ∀ t ∈ v.hosts[i]?, t.ln.know = (if u = true ∧ (id, P.about q) ∉ h.ln.know then [(id, P.about q)] else []) ++ h.ln.know ∧ ∀ j ∈ h.ln.stop, j ∈ t.ln.stop ∨ u = true ∧ j = id := by
  unfold onAsk; extract_lets who s arm x ks a new key w1 w2 w3 w4 w0 w5 owe w6 v u
  have e5 : w5.recs = w.recs ∧ w5.hosts = w.hosts.modify i (·.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r) := by simp only [w5, w0, w4, w3, w2, w1, ring_def, World.at, and_self]
  refine ⟨fun z => ?_, ?_⟩
  · have : .live ∈ w5.alarm := by
      simp only [v, w6] at z; generalize w5 = t at z ⊢; generalize a = b at z; rcases b with _ | _ | _ | _ <;> first | exact z | (simp only [at_al, ring_al] at z; grind)
    have f1 : locked w4 = locked w ∧ w4.first = w.first ∧ held E w4 = held E w := by simp only [w4, w3, w2, w1, ring_def]; exact ⟨rfl, rfl, rfl⟩
    have f2 : w0.first = w.first := by simp only [w0, w4, w3, w2, w1, ring_def]; rfl
    rw [show actOf E w h m id q = a from rfl, show scr E w h m q = s from rfl]
    rcases ring_al.1 this with t | ⟨-, t⟩
    · rcases ring_al.1 t with t | ⟨-, t⟩; exact .inl (by simpa [w4, w3, w2, w1, ring_al] using t)
      right; simp only [f1] at t; clear_value a; simp only [Bool.or_eq_false_iff, Bool.not_eq_false', all_eq_false, Bool.not_eq_true] at t; obtain ⟨⟨⟨t1, t2⟩, t3⟩, j, t4, t5⟩ := t; split at t3; rotate_left; cases t3
      obtain ⟨r, r1, r2⟩ := mem_flatMap.1 t4; split at r2; rotate_left; cases r2
      rename_i t; simp only [Bool.and_eq_true, bne_iff_ne, contains_iff_mem, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', and_assoc] at t
      exact ⟨_, _, _, _, rfl, .inl ⟨by simpa [new] using t1, t2, r, r1, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, by simpa using t.2.2.2.2.2.2, j, r2, by simpa using t5⟩⟩
    · right; rw [f2] at t; clear_value a s; split at t; rotate_left; cases t
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at t; exact ⟨_, _, _, _, rfl, .inr ⟨by simpa using t.1, rfl, _, _, rfl, by omega⟩⟩
  · have ua : u = (a matches some (.pay ..)) := rfl
    rw [ua]; simp only [v, w6]; generalize w5 = t at e5 ⊢; generalize a = b; clear ua; rcases b with _ | _ | _ | _ <;> simp only [World.at, ring_def, e5, getElem?_modify_eq, ‹w.hosts[i]? = _›] <;> rintro _ ⟨⟩ <;>
      simp [Host.arms, new, x]
    refine ⟨by split <;> simp [*], fun j u => by by_cases j = id <;> simp [*]⟩
theorem emit_live {o} (a : w.hosts[i]? = some h) (n : ∀ m j q, o ≠ .ask m j q) : let v := emit E i co w o; (.live ∈ v.alarm → .live ∈ w.alarm) ∧
    ∀ t ∈ v.hosts[i]?, ∀ j ∈ h.ln.stop, j ∈ t.ln.stop ∨ ∃ s f, o = .send s f ∧ w.asked j (N.txid (N.tx f)) = true := by
  unfold emit; rw [a]; cases o <;> first | exact absurd rfl (n _ _ _) | skip
  all_goals refine ⟨by simp [onSend, onShow, ring_al], ?_⟩; simp only [onSend, onShow, World.at, ring_def, getElem?_modify_eq, a]; intro t u; cases u
  case send =>
    intro j u; simp only [Host.arms, mem_filter, u, true_and]; generalize e : find? _ h.armed = p; cases p; simp
    rename_i r; have e := find?_some e; by_cases t : j = r.id; exact .inr ⟨_, _, rfl, t ▸ (Bool.and_eq_true_iff.1 e).1⟩; simp [t]
  case get => dsimp only; split <;> exact fun _ => .inl
  all_goals exact fun _ => .inl
theorem emit_less {o} (a : w.hosts[i]? = some h) : ∀ t ∈ (emit E i co w o).hosts[i]?, t.ln.stop ⊆ h.ln.stop ∧ t.ln.nay ⊆ h.ln.nay := by
  unfold emit; rw [a]; cases o
  case ask m id q =>
    dsimp only; unfold onAsk; extract_lets who s arm x ks a new key w1 w2 w3 w4 w0 w5 owe w6
    have e5 : w5.hosts = w.hosts.modify i (·.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r) := by simp only [w5, w0, w4, w3, w2, w1, ring_def, World.at]
    simp only [w6]; generalize w5 = t at e5 ⊢; generalize a = b; rcases b with _ | _ | _ | _ <;> simp only [World.at, ring_def, e5, getElem?_modify_eq, ‹w.hosts[i]? = _›] <;> rintro _ ⟨⟩ <;>
      first | exact ⟨filter_sublist.subset, filter_sublist.subset⟩ | exact ⟨fun _ u => u, fun _ u => u⟩
  all_goals simp only [onSend, onShow, World.at, ring_def, getElem?_modify_eq, a]; intro t u; cases u
  case send => exact ⟨filter_sublist.subset, fun _ u => u⟩
  case get => dsimp only; split <;> exact ⟨fun _ u => u, fun _ u => u⟩
  all_goals exact ⟨fun _ u => u, fun _ u => u⟩
theorem emits_less : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → ∃ t ∈ (os.foldl (emit E i co) w).hosts[i]?, t.e.fix = h.e.fix ∧ t.ln.stop ⊆ h.ln.stop ∧ t.ln.nay ⊆ h.ln.nay
  | [], _, h, a => ⟨h, a, rfl, fun _ u => u, fun _ u => u⟩
  | o :: os, _, _, a => let ⟨g, b, c, _⟩ := ((emit_ef a o).1.get a).1; let ⟨t, x, y, z⟩ := emits_less os b; have d := emit_less a g b; ⟨t, x, y.trans c, z.1.trans d.1, z.2.trans d.2⟩
theorem till_scr {x} (n : w.till x ≠ 0) : ∃ u ∈ w.recs, P.about u.q = x ∧ ∃ z k, u.scr = some (.pay z k) ∧ z.till = w.till x := by
  obtain ⟨u, a, b⟩ := mem_map.1 (till_mem n); have a := mem_filter.1 a; refine ⟨u, a.1, by simpa using a.2, ?_⟩
  change u.till = w.till x at b; rw [← b] at n ⊢; unfold Rec.till Rec.pay at n ⊢; split at n; exact ⟨_, _, ‹_›, by simp [*]⟩; simp at n
/-- n is superseded on the line kn: its act has another txid, or a later request shares one of its inputs I -/
def Sup (w : World P) (kn : List (Nat × N.I)) (n : Nat × N.I) (I : List N.I) : Prop := (∃ x, x ≠ n.2 ∧ (n.1, x) ∈ kn) ∨
  ∃ a b, kn = a ++ n :: b ∧ ∃ u ∈ w.recs, u.use = true ∧ (u.id, P.about u.q) ∈ a ∧ ∃ j ∈ P.ins u.q, j ∈ I
theorem Le.rk (x : Le w v) {r} (u : r ∈ w.recs) : ∃ s ∈ v.recs, s.use = r.use ∧ s.id = r.id ∧ s.q = r.q ∧ s.know = r.know ∧ s.seen = r.seen ∧ (r.ans = some none → s.ans = some none) := by
  obtain ⟨s, a, b⟩ := x.mem u; have e := b.k; simp only [Prod.mk.injEq] at e
  exact ⟨s, a, e.1, e.2.1, e.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2, fun t => (congrArg (·.ans) (b.2 (by simp [t]))).trans t⟩
theorem Sup.le (x : Le w v) {kn n I I'} (l) (s : I ⊆ I') : Sup w kn n I → Sup v (l ++ kn) n I' := .imp (fun ⟨y, a, b⟩ => ⟨y, a, mem_append_right _ b⟩) fun ⟨a, b, e, u, u1, u2, u3, j, j1, j2⟩ => by
  obtain ⟨t, t1, t2, t3, t4, -⟩ := x.rk u1; exact ⟨l ++ a, b, by simp [e], t, t1, t2.trans u2, by rw [t3, t4]; exact mem_append_right _ u3, j, t4 ▸ j1, s j2⟩
/-- two acts asked for one txid -/
def Two (w : World P) (i : Nat) : Prop := ∃ j x, j ≠ i ∧ w.asked i x = true ∧ w.asked j x = true
end LedgerRules.HushGames
