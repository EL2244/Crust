import Proof.ReadPrimitives
import Validator.HeaderCalls
import Validator.LedgerState
import RecursiveGate.CallGraphParse
import RecursiveGate.HeaderHash
import ServiceChild.KeyedSteps
/-! Off a pair, listed messages, keyed steps, lanes and headers have distinct values. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits RecursiveGate RecursiveGate.CipherLift List
variable {S : Set Call} {Λ : List (List U)}
def Cl (S : Set Call) : Prop := ∀ u v, Tied S u → Tied S v → (real u).1 = (real v).1 → u = v
def Ed (S : Set Call) (z : TowerProofs.Rows.In) (d : TowerProofs.Rows.D) : Prop := ∃ u, Tied S u ∧ z = zi (toCu u) ∧ d = cD (toD (real u).1)
/-- u is tied and ends a chain from IV that spells w -/
def Sp (S : Set Call) (u : Call) (w : List U) : Prop := Tied S u ∧ Ps (Ed S) (zi (toCu u)) (cD (toD IV)) (w.map (·.toBitVec))
theorem toD_inj {x y : W} (e : toD x = toD y) : x = y := congrArg ofD e
theorem Cl.ps (n : Cl S) {z k w k' w'} (a : Ps (Ed S) z k w) (b : Ps (Ed S) z k' w') : w = w' :=
  (a.uniq (by rintro _ _ _ - - ⟨u, p, rfl, rfl⟩ ⟨v, q, rfl, r⟩; rw [n u v p q (toD_inj (cD_inj r))]) b).2
def Pre0 (S : Set Call) (f : ℕ) (k : W) (w : List U) : Prop := f = 1 ∧ k = IV ∧ w = [] ∨ f = 0 ∧ ∃ y, Sp S y w ∧ k = (real y).1
theorem sp_step {f e m k w} {l : List U} (p : Pre0 S f k w) (h : m ≤ 8 ∧ m ≤ l.length) (x : e = 0 ∨ e = 10) : let u : Call := ⟨0, .ofNat (8 * m + 2 ^ 32 * (f + e)), k, w4 l 0, w4 l 4⟩; u ∈ S → Sp S u (w ++ l.take m) := by
  intro u s
  obtain ⟨a, b, c⟩ := lf_z (t := 0) (n := 8 * m) (f := f + e) (x := (toD k, toD (w4 l 0), toD (w4 l 4))) (by rcases p with p | p <;> omega)
  have z : wz (zi (toCu u)) = (l.take m).map (·.toBitVec) := c.trans (by
    show take _ ((range 8).map fun i => (l.getD i 0).toBitVec) = _
    refine ext_getElem (by simp; omega) fun i _ v => ?_
    simp only [length_map, length_take] at v; simp [getElem?_eq_getElem (show i < l.length by omega)])
  unfold Sp; rw [map_append, ← z]
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, y, q, rfl⟩ := p
  · exact ⟨.key s (.inl rfl), .st a ((b 2).trans (by rcases x with rfl | rfl <;> rfl)) ((b 0).trans (by rcases x with rfl | rfl <;> rfl))⟩
  · exact ⟨.next s q.1 rfl, .nx a ((b 2).trans (by rcases x with rfl | rfl <;> rfl)) ((b 0).trans (by rcases x with rfl | rfl <;> rfl)) ⟨y, q.1, rfl, rfl⟩ q.2⟩
theorem sp_chunk : ∀ j {f k w} (l : List U), Pre0 S f k w → 8 * j ≤ l.length ∧ l.length ≤ 8 * j + 8 → let y := chunk real 0 10 0 j (8 * l.length) f k l; (∀ u ∈ y.1, u ∈ S) → ∃ u, Sp S u (w ++ l) ∧ (real u).1 = y.2
  | 0, _, _, _, l, p, h, s => ⟨_, by have := sp_step p ⟨by omega, le_rfl⟩ (.inr rfl) (s _ (.head _)); rwa [take_length] at this, rfl⟩
  | j + 1, _, _, _, l, p, h, s => by
    have := sp_chunk j (l.drop 8) (.inr ⟨rfl, _, sp_step (m := 8) p ⟨le_rfl, by omega⟩ (.inl rfl) (s _ (.head _)), rfl⟩) (by simp; omega)
    rw [append_assoc, take_append_drop, show 8 * (l.drop 8).length = 8 * l.length - 64 by simp; omega] at this; exact this fun u m => s u (.tail _ m)
theorem len_l (l : List W) : (l.flatMap W.l).length = 4 * l.length := by induction l <;> simp_all [W.l]; omega
theorem l_inj : ∀ {a b : List W}, a.flatMap W.l = b.flatMap W.l → a = b
  | [], [], _ => rfl
  | [], _ :: _, e | _ :: _, [], e => nomatch e
  | ⟨_, _, _, _⟩ :: _, ⟨_, _, _, _⟩ :: _, e => by simp only [flatMap_cons, W.l, cons_append, nil_append, cons.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e; rw [l_inj e]
abbrev Ca := LedgerRules.Safe.Call W4
def wds (a : Ca) : List U := (tag c0 0 a.1 :: c0.chid :: a.2.map ofW).flatMap W.l
theorem sp_msg {a : Ca} (s : ∀ u ∈ (Msg.run c0 (a.1, a.2.map ofW)).1, u ∈ S) : ∃ u, Sp S u (wds a) ∧ (real u).1 = H c0 a.1 (a.2.map ofW) := by
  have l : (wds a).length = 4 * (a.2.map ofW).length + 8 := len_l _
  have := sp_chunk (S := S) (((a.2.map ofW).length + 1) / 2) (wds a) (.inl ⟨rfl, rfl, rfl⟩) (by omega)
  rw [show 8 * (wds a).length = 64 + 32 * (a.2.map ofW).length by omega] at this; exact this s
/-- x stands for the message a -/
inductive Cd (S : Set Call) (pk : W4) : Call ⊕ List U → Ca → Prop
  | tag {u a} : a.1 < 2 ^ 64 → Sp S u (wds a) → Cd S pk (.inl u) a
  | key {u k g w} : u = stepC [k, g, ⟨w, 0, 0, 0⟩] → Cd S pk (.inl u) (1044, [k, g, ⟨w, 0, 0, 0⟩])
  | ln {l a} : WfQuad a.1 a.2 → l = lanesQuad pk a.1 a.2 → Cd S pk (.inr l) a
theorem Cd.uniq (n : Cl S) {pk x a b} (p : Cd S pk x a) (q : Cd S pk x b) : a = b := by
  have k : ∀ {l a}, ¬ Sp S (stepC l) (wds a) := fun {l a} s => by
    obtain ⟨x, y, z⟩ := lf_z (t := 0) (n := 40) (f := 27) (x := (toCu (stepC l)).2.2) (by omega)
    have := congrArg length ((n.ps s.2 (.st x (y 2) (y 0))).trans z); rw [length_map, wds, len_l] at this; change _ = 5 at this; omega
  cases p <;> cases q
  · next p s q t =>
    have e := cons.inj (l_inj (map_injective_iff.2 (fun _ _ => UInt64.eq_of_toBitVec_eq) (n.ps s.2 t.2)))
    have : a.1 % 2 ^ 64 = b.1 % 2 ^ 64 := congrArg (·.c.toNat) e.1
    exact Prod.ext (by omega) (map_injective_iff.2 (fun _ _ => congrArg toW) (cons.inj e.2).2)
  · subst_vars; exact (k ‹_›).elim
  · subst_vars; exact (k ‹_›).elim
  · next e _ _ _ f => exact congrArg (fun u => (1044, [toW u.k, toW u.p, toW u.q])) (e.symm.trans f)
  · next p s q t => have := lanesQuad_inj pk p q (s.symm.trans t); exact Prod.ext this.1 this.2
abbrev hS : Call ⊕ List U → W := Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0
abbrev In' (S : Set Call) (Λ : List (List U)) : Call ⊕ List U → Prop := Sum.elim (Tied S) fun l => l ∈ Λ ∧ l.length = 21
theorem cl_of (n : ¬ Pair hS (In' S Λ)) : Cl S := fun u v a b e => by_contra fun d => n ⟨.inl u, a, .inr ⟨.inl v, b, mt Sum.inl.inj d, e⟩⟩
theorem nc_of (n : ¬ Pair hS (In' S Λ)) {pk G D} (h : ∀ a ∈ D, ∃ x, In' S Λ x ∧ Cd S pk x a ∧ toW (hS x) = G a.1 a.2) : NC G .z D := by
  refine ⟨fun a u b v e => ?_, fun a u e => ?_⟩ <;> obtain ⟨x, p, q, r⟩ := h a u
  · obtain ⟨y, p', q', r'⟩ := h b v
    obtain rfl : x = y := by_contra fun d => n ⟨x, p, .inr ⟨y, p', d, congrArg ofW (r.trans (e.trans r'.symm))⟩⟩
    exact q.uniq (cl_of n) q'
  · exact n ⟨x, p, .inl (congrArg ofW (r.trans e))⟩
/-! headers -/
variable {k : W} (hk : k = dk "pq shielded testagg") {m : List TowerField.K}
include hk
theorem chn_tied {a} : ∀ j, let y := chn (cf real) (toD k) m a j; (∀ u ∈ y.1 :: y.2, ofCu u ∈ S) → ∀ u ∈ y.1 :: y.2, Tied S (ofCu u)
  | 0, s => forall_mem_singleton.2 (.key (s _ (.head _)) (.inr hk))
  | j + 1, s => have i := chn_tied j fun u v => s u (.tail _ v); forall_mem_cons.2 ⟨.next (s _ (.head _)) (i _ (.head _)) rfl, i⟩
theorem tr_tied : ∀ h a n f, let y := tr (cf real) (toD k) m h a n f; (∀ u ∈ y.1 :: y.2, ofCu u ∈ S) → ∀ u ∈ y.1 :: y.2, Tied S (ofCu u)
  | 0, _, _, _ => chn_tied hk _
  | h + 1, a, n, f => by
    unfold tr; split; exact tr_tied h a n f
    have p := tr_tied h a (2 ^ h) false; have q := tr_tied h (a + 2 ^ h) (n - 2 ^ h) false
    simp only [forall_mem_cons, forall_mem_append] at p q ⊢
    exact fun ⟨x, y, z, v, w⟩ => ⟨.key x (.inr hk), (p ⟨y, v⟩).1, (q ⟨z, w⟩).1, (p ⟨y, v⟩).2, (q ⟨z, w⟩).2⟩
theorem head_inj (n : Cl S) {m'} (l : m.length ≤ 2048 ∧ m'.length ≤ 2048) (e : (xof (cf real) (toD k) m 0).1 = (xof (cf real) (toD k) m' 0).1)
    (s : ∀ n ∈ [m, m'], let y := top (cf real) (toD k) n; ∀ u ∈ y.1 :: y.2, ofCu u ∈ S) : m = m' := by
  have := nocol (c := cf real) (B := fun u => Tied S (ofCu u)) fun u v a b e => congrArg toCu (n _ _ a b (toD_inj e))
  exact by_contra fun d => this ⟨(_, xo (cf real) (cD (toD k), ⟨m, l.1⟩)), (_, xo (cf real) (cD (toD k), ⟨m', l.2⟩)), ⟨rfl, tr_tied hk _ _ _ _ (s _ (.head _))⟩, ⟨rfl, tr_tied hk _ _ _ _ (s _ (.tail _ (.head _)))⟩, fun x => d (congrArg (·.1.2.1) x), rfl, congrArg cD e⟩
end ReadStatement
