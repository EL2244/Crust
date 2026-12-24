import Proofs.WireCompleteness
import Proofs.LiveCut
import HostPrograms.BlockPacker
/-! Words of bundles run; a test that refuses more makes fewer calls. -/
set_option linter.deprecated false
namespace PrimeDesign
variable {α β : Type} {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop}
def Pre (E : Env) (p q : Pg α) : Prop := Cost E p (q.log E).length ∧ ∀ a, p.run E = some a → q.run E = some a
theorem Pre.rfl {p : Pg α} : Pre E p p := ⟨c_self, fun _ h => h⟩
theorem Pre.bind {p q : Pg α} {f g : α → Pg β} (h1 : Pre E p q) (h2 : ∀ a, Pre E (f a) (g a)) : Pre E (p >>= f) (q >>= g) := by
  refine ⟨?_, fun b h => let ⟨a, h3, h4⟩ := run_some h; (run_ok (h1.2 a h3)).trans ((h2 a).2 b h4)⟩
  cases hp : p.run E with
  | some a => rw [log_ok (h1.2 a hp), List.length_append]; exact h1.1.bind fun _ e => by cases e.symm.trans hp; exact (h2 a).1
  | none =>
    refine (h1.1.bind (m := 0) fun _ e => by cases e.symm.trans hp).le ?_
    show _ ≤ ((q.bind g).log E).length
    rw [log_bind, List.length_append]; omega
theorem Pre.need {p q : Prop} [Decidable p] [Decidable q] (h1 : p → q) : Pre E (need p) (need q) :=
  ⟨Cost.need.le, fun _ h => ok_true.mp (ok_need.mpr (h1 (ok_need.mp (ok_true.mpr h))))⟩
theorem Pre.mapM {f g : α → Pg β} (h1 : ∀ a, Pre E (f a) (g a)) : ∀ {l : List α}, Pre E (l.mapM f) (l.mapM g)
  | [] => by rw [List.mapM_nil, List.mapM_nil]; exact .rfl
  | a :: l => by rw [List.mapM_cons, List.mapM_cons]; exact (h1 a).bind fun _ => (Pre.mapM h1).bind fun _ => .rfl
theorem pre_block (acc v s) : Pre E (block c Hi acc v s) (block c Hi (fun _ _ _ => true) v s) :=
  Pre.rfl.bind fun _ => Pre.rfl.bind fun _ => Pre.rfl.bind fun _ => (Pre.mapM fun _ => Pre.rfl.bind fun _ => Pre.rfl.bind fun _ => Pre.rfl.bind fun _ =>
    Pre.rfl.bind fun _ => (Pre.need fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Eq.refl _⟩).bind fun _ => .rfl).bind fun _ => .rfl
theorem c_roots {b : Body} {e} : Cost E (b.roots e) (17 + b.eff.ins.length * 2 + b.eff.rks.length * 2) :=
  ((c_m _).bind fun _ _ => (c_txid _).bind fun _ _ => (Cost.mapM (n := 1) fun _ _ => .h).bind fun _ _ => (Cost.mapM (n := 1) fun _ _ => .h).bind fun _ _ =>
    Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure).le (by rw [List.length_zip]; omega)
/-- The calls that give the roots. -/
def Body.keys (b : Body) (e : Nat) (m : W × W) : List Call := (.fee, [b.eff.fcw, num b.fee, b.chg, .ofInt 256 b.eff.vb, num e, m.2]) :: (.af, [b.eff.fcw, m.1]) ::
  ((b.eff.rks.zip b.pairs).map fun x => (.dg, [x.1, m.2, (asc x.2).1, (asc x.2).2])) ++ b.eff.rks.map fun r => (.au, [r, m.1])
theorem all2_app {R : α → β → Prop} {l' m'} (h2 : All2 R l' m') : ∀ {l m}, All2 R l m → All2 R (l ++ l') (m ++ m')
  | _, _, .nil => h2 | _, _, .cons a b => .cons a (all2_app h2 b)
theorem all2_ml {γ : Type} {R : γ → β → Prop} {f : α → γ} : ∀ {l m}, All2 (fun a b => R (f a) b) l m → All2 R (l.map f) m
  | _, _, .nil => .nil | _, _, .cons a b => .cons a (all2_ml b)
theorem roots_open {b : Body} {e rs} (h1 : Ok E C (b.roots e) rs) : ∃ m, All2 (fun u w => Hs E C u.1 u.2 w) (b.keys e m) rs := by
  simp only [Body.roots, dRoot, aRoot, fRoot, ok_bind, ok_pure, ok_mapM, ok_h] at h1
  obtain ⟨m, _, t, _, d, h2, a, h3, f, h4, g, h5, rfl⟩ := h1
  exact ⟨(m, t), .cons h4 (.cons h5 (all2_app (all2_ml h3) (all2_ml h2)))⟩
theorem keys_nodup {b : Body} {e m} (h1 : b.eff.rks.Nodup) (h2 : b.pairs.length = b.eff.rks.length) : (b.keys e m).Nodup := by
  have : (b.eff.rks.zip b.pairs).Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp (by rwa [List.map_fst_zip (Nat.le_of_eq h2.symm)])
  refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_append.mpr ⟨List.pairwise_map.mpr (this.imp fun n k => n (List.cons.inj (Prod.mk.inj k).2).1),
    List.pairwise_map.mpr (h1.imp fun n k => n (List.cons.inj (Prod.mk.inj k).2).1), fun x hx y hy k => ?_⟩⟩⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; cases k
theorem bkeys_len {b : Body} {e m} (h2 : b.pairs.length = b.eff.rks.length) : (b.keys e m).length = 2 * b.pairs.length + 2 := by
  simp only [Body.keys, List.length_append, List.length_cons, List.length_map, List.length_zip]; omega
/-- What pile gives of one transaction. -/
structure Pk (c : Cfg) (E : Env) (C : Ev → Prop) (b : Body) : Prop where
  m : ∃ m, Ok E C b.eff.m m
  len : b.pairs.length = b.eff.rks.length ∧ 2 * b.pairs.length + 2 ≤ c.room ∧ b.eff.rks.length + b.eff.ins.length ≤ 21000
  nd : b.eff.rks.Nodup
theorem c_word (hc : c.Ok) {b : Body} {e} (k : Pk c E C b) : Cost E (b.word c e) (2 ^ 18) := by
  have := k.len
  refine (c_roots.bind (m := 4 * (2 * b.pairs.length + 2) + 2 + 1) fun rs h => ?_).le
  obtain ⟨m, h2⟩ := roots_open (ok_true.mpr h)
  rw [← bkeys_len (e := e) (m := m) k.len.1, h2.len, ← (sorted_perm rs).length_eq]
  exact (name_cost hc).bind fun _ _ => .h
theorem word_tot (G : Good E C) (hc : c.Ok) {b : Body} {e} (k : Pk c E C b) : Tot E C (b.word c e) (Ok E C (b.word c e)) (2 ^ 18) := by
  have := k.len
  obtain ⟨m, hm⟩ := k.m
  obtain ⟨t, ht⟩ := m_txid hm
  have r : Tot E C (b.roots e) (fun _ => True) (17 + b.eff.ins.length * 2 + b.eff.rks.length * 2) :=
    ((hm.tot (c_m _)).bind fun _ _ _ => (ht.tot (c_txid _)).bind fun _ _ _ => (Tot.mapM (n := 1) fun _ _ => .h).bind fun _ _ _ => (Tot.mapM (n := 1) fun _ _ => .h).bind fun _ _ _ =>
      Tot.h.bind fun _ _ _ => Tot.h.bind fun _ _ _ => .pure (n := 0) trivial).le (by rw [List.length_zip]; omega)
  refine Tot.mono (r.bind (R := fun _ => True) (m := 4 * (2 * b.pairs.length + 2) + 2 + 1) fun rs h _ => ?_) (fun _ h _ => h) (by omega)
  obtain ⟨m, h2⟩ := roots_open h
  have l : (sorted rs).length = 2 * b.pairs.length + 2 := by rw [← bkeys_len (e := e) (m := m) k.len.1, h2.len, (sorted_perm rs).length_eq]
  refine l ▸ (name_tot hc (by omega) (sorted_lt (h2.pairwise (fun _ _ _ _ a b n k => n (Prod.ext (G.hs a (k ▸ b)).1 (G.hs a (k ▸ b)).2))
    (keys_nodup k.nd k.len.1))) fun z => ?_).bind fun _ _ _ =>
    Tot.h.mono (fun _ _ _ => trivial) (Nat.le_refl _)
  · obtain ⟨_, _, h, _⟩ := h2.right _ (mem_sorted.mp z); exact G.ne0 h rfl
theorem word_chg (G : Good E C) (hc : c.Ok) {b b' : Body} {e w} (h1 : Ok E C (b.word c e) w) (h2 : Ok E C (b'.word c e) w) : b.chg = b'.chg ∧ w ≠ 0 := by
  simp only [Body.word, ok_bind, ok_h] at h1 h2
  obtain ⟨rs, a1, A, a2, a3⟩ := h1
  obtain ⟨rs', b1, A', b2, b3⟩ := h2
  cases (List.cons.inj (G.hs a3 b3).2).1
  have e : sorted rs = sorted rs' := by rw [← (name_op a2).2.1, ← (name_op b2).2.1, op_inj G hc (name_op a2).1 (name_op b2).1]
  obtain ⟨m, k1⟩ := roots_open a1
  obtain ⟨m', k2⟩ := roots_open b1
  obtain ⟨f, hf, k3, _⟩ := k1.left _ List.mem_cons_self
  obtain ⟨u, hu, k4, _⟩ := k2.right f (mem_sorted.mp (e ▸ mem_sorted.mpr hf))
  have k := G.hs k3 k4
  refine ⟨?_, G.ne0 a3⟩
  simp only [Body.keys, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hu
  rcases hu with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact (List.cons.inj (List.cons.inj (List.cons.inj k.2).2).2).1
  all_goals cases k.1
/-- The name of the words of bs. -/
def wdn (c : Cfg) (e : Nat) (bs : List Body) : Pg W := do name c .wd (sorted (← bs.mapM (·.word c e)))
theorem c_wdn (hc : c.Ok) {bs : List Body} {e} (k : ∀ b ∈ bs, Pk c E C b) : Cost E (wdn c e bs) (bs.length * (2 ^ 18 + 4) + 2) :=
  ((Cost.mapM fun b hb => c_word hc (k b hb)).bind (m := 4 * bs.length + 2) fun ws h => by
    rw [(ok_mapM.mp (ok_true.mpr h)).len, ← (sorted_perm ws).length_eq]; exact name_cost hc).le
theorem wdn_tot (G : Good E C) (hc : c.Ok) {bs : List Body} {e} (k : ∀ b ∈ bs, Pk c E C b) (hr : bs.length ≤ c.room)
    (hn : (bs.flatMap (·.words)).Nodup) : Tot E C (wdn c e bs) (fun _ => True) (bs.length * (2 ^ 18 + 4) + 2) := by
  refine ((Tot.mapM fun b hb => word_tot G hc (k b hb)).bind (m := 4 * bs.length + 2) fun ws _ h => ?_).le
  rw [h.len, ← (sorted_perm ws).length_eq] at hr ⊢
  refine (name_tot hc hr (sorted_lt (h.pairwise (fun _ _ _ _ a b n k => ?_) (List.pairwise_flatMap.mp hn).2)) fun z => ?_).mono (fun _ _ _ => trivial) (Nat.le_refl _)
  · exact n _ List.mem_cons_self _ List.mem_cons_self (word_chg G hc a (k ▸ b)).1
  · obtain ⟨_, _, h, _⟩ := h.right _ (mem_sorted.mp z); exact (word_chg G hc h h).2 rfl
theorem Cost.mapS {f : α → Pg β} {n : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, Cost E (f a) (n a)) → Cost E (l.mapM f) (l.map n).sum
  | [], _ => by rw [List.mapM_nil]; exact .pure
  | a :: l, h1 => by
    rw [List.mapM_cons]; exact (h1 a List.mem_cons_self).bind fun _ _ => (Cost.mapS fun a ha => h1 a (List.mem_cons_of_mem _ ha)).bind (m := 0) fun _ _ => .pure
theorem Tot.all2 {γ : Type} {f : α → Pg β} {R : γ → β → Prop} {n : γ → Nat} : ∀ {l m}, All2 (fun a u => Tot E C (f a) (R u) (n u)) l m →
    Tot E C (l.mapM f) (All2 R m) (m.map n).sum
  | _, _, .nil => by rw [List.mapM_nil]; exact .pure .nil
  | _, _, .cons a b => by rw [List.mapM_cons]; exact a.bind fun _ _ h2 => (Tot.all2 b).bind (m := 0) fun _ _ h3 => .pure (.cons h2 h3)
theorem all2_self {R : α → α → Prop} : ∀ {l}, (∀ a ∈ l, R a a) → All2 R l l
  | [], _ => .nil | a :: _, h => .cons (h a List.mem_cons_self) (all2_self fun a ha => h a (List.mem_cons_of_mem _ ha))
theorem lots_sum (K k : Nat) : ∀ us : List Lot, (us.map fun u => u.l.length * K + k).sum = (us.flatMap (·.l)).length * K + us.length * k
  | [] => by simp
  | u :: us => by simp only [List.map_cons, List.sum_cons, lots_sum K k us, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]; omega
theorem sub_filter {l m : List (W × α)} (h1 : l.Sublist m) (h2 : (m.map (·.1)).Nodup) : m.filter (·.1 ∈ l.map (·.1)) = l := by
  induction h1 with
  | slnil => rfl
  | cons a s ih =>
    obtain ⟨h3, h4⟩ := List.nodup_cons.mp h2
    rw [List.filter_cons_of_neg (by exact fun h => h3 ((s.map _).subset (of_decide_eq_true h))), ih h4]
  | cons_cons a s ih =>
    obtain ⟨h3, h4⟩ := List.nodup_cons.mp h2
    rw [List.filter_cons_of_pos (by exact decide_eq_true List.mem_cons_self)]
    refine congrArg _ ((List.filter_congr fun b hb => decide_eq_decide.mpr ?_).trans (ih h4))
    exact ⟨fun h => (List.mem_cons.mp h).resolve_left fun e => h3 (e ▸ List.mem_map_of_mem hb), List.mem_cons_of_mem _⟩
end PrimeDesign
