import WalletProgram.ChainCredit
/-! The program's View against the flat list of txs, for any Sys read block by block. -/
namespace LedgerRules.HushGames
open List LedgerRules.HostCore
variable {N : Net} {X : Type} {S : Sys} (k : S.K) (rd : Chain N → N.Blk → Hd S × S.B)
def chG : Chain N → Ch S | [] => [] | b :: c => rd c b :: chG c
variable (ys : List N.Key) (f : N.Key → Ev N → List (Item N.I × X)) (hx : Ev N → X → Bool) (R : Nat → Item N.I × X → S.N → Prop)
def IsNew (y : N.Key) (c : Chain N) (b : N.Blk) (x : Item N.I × X) : Prop := ∃ t ∈ N.txs b, x ∈ f y (c, b, t)
/-- B: the birthday duty -/
structure VTie (B : Prop) (c : Chain N) : Prop where
  rid : ∀ {i j x x' n n'}, R i x n → R j x' n' → (S.nid n = S.nid n' ↔ x.1.id = x'.1.id)
  cl : ∀ y ∈ ys, Tidy (f y) hx (evs c)
  apart : ∀ {i j : Nat} {y y' x x'}, ys[i]? = some y → ys[j]? = some y' → x ∈ fnd (f y) (evs c) → x' ∈ fnd (f y') (evs c) → x.1.id = x'.1.id → i = j
  s1 : ∀ {b c' n}, b :: c' <:+ c → n ∈ S.scan k (rd c' b).2 → ∃ (i : Nat) (y : N.Key), ∃ x, ys[i]? = some y ∧ R i x n ∧ IsNew f y c' b x
  s2 : ∀ {b c' y x} {i : Nat}, B → b :: c' <:+ c → ys[i]? = some y → IsNew f y c' b x → ∃ n ∈ S.scan k (rd c' b).2, R i x n
  h1 : ∀ {b c' i x n}, b :: c' <:+ c → R i x n → S.hit k (rd c' b).2 n = true → ∃ t ∈ N.txs b, hx (c', b, t) x.2 = true
  h2 : ∀ {b c' y x n t} {i : Nat}, B → b :: c' <:+ c → ys[i]? = some y → R i x n → x ∈ fnd (f y) (evs c) → t ∈ N.txs b → hx (c', b, t) x.2 = true → S.hit k (rd c' b).2 n = true
variable {k rd ys f hx R}
theorem mem_chG {z} : ∀ {c}, z ∈ chG rd c ↔ ∃ b c', b :: c' <:+ c ∧ z = rd c' b
  | [] => by simp [chG]
  | b :: c => by
    simp only [chG, mem_cons, mem_chG (c := c), suffix_cons_iff]
    exact ⟨fun h => h.elim (⟨_, _, .inl rfl, ·⟩) fun ⟨_, _, u, v⟩ => ⟨_, _, .inr u, v⟩, fun ⟨_, _, u, v⟩ => u.imp (fun e => by cases e; exact v) (⟨_, _, ·, v⟩)⟩
theorem mem_evs {a : Ev N} : ∀ {c}, a ∈ evs c ↔ a.2.1 :: a.1 <:+ c ∧ a.2.2 ∈ N.txs a.2.1
  | [] => by simp [evs]
  | b :: c => by
    simp only [evs, mem_append, mem_reverse, mem_map, mem_evs (c := c), suffix_cons_iff, or_and_right]
    refine or_congr_left ⟨fun ⟨_, u, v⟩ => v ▸ ⟨rfl, u⟩, fun ⟨u, v⟩ => ?_⟩; cases u; exact ⟨_, v, rfl⟩
theorem evs_suf {c c' : Chain N} (s : c' <:+ c) : evs c' <:+ evs c := by
  obtain ⟨l, rfl⟩ := s; induction l with | nil => exact suffix_refl _ | cons _ _ i => exact i.trans (suffix_append ..)
theorem fnd_mono {f : Ev N → List (Item N.I × X)} {x} {l l' : List (Ev N)} (s : l ⊆ l') (m : x ∈ fnd f l) : x ∈ fnd f l' := mem_fnd.2 ((mem_fnd.1 m).imp fun _ ⟨u, v⟩ => ⟨s u, v⟩)
theorem fnd_new {y x} {c : Chain N} : x ∈ fnd (f y) (evs c) ↔ ∃ b c', b :: c' <:+ c ∧ IsNew f y c' b x := by
  rw [mem_fnd]; exact ⟨fun ⟨a, u, v⟩ => ⟨_, _, (mem_evs.1 u).1, _, (mem_evs.1 u).2, v⟩,
    fun ⟨b, c', s, t, u, v⟩ => ⟨(c', b, t), mem_evs.2 ⟨s, u⟩, v⟩⟩
theorem ev_below {b t} {c : Chain N} (m : t ∈ N.txs b) : ∃ l, (c, b, t) :: l <:+ evs (b :: c) ∧ evs c <:+ l ∧ ∀ u ∈ l, u ∈ evs c ∨ u.1 = c ∧ u.2.1 = b ∧ u.2.2 ∈ N.txs b := by
  obtain ⟨p, q, e⟩ := append_of_mem (mem_reverse.2 (mem_map_of_mem (f := (c, b, ·)) m))
  refine ⟨q ++ evs c, ⟨p, by simp [evs, e]⟩, suffix_append .., fun u v => (mem_append.1 v).symm.imp_right fun v => ?_⟩
  obtain ⟨_, w, rfl⟩ := mem_map.1 (mem_reverse.1 (e ▸ mem_append_right _ (.tail _ v) : u ∈ reverse _)); exact ⟨rfl, rfl, w⟩
theorem nd_inj {α β} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup → ∀ {a b}, a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, h, a, b, u, v, e => by
    have h := nodup_cons.1 h; rcases mem_cons.1 u with rfl | p <;> rcases mem_cons.1 v with rfl | q
    rfl; exact absurd (e ▸ mem_map_of_mem q) h.1; exact absurd (e ▸ mem_map_of_mem p) h.1; exact nd_inj h.2 p q e
theorem pw_all {α} {R : α → α → Prop} (s : ∀ a b, R a b → R b a) (r : ∀ a, R a a) : ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → R a b
  | _ :: _, .cons h t, a, b, u, v => by
    rcases mem_cons.1 u with rfl | p <;> rcases mem_cons.1 v with rfl | q; exact r _; exact h _ q; exact s _ _ (h _ p); exact pw_all s r t p q
variable {B} {c : Chain N} (V : VTie k rd ys f hx R B c)
include V
theorem VTie.suf {c'} (s : c' <:+ c) : VTie k rd ys f hx R B c' := have m := (evs_suf s).subset
  ⟨V.rid, fun y u => (V.cl y u).suf (evs_suf s), fun a b u v => V.apart a b (fnd_mono m u) (fnd_mono m v), fun t => V.s1 (t.trans s), fun z t => V.s2 z (t.trans s), fun t => V.h1 (t.trans s), fun z t a r u => V.h2 z (t.trans s) a r (fnd_mono m u)⟩
theorem VTie.box {e} (m : e ∈ (viewOf k (chG rd c)).box) : ∃ (i : Nat) (y : N.Key), ∃ x, ys[i]? = some y ∧ R i x e.x ∧ x ∈ fnd (f y) (evs c) := by
  rw [viewOf_eq] at m; obtain ⟨-, _, u, v⟩ := (box_spec _).1 e m; obtain ⟨_, w, rfl⟩ := mem_map.1 u; obtain ⟨b, c', s, rfl⟩ := mem_chG.1 w
  obtain ⟨i, y, x, a, r, n⟩ := V.s1 s v; exact ⟨i, y, x, a, r, fnd_new.2 ⟨_, _, s, n⟩⟩
theorem VTie.held1 (hB : B) {e} (m : e ∈ (viewOf k (chG rd c)).held) : ∃ (i : Nat) (y : N.Key), ∃ x, ys[i]? = some y ∧ R i x e.x ∧ x ∈ fnd (f y) (evs c) ∧ ∀ a ∈ evs c, hx a x.2 = false := by
  obtain ⟨i, y, x, a, r, n⟩ := V.box (mem_filter.1 m).1; refine ⟨i, y, x, a, r, n, fun u v => Bool.eq_false_iff.2 fun h => ?_⟩; have v := mem_evs.1 v
  simpa [V.h2 hB v.1 a r n v.2 h] using ((held_spec k _).1 e m).2 _ (mem_chG.2 ⟨_, _, v.1, rfl⟩)
theorem VTie.held2 (hB : B) {i : Nat} {y x} (a : ys[i]? = some y) (m : x ∈ fnd (f y) (evs c)) (h : ∀ a ∈ evs c, hx a x.2 = false) : ∃ e ∈ (viewOf k (chG rd c)).held, R i x e.x := by
  obtain ⟨b, c', s, n⟩ := fnd_new.1 m; obtain ⟨n, u, r⟩ := V.s2 hB s a n; obtain ⟨e, p, q, w⟩ := (held_spec k _).2 _ (mem_chG.2 ⟨_, _, s, rfl⟩) n u
  obtain ⟨j, y', x', a', r', m'⟩ := V.box p; have d := (V.rid r' r).1 q; cases V.apart a' a m' m d; cases a.symm.trans a'; cases nd_inj (V.cl _ (mem_of_getElem? a)).nd m' m d
  refine ⟨e, w fun _ v => Bool.eq_false_iff.2 fun g => ?_, r'⟩; obtain ⟨_, _, s', rfl⟩ := mem_chG.1 v; obtain ⟨t, t1, t2⟩ := V.h1 s' r' g; simp [h (_, _, t) (mem_evs.2 ⟨s', t1⟩)] at t2
theorem VTie.late : Late k (chG rd c) := by
  induction c with
  | nil => trivial
  | cons b c ih =>
    refine ⟨ih (V.suf (suffix_cons ..)), fun n m => .inr fun z v => Bool.eq_false_iff.2 fun g => ?_⟩
    obtain ⟨_, _, s', rfl⟩ := mem_chG.1 v; obtain ⟨i, y, x, a, r, t, u, w⟩ := V.s1 (suffix_refl _) m
    obtain ⟨t', t1, t2⟩ := V.h1 (s'.trans (suffix_cons ..)) r g; obtain ⟨l, p, q, -⟩ := ev_below (c := c) u
    simp [(V.cl _ (mem_of_getElem? a)).late p x w (_, _, t') (.tail _ (q.subset (mem_evs.2 ⟨s', t1⟩)))] at t2
/-- what a tx hits was held below its block, or is found in it -/
theorem VTie.was (hB : B) {b c' y x t} {i : Nat} (s : b :: c' <:+ c) (a : ys[i]? = some y) (m : x ∈ fnd (f y) (evs c)) (u : t ∈ N.txs b) (h : hx (c', b, t) x.2 = true) :
    ∃ n ∈ (viewOf k (chG rd c')).held.map (·.x) ++ S.scan k (rd c' b).2, R i x n := by
  obtain ⟨l, p, q, w⟩ := ev_below (c := c') u; have C := V.cl _ (mem_of_getElem? a); have p := p.trans (evs_suf s); have m := C.after p m h
  have nw (n : IsNew f y c' b x) := let ⟨n, u, r⟩ := V.s2 hB s a n; (⟨n, mem_append_right _ u, r⟩ : ∃ n ∈ (viewOf k (chG rd c')).held.map Ent.x ++ S.scan k (rd c' b).2, R i x n)
  have ol (g) := let ⟨e, u, r⟩ := (V.suf ((suffix_cons ..).trans s)).held2 hB a g fun v j => C.once p x m h v (q.subset j); (⟨_, mem_append_left _ (mem_map_of_mem u), r⟩ : ∃ n ∈ (viewOf k (chG rd c')).held.map Ent.x ++ S.scan k (rd c' b).2, R i x n)
  obtain ⟨⟨_, _, v⟩, g, j⟩ := mem_fnd.1 m
  rcases w _ g with g | ⟨rfl, rfl, g⟩; exact ol (mem_fnd.2 ⟨_, g, j⟩); exact nw ⟨v, g, j⟩
omit V
theorem mem_thin {th z} : ∀ {c : Chain N}, z ∈ thinCh k th (chG rd c) ↔ ∃ b c', b :: c' <:+ c ∧ z = ((rd c' b).1, th ((viewOf k (thinCh k th (chG rd c'))).held.map (·.x)) (rd c' b).2) := fun {c} => by
  have : thinCh k th (chG rd c) = chG (fun c' b => ((rd c' b).1, th ((viewOf k (thinCh k th (chG rd c'))).held.map (·.x)) (rd c' b).2)) c := by
    induction c with | nil => rfl | cons b c i => exact congrArg (_ :: ·) i
  rw [this, mem_chG]
end LedgerRules.HushGames
