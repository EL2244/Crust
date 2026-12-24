import Proofs.Names
import Proofs.Lists
/-! Sets that are sums of parts; growth of trees with no coins. -/
namespace PrimeDesign
variable (c : Cfg) (E : Env) (C : Ev → Prop)
def Opens (A : W) (l : List W) : Prop := ∃ o : Op, Ok E C (o.name c) A ∧ o.mem.Perm l
def PM : Part → List W → Prop | .word w, m => m = nz [w] | .set n _, m => Opens c E C n m
/-- l is the sum of what the parts name. -/
def Sums (ps : List Part) (l : List W) : Prop := ∃ ms, All2 (PM c E C) ps ms ∧ ms.flatten.Perm l
variable {c E C}
theorem opens_name {k : Kind} {l : List W} {n : W} (h1 : Ok E C (name c k l) n) : Opens c E C n l := ⟨_, (name_op h1).1, by rw [(name_op h1).2.1]⟩
theorem Opens.mem (G : Good E C) (hc : c.Ok) {A : W} {l : List W} {o : Op} (h1 : Opens c E C A l) (h2 : Ok E C (o.name c) A) : o.mem.Perm l := by
  obtain ⟨o', h3, h4⟩ := h1; exact op_inj G hc h2 h3 ▸ h4
theorem Opens.perm {A : W} {l m : List W} (h1 : Opens c E C A l) (h2 : l.Perm m) : Opens c E C A m := by
  obtain ⟨o, h3, h4⟩ := h1; exact ⟨o, h3, h4.trans h2⟩
theorem All2.app {α β : Type} {R : α → β → Prop} {l' m'} (h : All2 R l' m') : ∀ {l m}, All2 R l m → All2 R (l ++ l') (m ++ m')
  | _, _, .nil => h
  | _, _, .cons h1 h2 => .cons h1 (h.app h2)
theorem All2.cut {α β : Type} {R : α → β → Prop} {l'} : ∀ {l m}, All2 R (l ++ l') m → ∃ a b, m = a ++ b ∧ All2 R l a ∧ All2 R l' b
  | [], m, h => ⟨[], m, rfl, .nil, h⟩
  | _ :: _, _, .cons h1 h2 => let ⟨a, b, e, h3, h4⟩ := h2.cut; ⟨_ :: a, b, e ▸ rfl, .cons h1 h3, h4⟩
theorem Sums.perm {p l m} (h1 : Sums c E C p l) (h2 : l.Perm m) : Sums c E C p m := let ⟨ms, a, b⟩ := h1; ⟨ms, a, b.trans h2⟩
theorem Sums.append {p q l m} (h1 : Sums c E C p l) (h2 : Sums c E C q m) : Sums c E C (p ++ q) (l ++ m) :=
  let ⟨_, a, b⟩ := h1; let ⟨_, a', b'⟩ := h2; ⟨_, a'.app a, List.flatten_append ▸ b.append b'⟩
theorem Sums.cut {p q l} (h1 : Sums c E C (p ++ q) l) : ∃ a b, Sums c E C p a ∧ Sums c E C q b ∧ (a ++ b).Perm l := by
  obtain ⟨_, a, b⟩ := h1
  obtain ⟨x, y, rfl, h2, h3⟩ := a.cut
  exact ⟨_, _, ⟨x, h2, .refl _⟩, ⟨y, h3, .refl _⟩, List.flatten_append ▸ b⟩
theorem Sums.set {n o l} (h1 : Opens c E C n l) : Sums c E C [.set n o] l := ⟨[l], .cons h1 .nil, by simp⟩
theorem nz_append {l m : List W} : nz (l ++ m) = nz l ++ nz m := List.filter_append ..
theorem nz_nz (l : List W) : 0 ∉ nz l := fun h => (mem_nz.mp h).2 rfl
theorem Sums.words : ∀ {ws : List W}, 0 ∉ ws → Sums c E C (ws.map .word) ws
  | [], _ => ⟨[], .nil, .refl _⟩
  | w :: _, h => Sums.append (p := [.word w]) (l := [w]) ⟨[[w]], .cons (nz_self fun m => h (List.mem_singleton.mp m ▸ List.mem_cons_self)).symm .nil, .refl _⟩
    (Sums.words fun m => h (List.mem_cons_of_mem _ m))
theorem Sums.word {w : W} (h : w ≠ 0) : Sums c E C [.word w] [w] := Sums.words (ws := [w]) fun m => h (List.mem_singleton.mp m).symm
theorem pm_mem (G : Good E C) (hc : c.Ok) : ∀ {ps ms}, All2 (PM c E C) ps ms → (∀ n o, .set n o ∈ ps → Ok E C (o.name c) n) → (ps.flatMap (·.mem)).Perm ms.flatten
  | _, _, .nil, _ => .refl _
  | .word _ :: _, _, .cons h1 h2, h => h1 ▸ (pm_mem G hc h2 fun n o m => h n o (List.mem_cons_of_mem _ m)).append_left _
  | .set _ _ :: _, _, .cons h1 h2, h => (Opens.mem G hc h1 (h _ _ List.mem_cons_self)).append (pm_mem G hc h2 fun n o m => h n o (List.mem_cons_of_mem _ m))
theorem cat_ok {p q r} (h1 : Ok E C (cat p q) r) : r = p ++ q := by
  simp only [cat, ok_bind, ok_need, ok_pure] at h1; obtain ⟨_, _, h1⟩ := h1; exact h1.symm
/-- The product test on loose parts. -/
theorem Sums.same (G : Good E C) (hc : c.Ok) {ctx ps R l u} (h1 : Sums c E C ps l) (h2 : Ok E C (same c ctx ps R) u) :
    l.Perm (R.flatMap (·.mem)) ∧ ∀ n o, .set n o ∈ R → Ok E C (o.name c) n := by
  obtain ⟨ms, a, b⟩ := h1
  obtain ⟨p, q⟩ := same_ok G h2
  exact ⟨b.symm.trans ((pm_mem G hc a fun n o m => q n o (List.mem_append_left _ m)).symm.trans p), fun n o m => q n o (List.mem_append_right _ m)⟩
theorem Sums.exact (G : Good E C) (hc : c.Ok) {ps R l ks} (h1 : Sums c E C ps l) (h2 : Ok E C ((ps ++ R).mapM (·.key c)) ks)
    (p : (ps.flatMap (·.mem)).Perm (R.flatMap (·.mem))) : l.Perm (R.flatMap (·.mem)) ∧ ∀ n o, .set n o ∈ R → Ok E C (o.name c) n := by
  obtain ⟨ms, a, b⟩ := h1
  have q := keys_ok (ok_mapM.mp h2)
  exact ⟨b.symm.trans ((pm_mem G hc a fun n o m => q n o (List.mem_append_left _ m)).symm.trans p), fun n o m => q n o (List.mem_append_right _ m)⟩
theorem pth_nz {p : Pth} {k x n} (h1 : Ok E C (p.name c k x) n) : x ≠ 0 := by
  simp only [Pth.name, Pth.root, ok_bind, ok_need] at h1
  obtain ⟨_, _, _, ⟨_, h, _⟩, _⟩ := h1; exact h.1
theorem chunks_len {d l r} (h1 : Ok E C (chunks c d l) r) : l.length = c.ch * 2 ^ d := by
  simp only [chunks, ok_bind, ok_need] at h1; obtain ⟨_, h1, _⟩ := h1; exact h1
theorem chunks_node {d l m a b r} (h1 : Ok E C (chunks c d l) a) (h2 : Ok E C (chunks c d m) b) (h3 : Hs E C .nd [a, b] r) : Ok E C (chunks c (d + 1) (l ++ m)) r := by
  simp only [chunks, tree, ok_bind, ok_need, ok_h] at h1 h2 ⊢
  obtain ⟨_, e1, h1⟩ := h1; obtain ⟨_, e2, h2⟩ := h2
  exact ⟨(), by rw [List.length_append, e1, e2, Nat.pow_succ, ← Nat.mul_assoc]; omega, a, by rwa [List.take_left' e1], b, by rwa [List.drop_left' e1], h3⟩
theorem chunks_cut {d l r} (h1 : Ok E C (chunks c (d + 1) l) r) : ∃ x y a b, l = x ++ y ∧ Ok E C (chunks c d x) a ∧ Ok E C (chunks c d y) b ∧ Hs E C .nd [a, b] r := by
  simp only [chunks, tree, ok_bind, ok_need, ok_h] at h1 ⊢
  obtain ⟨_, e, a, h1, b, h2, h3⟩ := h1
  rw [Nat.pow_succ, ← Nat.mul_assoc] at e
  exact ⟨_, _, a, b, (List.take_append_drop _ _).symm, ⟨(), by rw [List.length_take]; omega, h1⟩, ⟨(), by rw [List.length_drop]; omega, h2⟩, h3⟩
/-- r is the root of a tree of depth d whose members are l. -/
def Tre (c : Cfg) (E : Env) (C : Ev → Prop) (d : Nat) (r : W) (l : List W) : Prop := ∃ u, Ok E C (chunks c d u) r ∧ (nz u).Perm l
theorem Tre.node {d a b r l m} (h1 : Tre c E C d a l) (h2 : Tre c E C d b m) (h3 : Hs E C .nd [a, b] r) : Tre c E C (d + 1) r (l ++ m) :=
  let ⟨_, x, y⟩ := h1; let ⟨_, x', y'⟩ := h2; ⟨_, chunks_node x x' h3, nz_append ▸ y.append y'⟩
theorem Tre.perm {d r l m} (h1 : Tre c E C d r l) (h2 : l.Perm m) : Tre c E C d r m := let ⟨u, a, b⟩ := h1; ⟨u, a, b.trans h2⟩
theorem void_tre : ∀ {d v}, Ok E C (void c d) v → Tre c E C d v []
  | 0, v, h => ⟨.replicate c.ch 0, ok_bind.mpr ⟨(), ok_need.mpr (by simp), h⟩, by simp [nz]⟩
  | d + 1, v, h => let ⟨_, h1, h2⟩ := ok_bind.mp h; (void_tre h1).node (void_tre h1) (ok_h.mp h2)
theorem raise_tre {r d l} (h1 : Tre c E C d r l) : ∀ {n w}, Ok E C (raise c r d n) w → Tre c E C (d + n) w l
  | 0, _, h => ok_pure.mp h ▸ h1
  | n + 1, _, h => by
    simp only [raise, ok_bind, ok_h] at h
    obtain ⟨a, h2, b, h3, h4⟩ := h
    exact ((raise_tre h1 h2).node (void_tre h3) h4).perm (by simp)
theorem lg_two (d : Nat) : lg (2 ^ d) = d := by
  have := Nat.two_pow_pos d
  unfold lg; rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]; omega
theorem top_opens (hc : c.Ok) {k d r A l} (h1 : Tre c E C d r l) (h2 : Ok E C (top c k d r) A) : Opens c E C A l := by
  obtain ⟨u, a, b⟩ := h1
  simp only [top, ok_bind, ok_need, ok_h] at h2
  obtain ⟨_, h2, h3⟩ := h2
  refine ⟨.list k u, ?_, b⟩
  simp only [Op.name, ok_bind, ok_need, ok_h, chunks_len a, Nat.mul_div_cancel_left _ hc.2.1, lg_two]
  exact ⟨(), h2, r, a, h3⟩
theorem top_tre (G : Good E C) (hc : c.Ok) {k d r A l} (h1 : Opens c E C A l) (h2 : Ok E C (top c k d r) A) : Tre c E C d r l := by
  obtain ⟨o, a, b⟩ := h1
  simp only [top, ok_bind, ok_need, ok_h] at h2
  obtain ⟨_, h2, h3⟩ := h2
  obtain ⟨k', u, rfl⟩ := op_of_list G a h3
  obtain ⟨d', r', h4, h5, h6⟩ := list_open a
  have := dl_le hc
  have e := (G.hs h3 h6).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨_, e, rfl⟩ := e
  cases num_inj (by omega) (by omega) e
  exact ⟨u, h5, b⟩
theorem pm_words {f : Part → Pg W} (hf : ∀ p w, Ok E C (f p) w → p = .word w) : ∀ {ps ms ws}, All2 (PM c E C) ps ms → All2 (fun p w => Ok E C (f p) w) ps ws → ms.flatten = nz ws
  | _, _, _, .nil, .nil => rfl
  | _, _, w :: _, .cons h1 h2, .cons h3 h4 => by
    cases hf _ _ h3; cases h1
    rw [List.flatten_cons, pm_words hf h2 h4, ← nz_append]; rfl
theorem lower_tre (G : Good E C) {r d l} : ∀ {n w}, Tre c E C (d + n) w l → Ok E C (raise c r d n) w → Tre c E C d r l
  | 0, _, h1, h => ok_pure.mp h ▸ h1
  | n + 1, _, ⟨u, a, b⟩, h => by
    simp only [raise, ok_bind, ok_h] at h
    obtain ⟨x, h2, y, h3, h4⟩ := h
    obtain ⟨p, q, g, k, rfl, h5, h6, h7⟩ := chunks_cut a
    cases (G.hs h4 h7).2
    obtain ⟨u', a', b'⟩ := void_tre h3
    cases chunks_inj G h6 a'
    rw [nz_append, b'.eq_nil, List.append_nil] at b
    exact lower_tre G ⟨p, h5, b⟩ h2
theorem root_tre (G : Good E C) (hc : c.Ok) {x : Sub} {k ps l r} (h1 : Sums c E C ps l) (h2 : Ok E C (x.root c k ps) r) : Tre c E C x.e r l := by
  obtain ⟨ms, a, b⟩ := h1
  unfold Sub.root at h2; split at h2 <;> simp only [ok_bind, ok_need, ok_mapM] at h2
  · obtain ⟨_, h4, _, h3, _, rfl, h5⟩ := h2
    cases a with | cons a a' =>
    cases a'
    have := raise_tre (lower_tre G ((Nat.add_sub_cancel' (Nat.min_le_left x.d x.e)).symm ▸ top_tre G hc (Opens.perm a (by simpa using b)) h3) h4) h5
    rwa [Nat.add_sub_cancel' (Nat.min_le_right ..)] at this
  · obtain ⟨ws, h3, _, h4, h5⟩ := h2
    rw [pm_words (fun p w h => by cases p; exact ok_pure.mp h ▸ rfl; all_goals exact (ok_fail.mp h).elim) a h3, nz_self fun m => nz_nz _ (h4.symm.subset m)] at b
    exact ⟨_, h5, h4.trans b⟩
/-- A new subtree in place of an empty one. -/
theorem graft_tre (G : Good E C) {e i v s m} (hv : Tre c E C e v []) (hs : Tre c E C e s m) : ∀ {sibs : List W} {r r' l}, Tre c E C (e + sibs.length) r l →
    Ok E C (path .nd v i sibs) r → Ok E C (path .nd s i sibs) r' → Tre c E C (e + sibs.length) r' (l ++ m)
  | [], _, _, l, ⟨u, a, b⟩, h1, h2 => by
    cases ok_pure.mp h1; cases ok_pure.mp h2
    obtain ⟨u', a', b'⟩ := hv
    cases chunks_inj G a a'
    cases (b.symm.trans b').eq_nil; exact hs
  | y :: sibs, _, _, l, ⟨u, a, b⟩, h1, h2 => by
    simp only [path, ok_bind, ok_h] at h1 h2
    obtain ⟨w, h1, h3⟩ := h1; obtain ⟨w', h2, h4⟩ := h2
    obtain ⟨p, q, g, k, rfl, h5, h6, h7⟩ := chunks_cut a
    rw [nz_append] at b
    split at h3 <;> rename_i hb <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] at h4 <;> cases (G.hs h3 h7).2
    · exact (Tre.node ⟨p, h5, .refl _⟩ (graft_tre G hv hs ⟨q, h6, .refl _⟩ h1 h2) h4).perm (List.append_assoc .. ▸ b.append_right m)
    · refine (Tre.node (graft_tre G hv hs ⟨p, h5, .refl _⟩ h1 h2) ⟨q, h6, .refl _⟩ h4).perm (.trans ?_ (b.append_right m))
      rw [List.append_assoc, List.append_assoc]; exact List.perm_append_comm.append_left _
theorem nums_inj : ∀ {a b : List Nat}, (∀ n ∈ a, n < 2 ^ 72) → (∀ n ∈ b, n < 2 ^ 72) → a.map num = b.map num → a = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, h1, h2, e => by
    have := h1 x List.mem_cons_self; have := h2 y List.mem_cons_self
    rw [num_inj (by omega) (by omega) (List.cons.inj e).1, nums_inj (fun n m => h1 n (List.mem_cons_of_mem _ m)) (fun n m => h2 n (List.mem_cons_of_mem _ m)) (List.cons.inj e).2]
/-- Equal header inputs have one type; with equally many integers they are equal. -/
theorem head_inj {y y' : List Nat × List W} (b : ∀ n ∈ y.1, n < 2 ^ 72) (b' : ∀ n ∈ y'.1, n < 2 ^ 72) (e : y.1.map num ++ y.2 = y'.1.map num ++ y'.2) :
    (y.1 ≠ [] → y'.1 ≠ [] → y.1.head? = y'.1.head?) ∧ (y.1.length = y'.1.length → y = y') := by
  refine ⟨fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨x, a, e1⟩ := List.exists_cons_of_ne_nil h; obtain ⟨z, d, e2⟩ := List.exists_cons_of_ne_nil h'
    rw [e1] at b e ⊢; rw [e2] at b' e ⊢
    have := b x List.mem_cons_self; have := b' z List.mem_cons_self
    exact congrArg some (num_inj (by omega) (by omega) (List.cons.inj e).1)
  · have := List.append_inj e (by simpa using h)
    exact Prod.ext (nums_inj b b' this.1) this.2
end PrimeDesign
