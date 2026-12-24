import Proofs.ProofBase
import LedgerSpec.SetNames
/-! Names bind their sets. -/
namespace PrimeDesign
variable {α : Type} {E : Env} {C : Ev → Prop} {c : Cfg}
/-- A path of the tree's depth from its root lands on a leaf: a sublist of l, and, when l has at most s * 2^d entries, the slice of size s numbered i mod 2^d. -/
theorem tree_leaf {t : Tag} {leaf : List α → Pg W} {s : Nat} (G : Good E C) : ∀ {d : Nat} {l : List α} {sibs : List W} {x r : W} {i : Nat},
    sibs.length = d → Ok E C (tree t leaf s d l) r → Ok E C (path t x i sibs) r →
    ∃ m, Ok E C (leaf m) x ∧ m.Sublist l ∧ (l.length ≤ s * 2 ^ d → m = (l.drop (s * (i % 2 ^ d))).take s)
  | 0, l, [], x, r, i, _, h1, h2 => by
    simp only [path, ok_pure] at h2; subst h2
    exact ⟨l, h1, .refl _, fun hl => by simp [Nat.mod_one] at hl ⊢; exact (List.take_of_length_le hl).symm⟩
  | d + 1, l, y :: sibs, x, r, i, hd, h1, h2 => by
    replace hd : sibs.length = d := by simpa using hd
    simp only [tree, path, ok_bind, ok_h] at h1 h2
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    obtain ⟨w, hw, h2⟩ := h2
    have e := (G.hs h1 h2).2
    have hm : i % 2 ^ (d + 1) = i % 2 ^ d + 2 ^ d * (i.testBit d).toNat := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ d) with e | e <;> simp [e]
    have hlt : i % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    rw [hd] at e
    cases hb' : i.testBit d <;> simp only [hb', Bool.false_eq_true, ite_false, ite_true, List.cons.injEq, and_true] at e
    · obtain ⟨rfl, rfl⟩ := e
      obtain ⟨m, h3, h4, h5⟩ := tree_leaf (sibs := sibs) G (by simpa using hd) ha hw
      refine ⟨m, h3, h4.trans (List.take_sublist _ _), fun _ => ?_⟩
      rw [h5 (List.length_take_le _ _), hm, hb', List.drop_take, List.take_take]
      have : s * (i % 2 ^ d) + s ≤ s * 2 ^ d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]; congr 1; omega
    · obtain ⟨rfl, rfl⟩ := e
      obtain ⟨m, h3, h4, h5⟩ := tree_leaf (sibs := sibs) G (by simpa using hd) hb hw
      refine ⟨m, h3, h4.trans (List.drop_sublist _ _), fun hl => ?_⟩
      rw [h5 (by rw [List.length_drop, Nat.pow_succ, ← Nat.mul_assoc] at *; omega), hm, hb', List.drop_drop]
      simp [Nat.mul_add, Nat.add_comm]
theorem tree_inj {β : Type} {t : Tag} {leaf : List α → Pg W} {s : Nat} (G : Good E C) (f : List α → List β) (hf : ∀ a b, f (a ++ b) = f a ++ f b)
    (hl : ∀ l m r, Ok E C (leaf l) r → Ok E C (leaf m) r → f l = f m) :
    ∀ {d : Nat} {l m : List α} {r : W}, Ok E C (tree t leaf s d l) r → Ok E C (tree t leaf s d m) r → f l = f m
  | 0, l, m, r, h1, h2 => hl _ _ _ h1 h2
  | d + 1, l, m, r, h1, h2 => by
    simp only [tree, ok_bind, ok_h] at h1 h2
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    obtain ⟨a', ha', b', hb', h2⟩ := h2
    have e := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [← List.take_append_drop (s * 2 ^ d) l, hf, tree_inj G f hf hl ha ha', tree_inj G f hf hl hb hb', ← hf, List.take_append_drop]
theorem tree_tag {t : Tag} {leaf : List α → Pg W} {s d : Nat} {l : List α} {r : W} (h1 : Ok E C (tree t leaf s d l) r) :
    (∃ x, Hs E C t x r) ∨ Ok E C (leaf l) r := by
  cases d with
  | zero => exact .inr h1
  | succ d => simp only [tree, ok_bind, ok_h] at h1; obtain ⟨_, _, _, _, h1⟩ := h1; exact .inl ⟨_, h1⟩
theorem kind_inj {k k' : Kind} (h1 : k.w = k'.w) : k = k' := by cases k <;> cases k' <;> first | rfl | exact absurd h1 (by decide)
theorem dl_le (hc : c.Ok) : c.dl ≤ 16 := by
  have h1 := hc.2.1; have h2 := hc.2.2.1
  have : 2 ^ c.dl ≤ 2 ^ 16 := Nat.le_trans (Nat.le_mul_of_pos_left _ h1) h2
  exact (Nat.pow_le_pow_iff_right (by decide)).mp this
theorem chunks_inj (G : Good E C) {d : Nat} {l m : List W} {r : W} (h1 : Ok E C (chunks c d l) r) (h2 : Ok E C (chunks c d m) r) : l = m := by
  simp only [chunks, ok_bind, ok_need] at h1 h2
  obtain ⟨_, _, h1⟩ := h1; obtain ⟨_, _, h2⟩ := h2
  exact tree_inj G id (fun _ _ => rfl) (fun l m r h1 h2 => (G.hs (ok_h.mp h1) (ok_h.mp h2)).2) h1 h2
theorem chunks_tag {d : Nat} {l : List W} {r : W} (h1 : Ok E C (chunks c d l) r) : ∃ t x, (t = .nd ∨ t = .ch) ∧ Hs E C t x r := by
  simp only [chunks, ok_bind, ok_need] at h1
  obtain ⟨_, _, h1⟩ := h1
  rcases tree_tag h1 with ⟨x, h1⟩ | h1
  · exact ⟨_, x, .inl rfl, h1⟩
  · exact ⟨_, _, .inr rfl, ok_h.mp h1⟩
theorem mem_nz {x : W} {l : List W} : x ∈ nz l ↔ x ∈ l ∧ x ≠ 0 := by simp [nz]
theorem nz_self {l : List W} (h0 : 0 ∉ l) : nz l = l := List.filter_eq_self.mpr fun a ha => decide_eq_true fun e : a = 0 => h0 (e ▸ ha)
/-- A path of the tree's depth lands on a word of the tree. -/
theorem chunks_root (G : Good E C) {p : Pth} {l : List W} {x r : W} (h1 : Ok E C (chunks c p.sibs.length l) r) (h2 : Ok E C (p.root c x) r) : x ∈ nz l := by
  simp only [chunks, Pth.root, ok_bind, ok_need, ok_h] at h1 h2
  obtain ⟨_, _, h1⟩ := h1; obtain ⟨_, ⟨h0, hx, _⟩, w, hw, h2⟩ := h2
  obtain ⟨m, h3, h4, _⟩ := tree_leaf G rfl h1 h2
  exact mem_nz.mpr ⟨h4.subset ((G.hs (ok_h.mp h3) hw).2 ▸ hx), h0⟩
theorem list_open {k : Kind} {l : List W} {n : W} (h1 : Ok E C ((Op.list k l).name c) n) :
    ∃ d r, d ≤ c.dl ∧ Ok E C (chunks c d l) r ∧ Hs E C .list [k.w, num d, r] n := by
  simp only [Op.name, ok_bind, ok_need, ok_h] at h1; obtain ⟨_, h0, r, h1, h2⟩ := h1; exact ⟨_, r, h0, h1, h2⟩
theorem list_len {k : Kind} {l : List W} {n : W} (h1 : Ok E C ((Op.list k l).name c) n) : l.length ≤ c.room := by
  obtain ⟨d, r, h0, h1, _⟩ := list_open h1
  simp only [chunks, ok_bind, ok_need] at h1; obtain ⟨_, h1, _⟩ := h1
  exact h1 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h0)
theorem list_inj (G : Good E C) (hc : c.Ok) {k k' : Kind} {l m : List W} {n : W} (h1 : Ok E C ((Op.list k l).name c) n)
    (h2 : Ok E C ((Op.list k' m).name c) n) : k = k' ∧ l = m := by
  obtain ⟨d, r, h0, h1, h3⟩ := list_open h1
  obtain ⟨d', r', h0', h2, h4⟩ := list_open h2
  have := dl_le hc
  have e := (G.hs h3 h4).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, rfl⟩ := e
  cases num_inj (by omega) (by omega) e2
  exact ⟨kind_inj e1, chunks_inj G h1 h2⟩
theorem cells_tag {l : List (List W)} {n : W} (h1 : Ok E C ((Op.cells l).name c) n) : ∃ t x, (t = .bn ∨ t = .nd ∨ t = .ch) ∧ Hs E C t x n := by
  simp only [Op.name, ok_bind, ok_need] at h1; obtain ⟨_, _, h1⟩ := h1
  rcases tree_tag h1 with ⟨x, h1⟩ | h1
  · exact ⟨_, x, .inl rfl, h1⟩
  · obtain ⟨t, x, h2, h3⟩ := chunks_tag h1; exact ⟨t, x, .inr h2, h3⟩
theorem join_open {a b : Op} {n : W} : Ok E C ((Op.join a b).name c) n ↔ ∃ x, Ok E C (a.name c) x ∧ ∃ y, Ok E C (b.name c) y ∧ Hs E C .jn [x, y] n := by
  simp only [Op.name, ok_bind, ok_h]
/-- An opening of a join call is a join; of a list call, a list. -/
theorem op_of_jn (G : Good E C) {o : Op} {x y n : W} (h1 : Ok E C (o.name c) n) (h2 : Hs E C .jn [x, y] n) :
    ∃ a b, o = .join a b ∧ Ok E C (a.name c) x ∧ Ok E C (b.name c) y := by
  cases o with
  | list k l => obtain ⟨_, _, _, _, h3⟩ := list_open h1; cases (G.hs h2 h3).1
  | cells l => obtain ⟨t, _, h3, h4⟩ := cells_tag h1; have := (G.hs h2 h4).1; subst this; simp at h3
  | join a b =>
    obtain ⟨x', hx, y', hy, h3⟩ := join_open.mp h1
    have e := (G.hs h2 h3).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e; exact ⟨a, b, rfl, hx, hy⟩
theorem op_of_list (G : Good E C) {o : Op} {x : List W} {n : W} (h1 : Ok E C (o.name c) n) (h2 : Hs E C .list x n) : ∃ k l, o = .list k l := by
  cases o with
  | list k l => exact ⟨k, l, rfl⟩
  | cells l => obtain ⟨t, _, h3, h4⟩ := cells_tag h1; have := (G.hs h2 h4).1; subst this; simp at h3
  | join a b => obtain ⟨_, _, _, _, h3⟩ := join_open.mp h1; cases (G.hs h2 h3).1
/-- Openings of one name have one list of members. -/
theorem op_inj (G : Good E C) (hc : c.Ok) : ∀ {o o' : Op} {n : W}, Ok E C (o.name c) n → Ok E C (o'.name c) n → o.mem = o'.mem
  | .list k l, o', n, h1, h2 => by
    obtain ⟨_, _, _, _, h3⟩ := list_open h1
    obtain ⟨k', l', rfl⟩ := op_of_list G h2 h3
    rw [(list_inj G hc h1 h2).2]; rfl
  | .join a b, o', n, h1, h2 => by
    obtain ⟨x, hx, y, hy, h3⟩ := join_open.mp h1
    obtain ⟨a', b', rfl, ha, hb⟩ := op_of_jn G h2 h3
    simp only [Op.mem, op_inj G hc hx ha, op_inj G hc hy hb]
  | .cells l, .list k m, n, h1, h2 => by
    obtain ⟨_, _, _, _, h3⟩ := list_open h2
    obtain ⟨_, _, h4⟩ := op_of_list G h1 h3; cases h4
  | .cells l, .join a b, n, h1, h2 => by
    obtain ⟨_, _, _, _, h3⟩ := join_open.mp h2
    obtain ⟨_, _, h4, _⟩ := op_of_jn G h1 h3; cases h4
  | .cells l, .cells m, n, h1, h2 => by
    simp only [Op.name, ok_bind, ok_need] at h1 h2
    obtain ⟨_, _, h1⟩ := h1; obtain ⟨_, _, h2⟩ := h2
    simp only [Op.mem, tree_inj G List.flatten (fun _ _ => List.flatten_append) (fun _ _ _ => chunks_inj G) h1 h2]
/-- A path through joins lands on a sub-opening. -/
theorem op_path (G : Good E C) {j : Nat} {x : W} : ∀ {up : List W} {o : Op} {n : W}, Ok E C (o.name c) n → Ok E C (path .jn x j up) n →
    ∃ o' : Op, Ok E C (o'.name c) x ∧ o'.mem ⊆ o.mem
  | [], o, n, h1, h2 => by simp only [path, ok_pure] at h2; subst h2; exact ⟨o, h1, fun _ h => h⟩
  | s :: up, o, n, h1, h2 => by
    simp only [path, ok_bind, ok_h] at h2
    obtain ⟨w, hw, h2⟩ := h2
    split at h2 <;> obtain ⟨a, b, rfl, ha, hb⟩ := op_of_jn G h1 h2
    · obtain ⟨o', h3, h4⟩ := op_path G hb hw; exact ⟨o', h3, fun _ h => List.mem_append_right _ (h4 h)⟩
    · obtain ⟨o', h3, h4⟩ := op_path G ha hw; exact ⟨o', h3, fun _ h => List.mem_append_left _ (h4 h)⟩
theorem pth_mem (G : Good E C) (hc : c.Ok) {o : Op} {p : Pth} {k : Kind} {x n : W} (h1 : Ok E C (o.name c) n) (h2 : Ok E C (p.name c k x) n) : x ∈ o.mem := by
  simp only [Pth.name, ok_bind, ok_need, ok_h] at h2
  obtain ⟨_, ⟨h0, _⟩, r, hr, w, hw, h2⟩ := h2
  obtain ⟨o', h3, h4⟩ := op_path G h1 h2
  obtain ⟨k', l, rfl⟩ := op_of_list G h3 hw
  obtain ⟨d, r', h5, h6, h7⟩ := list_open h3
  have := dl_le hc
  have e := (G.hs hw h7).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨_, e2, rfl⟩ := e
  cases num_inj (by omega) (by omega) e2
  exact h4 (chunks_root G h6 hr)
/-- A path of the bank's depth lands on cell j. -/
theorem cell_path (G : Good E C) {cs : List (List W)} {B r : W} {j : Nat} {up : List W} (h1 : Ok E C ((Op.cells cs).name c) B)
    (hu : up.length = c.cb) (h2 : Ok E C (path .bn r j up) B) : ∃ l, cs[j % 2 ^ c.cb]? = some l ∧ Ok E C (chunks c c.cd l) r := by
  simp only [Op.name, ok_bind, ok_need] at h1
  obtain ⟨_, hl, h1⟩ := h1
  obtain ⟨m, h3, _, h5⟩ := tree_leaf G hu h1 h2
  have hj : j % 2 ^ c.cb < cs.length := by rw [hl]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨cs[j % 2 ^ c.cb], List.getElem?_eq_getElem hj, ?_⟩
  rw [h5 (by omega), Nat.one_mul, List.drop_eq_getElem_cons hj] at h3
  simpa only [List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil] using h3
theorem nz_fill {l : List W} (h0 : 0 ∉ l) : nz (fill c l) = l := by
  rw [fill, nz, List.filter_append, ← nz, nz_self h0]; simp
/-- The canonical name is an opening whose members are the list. -/
theorem name_op {k : Kind} {l : List W} {n : W} (h1 : Ok E C (name c k l) n) :
    Ok E C ((Op.list k (fill c l)).name c) n ∧ (Op.list k (fill c l)).mem = l ∧ l.Pairwise (· < ·) ∧ 0 ∉ l ∧ l.length ≤ c.room := by
  simp only [name, ok_bind, ok_need] at h1; obtain ⟨_, ⟨h2, h3⟩, h1⟩ := h1
  exact ⟨h1, nz_fill h3, h2, h3, Nat.le_trans (by simp [fill]) (list_len h1)⟩
theorem name_mem (G : Good E C) (hc : c.Ok) {k : Kind} {l : List W} {n : W} {o : Op} (h1 : Ok E C (name c k l) n) (h2 : Ok E C (o.name c) n) : o.mem = l :=
  (op_inj G hc h2 (name_op h1).1).trans (name_op h1).2.1
theorem name_inj (G : Good E C) (hc : c.Ok) {k k' : Kind} {l m : List W} {n : W} (h1 : Ok E C (name c k l) n) (h2 : Ok E C (name c k' m) n) : l = m :=
  (name_op h1).2.1.symm.trans (name_mem G hc h2 (name_op h1).1)
theorem keys_ok : ∀ {P : List Part} {ks : List (List W)}, All2 (fun a b => Ok E C (Part.key c a) b) P ks → ∀ n o, .set n o ∈ P → Ok E C (o.name c) n
  | _, _, .nil, _, _, hm => by cases hm
  | _, _, .cons h1 h2, n, o, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [Part.key, ok_bind, ok_need] at h1; obtain ⟨_, h1, _, rfl, _⟩ := h1; exact h1
    · exact keys_ok h2 n o hm
/-- The product test gives openings and a permutation. -/
theorem same_ok (G : Good E C) {ctx : W} {L R : List Part} {u : Unit} (h1 : Ok E C (same c ctx L R) u) :
    (L.flatMap (·.mem)).Perm (R.flatMap (·.mem)) ∧ ∀ n o, .set n o ∈ L ++ R → Ok E C (o.name c) n := by
  simp only [same, ok_ite, ok_bind, ok_need, ok_h, ok_say, ok_mapM] at h1
  obtain ⟨_, ks, hk, h2⟩ | ⟨_, ks, hk, _, _, _, _, _, _, h2, _⟩ := h1
  · exact ⟨h2, keys_ok hk⟩
  · exact ⟨G.perm _ _ h2, keys_ok hk⟩
theorem chain_append {s r : W} {l m : List W} : Ok E C (chain s (l ++ m)) r ↔ ∃ t, Ok E C (chain s l) t ∧ Ok E C (chain t m) r := ok_foldlM_append
theorem chain_one {s r x : W} : Ok E C (chain s [x]) r ↔ Hs E C .sq [s, x] r := by simp [chain]
theorem seq_append {e : Nat} {r : W} {l m : List W} : Ok E C (seq e (l ++ m)) r ↔ ∃ t, Ok E C (seq e l) t ∧ Ok E C (chain t m) r := by
  simp only [seq, ok_bind, chain_append]
  exact ⟨fun ⟨a, h1, t, h2, h3⟩ => ⟨t, ⟨a, h1, h2⟩, h3⟩, fun ⟨t, ⟨a, h1, h2⟩, h3⟩ => ⟨a, h1, t, h2, h3⟩⟩
theorem seq_rev (G : Good E C) {e e' : Nat} : ∀ {l m : List W} {r : W}, Ok E C (seq e l.reverse) r → Ok E C (seq e' m.reverse) r → num e = num e' ∧ l = m
  | [], [], r, h1, h2 => by
    simp only [seq, chain, List.reverse_nil, ok_bind, ok_h, ok_foldlM_nil, exists_eq_right] at h1 h2
    exact ⟨by simpa using (G.hs h1 h2).2, rfl⟩
  | [], y :: m, r, h1, h2 => by
    simp only [List.reverse_cons, seq_append, chain_one] at h2
    simp only [seq, chain, List.reverse_nil, ok_bind, ok_h, ok_foldlM_nil, exists_eq_right] at h1
    obtain ⟨_, _, h2⟩ := h2; cases (G.hs h1 h2).1
  | x :: l, [], r, h1, h2 => by
    simp only [List.reverse_cons, seq_append, chain_one] at h1
    simp only [seq, chain, List.reverse_nil, ok_bind, ok_h, ok_foldlM_nil, exists_eq_right] at h2
    obtain ⟨_, _, h1⟩ := h1; cases (G.hs h1 h2).1
  | x :: l, y :: m, r, h1, h2 => by
    simp only [List.reverse_cons, seq_append, chain_one] at h1 h2
    obtain ⟨s, h1, h3⟩ := h1; obtain ⟨s', h2, h4⟩ := h2
    have e := (G.hs h3 h4).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨(seq_rev G h1 h2).1, by rw [(seq_rev G h1 h2).2]⟩
theorem seq_inj (G : Good E C) {e e' : Nat} {l m : List W} {r : W} (h1 : Ok E C (seq e l) r) (h2 : Ok E C (seq e' m) r) : l = m := by
  have := (seq_rev G (l := l.reverse) (m := m.reverse) (by simpa using h1) (by simpa using h2)).2
  simpa using this
theorem mem_sorted {x : W} {l : List W} : x ∈ sorted l ↔ x ∈ l := List.mem_mergeSort
theorem sorted_perm (l : List W) : (sorted l).Perm l := List.mergeSort_perm _ _
end PrimeDesign
