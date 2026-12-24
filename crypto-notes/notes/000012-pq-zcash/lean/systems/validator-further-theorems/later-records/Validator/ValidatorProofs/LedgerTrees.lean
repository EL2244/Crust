import Validator.ValidatorProofs.LedgerBytes
import Validator.ValidatorParts.Ledger
/-! The executable trees, frontier, records and sets meet the definitions of the ledger as read from bytes. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
@[simp] theorem test_eq {p : Prop} [Decidable p] {u} : test p = some u ↔ p := by unfold test; split_ifs <;> simp [*]
theorem up_get (t h pad) : ∀ xs i, (up t h pad xs).getD i (H (two t (h + 1) pad pad)) = H (two t (h + 1) (xs.getD (2 * i) pad) (xs.getD (2 * i + 1) pad))
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: l, i + 1 => up_get t h pad l i
theorem up_len (t h pad) : ∀ xs, ∀ y ∈ up t h pad xs, y.length = 64
  | [] => nofun
  | [_] => List.forall_mem_singleton.2 (H_len _)
  | _ :: _ :: l => List.forall_mem_cons.2 ⟨H_len _, up_len t h pad l⟩
theorem ups_get {t} {pad : ℕ → Str} (xs : List Str) : ∀ n, (∀ h < n, pad (h + 1) = H (two t (h + 1) (pad h) (pad h))) →
    ∀ i, (ups t pad xs n).getD i (pad n) = tn t (xs.getD · (pad 0)) n i
  | 0, _, _ => rfl
  | n + 1, k, i => by rw [ups, k n (by omega), up_get, tn, ups_get xs n fun h l => k h (by omega), ups_get xs n fun h l => k h (by omega)]
theorem tn_shift {t} {lf lf' : ℕ → Str} : ∀ d p p', (∀ i < 2 ^ d, lf (p * 2 ^ d + i) = lf' (p' * 2 ^ d + i)) → tn t lf d p = tn t lf' d p'
  | 0, p, p', h => by simpa [tn] using h 0 one_pos
  | d + 1, p, p', h => by
    have e : ∀ p i, (2 * p + 1) * 2 ^ d + i = p * 2 ^ (d + 1) + (2 ^ d + i) ∧ 2 * p * 2 ^ d + i = p * 2 ^ (d + 1) + i := fun p i => ⟨by ring, by ring⟩
    rw [tn, tn, tn_shift d (2 * p) (2 * p') fun i l => by rw [(e _ _).2, (e _ _).2]; exact h i (by omega),
      tn_shift d (2 * p + 1) (2 * p' + 1) fun i l => by rw [(e _ _).1, (e _ _).1]; exact h _ (by omega)]
theorem tn_emp : ∀ d p, tn 23 (fun _ => zero 64) d p = emp d
  | 0, _ => rfl
  | d + 1, p => by rw [tn, tn_emp d, tn_emp d, emp]
theorem empT_get {h} (l : h < 41) : empT.getD h [] = emp h := by simp [empT, List.getD_eq_getElem?_getD, List.getElem?_range l]
theorem padT_get {h} (l : h < 29) : padT.getD h [] = padN h := by simp [padT, List.getD_eq_getElem?_getD, List.getElem?_range l]
/-- fr holds the left siblings on the way up from place t of height h. -/
def Edge (lf : ℕ → Str) : ℕ → ℕ → List Str → Prop
  | _, _, [] => True
  | h, t, f :: fr => (t % 2 = 1 → f = tn 23 lf h (t - 1)) ∧ Edge lf (h + 1) (t / 2) fr
theorem Edge.congr {lf lf'} : ∀ {fr h t}, (∀ p < t, tn 23 lf h p = tn 23 lf' h p) → Edge lf h t fr → Edge lf' h t fr
  | [], _, _, _, _ => trivial
  | _ :: _, h, t, k, e => ⟨fun o => (e.1 o).trans (k _ (by omega)), e.2.congr fun p l => by rw [tn, tn, k _ (by omega), k _ (by omega)]⟩
theorem edge0 : ∀ n h t, Edge (fun _ => zero 64) h t ((List.range' h n).map emp)
  | 0, _, _ => trivial
  | n + 1, h, t => ⟨fun _ => (tn_emp _ _).symm, edge0 n (h + 1) (t / 2)⟩
theorem rise_ok {lf} : ∀ fr h t, h + fr.length ≤ 40 → (∀ p, t < p → tn 23 lf h p = emp h) → Edge lf h t fr →
    let r := rise h t (tn 23 lf h t) fr
    r.1 = tn 23 lf (h + fr.length) (t / 2 ^ fr.length) ∧ Edge lf h t r.2 ∧ Edge lf h (t + 1) r.2 ∧ r.2.length = fr.length
  | [], h, t, _, _, _ => ⟨by simp [rise], trivial, trivial, rfl⟩
  | f :: fr, h, t, l, z, e => by
    rw [List.length_cons] at l
    obtain ⟨a, b, d, n⟩ := rise_ok fr (h + 1) (t / 2) (by omega) (fun p u => by rw [tn, z _ (by omega), z _ (by omega), emp]) e.2
    rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.add_right_comm] at a
    rw [tn] at a b d n
    rw [rise]
    split_ifs with o
    · rw [show 2 * (t / 2) = t - 1 by omega, ← e.1 o, show t - 1 + 1 = t by omega] at a b d n
      exact ⟨a, ⟨e.1, b⟩, ⟨fun u => by omega, by rwa [show (t + 1) / 2 = t / 2 + 1 by omega]⟩, congrArg (· + 1) n⟩
    · rw [show 2 * (t / 2) = t by omega, z (t + 1) (by omega), ← empT_get (by omega)] at a b d n
      exact ⟨a, ⟨fun u => absurd u o, b⟩, ⟨fun _ => rfl, by rwa [show (t + 1) / 2 = t / 2 by omega]⟩, congrArg (· + 1) n⟩
variable {c : Cfg} {ch ch' : Chain}
theorem leaf_at (l p) {i} (h : i < 2 ^ 15) : ch.leaf c l (p * 2 ^ 15 + i) = if p < l then ((ch.born c p).map (wd · (c.era p))).getD i (zero 64) else zero 64 := by
  rw [Chain.leaf, show (p * 2 ^ 15 + i) / 2 ^ 15 = p by omega, show (p * 2 ^ 15 + i) % 2 ^ 15 = i by omega, List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with u <;> cases (ch.born c p)[i]? <;> simp [u, Option.filter]
theorem leaf_congr {l} (h : ∀ t < l, ch'.born c t = ch.born c t) : ch'.leaf c l = ch.leaf c l := funext fun p => by
  rw [← Nat.div_add_mod' p (2 ^ 15), leaf_at _ _ (Nat.mod_lt _ (by omega)), leaf_at _ _ (Nat.mod_lt _ (by omega))]
  split_ifs with u
  exacts [by rw [h _ u], rfl]
theorem grow_ok {g t fr an r} (h : grow c g (ch.born c t) t fr an = some r) (n : fr.length = 25) (e : t ≤ 2 ^ 25 → Edge (ch.leaf c t) 15 t fr) :
    r.1.length = 25 ∧ (t + 1 ≤ 2 ^ 25 → Edge (ch.leaf c (t + 1)) 15 (t + 1) r.1 ∧ r.2.1 = tn 23 (ch.leaf c (t + 1)) 40 0) := by
  unfold grow at h
  split_ifs at h with u
  · cases h; exact ⟨n, fun _ => by omega⟩
  · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨w, -, rfl⟩ := h
    rw [ups_get _ 15 fun h l => by rw [empT_get (by omega), empT_get (by omega), emp], tn_shift (lf' := ch.leaf c (t + 1)) 15 0 t fun i l => by
      rw [leaf_at _ _ l, if_pos (Nat.lt_succ_self _), Nat.zero_mul, Nat.zero_add]; rfl]
    obtain ⟨a, -, b, d⟩ := rise_ok (lf := ch.leaf c (t + 1)) fr 15 t (by omega) (fun p l => (tn_shift 15 p p fun i v => by
      rw [leaf_at _ _ v, if_neg (by omega)]).trans (tn_emp 15 p)) ((e (by omega)).congr fun p l => tn_shift 15 p p fun i v => by
      rw [leaf_at _ _ v, leaf_at _ _ v, if_pos l, if_pos (by omega)])
    rw [n, Nat.div_eq_of_lt (by omega)] at a
    exact ⟨d.trans n, fun _ => ⟨b, a⟩⟩
theorem fls_get : ∀ n (k : List ℕ) j, k.length ≤ 3 * n → let y := fun i => le 32 (k.getD i (2 ^ 256 - 1))
    (fls n k).getD j (padN 0) = H (frame 24 0 (y (3 * j) ++ y (3 * j + 1) ++ y (3 * j + 2) ++ y (3 * j + 3)))
  | 0, k, j, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    exact congrArg (fun s => H (frame 24 0 s)) (show List.replicate 128 255 = le 32 (2 ^ 256 - 1) ++ le 32 (2 ^ 256 - 1) ++ le 32 (2 ^ 256 - 1) ++
      le 32 (2 ^ 256 - 1) by decide +kernel)
  | n + 1, k, 0, _ => rfl
  | n + 1, k, j + 1, h => by
    have := fls_get n (k.drop 3) j (by simp; omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, ← Nat.add_assoc] at this ⊢
    rw [show 3 * (j + 1) = 3 + 3 * j by omega, ← this]; rfl
theorem flat_get (d : Str) : ∀ (l : List Str) i, (∀ y ∈ l, y.length = 64) → i < l.length → (l.flatten.drop (64 * i)).take 64 = l.getD i d
  | a :: l, 0, h, _ => List.take_left' (h a (.head _))
  | a :: l, i + 1, h, u => by
    rw [List.flatten_cons, show 64 * (i + 1) = a.length + 64 * i by rw [h a (.head _)]; omega, List.drop_length_add_append]
    exact flat_get d l i (fun y m => h y (.tail _ m)) (Nat.lt_of_succ_lt_succ u)
/-- The live tops of r are nodes of file f. -/
def Tops (c : Cfg) (ch : Chain) (f : ℕ) (r : Str) : Prop := ∀ i < ntops r, topAt r i = tn 25 (H ∘ ch.flc c f) 19 i
theorem Tops.congr {f r} (e : ch'.file c f = ch.file c f) (h : Tops c ch f r) : Tops c ch' f r := by
  have : ch'.flc c f = ch.flc c f := funext fun j => by simp only [Chain.flc, Chain.key, e]
  rwa [Tops, this]
theorem record_ok (f) : Tops c ch f (record f ((ch.file c f).map val).mergeSort) := by
  intro i l
  unfold record at l ⊢
  have k := ups_get (t := 25) (pad := (padT.getD · [])) (fls (((ch.file c f).map val).mergeSort.length / 3 + 1) (0 :: ((ch.file c f).map val).mergeSort)) 19
    (fun h l => by rw [padT_get (by omega), padT_get (by omega), padN]) i
  have u : ∀ y ∈ ups 25 (padT.getD · []) (fls (((ch.file c f).map val).mergeSort.length / 3 + 1) (0 :: ((ch.file c f).map val).mergeSort)) (18 + 1), _ :=
    up_len _ _ _ _
  simp only at l ⊢
  generalize ups 25 _ _ 19 = tops at *
  generalize List.foldl _ _ _ = rt at *
  rw [ntops, List.append_assoc, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp), val_le] at l
  rw [topAt, ← List.drop_drop, List.drop_left' (by simp [zf]; omega), flat_get _ _ _ u (l.trans_le (Nat.mod_le _ _)), k]
  exact congrArg (tn 25 · 19 i) (funext fun j => by rw [padT_get (by omega)]; exact fls_get _ _ j (by simp; omega))
theorem once_ok {α : Type} [BEq α] [Hashable α] [LawfulBEq α] : ∀ (l : List α) {S S'}, l.foldlM once S = some S' →
    (∀ i, S'.contains i ↔ S.contains i ∨ i ∈ l) ∧ l.Nodup ∧ ∀ i ∈ l, ¬ S.contains i
  | [], S, S', h => by cases h; simp
  | a :: l, S, S', h => by
    rw [List.foldlM_cons, once] at h
    split_ifs at h with u
    · cases h
    · obtain ⟨x, y, z⟩ := once_ok l h
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, not_or] at x z
      exact ⟨fun i => by rw [x, List.mem_cons, eq_comm]; tauto, List.nodup_cons.2 ⟨fun m => (z a m).1 rfl, y⟩, List.forall_mem_cons.2 ⟨u, fun i m => (z i m).2⟩⟩
theorem file1_ok {t} : ∀ (l old : List Slot) {S S'}, l.foldlM (file1 c) S = some S' → (∀ a ∈ old, live c t (c.era a.t) → S.contains (c.era a.t, a.filed c)) →
    old.Pairwise (Passes c) → (∀ b ∈ l, live c t b.e ∧ live c t (b.e + 1)) →
    (∀ a ∈ old ++ l, live c t (c.era a.t) → S'.contains (c.era a.t, a.filed c)) ∧ (old ++ l).Pairwise (Passes c)
  | [], old, S, S', h, a, b, _ => by cases h; rw [List.append_nil]; exact ⟨a, b⟩
  | x :: l, old, S, S', h, a, b, v => by
    rw [List.foldlM_cons, file1] at h
    split_ifs at h with u
    · cases h
    · simp only [Bool.or_eq_true, not_or] at u
      rw [List.append_cons]
      refine file1_ok l _ h (fun y m w => ?_) (List.pairwise_append.2 ⟨b, List.pairwise_singleton _ _, fun y m z n => ?_⟩) fun y m => v y (.tail _ m)
      · rw [Std.ExtHashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        exact (List.mem_append.1 m).symm.imp (fun n => by rw [List.mem_singleton.1 n]) (a y · w)
      · rw [List.mem_singleton.1 n]
        exact ⟨fun e => u.1 (e.1 ▸ e.2 ▸ a y m (e.1 ▸ (v x (.head _)).1)), fun e => u.2 (e.1 ▸ e.2 ▸ a y m (e.1 ▸ (v x (.head _)).2))⟩
theorem live_ix (ok : c.Ok) {f : Form} (h : f.Ok c) : live c f.t (c.ix f.l) ∧ live c f.t (c.ix f.l + 1) := by
  have := Nat.lt_mul_div_succ (f.l - c.lag) ok.E
  have := h.time
  simp only [live, Cfg.ix, decide_eq_true_eq, Nat.add_mul, Nat.mul_add, Nat.mul_comm _ c.E] at *
  omega
theorem prune_ok {t S z} (h : live c t z.1) (m : S.contains z) : (prune c t S).contains z := by
  unfold prune
  split_ifs
  · exact Std.ExtHashSet.mem_filter.2 ⟨m, (Std.ExtHashSet.get_eq (show z ∈ S from m)).symm ▸ h⟩
  · exact m
theorem signsB_ok : ∀ {ys tx}, signsB ys tx = true → Signs ys tx
  | [], [], _ => ⟨rfl, nofun⟩
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | y :: ys, z :: tx, h => by
    simp only [signsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨congrArg₂ _ h.1.1.2.symm (signsB_ok h.2).1, List.forall_mem_cons.2 ⟨⟨h.1.1.1, y, .head _, h.1.1.2, h.1.2⟩,
      fun u m => ((signsB_ok h.2).2 u m).imp_right (.imp fun _ x => ⟨.tail _ x.1, x.2⟩)⟩⟩
theorem Signs.app {ys tx ys' tx'} (a : Signs ys tx) (b : Signs ys' tx') : Signs (ys ++ ys') (tx ++ tx') := ⟨by rw [List.map_append, List.map_append, a.1, b.1],
  List.forall_mem_append.2 ⟨fun z m => (a.2 z m).imp_right (.imp fun _ => .imp_left (List.mem_append_left _)),
    fun z m => (b.2 z m).imp_right (.imp fun _ => .imp_left (List.mem_append_right _))⟩⟩
theorem cover_ok {xs : List Stmt} {ls r} (h : cover xs.toArray ls = some r) : (∀ x ∈ xs, ∃ l ∈ r, x ∈ l.1) ∧ r.map (·.2) = ls.map (·.2) := by
  simp only [cover, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h
  obtain ⟨S, a, b, rfl⟩ := h
  refine ⟨fun x m => ?_, by simp⟩
  obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
  obtain ⟨z, u, v⟩ := List.mem_flatMap.1 ((((once_ok _ a).1 i).1 (b.2 i l)).resolve_left (by simp))
  exact ⟨_, List.mem_map_of_mem u, List.mem_map.2 ⟨i, v, by simp [l]⟩⟩
end ByteValidator.ExecLedger
