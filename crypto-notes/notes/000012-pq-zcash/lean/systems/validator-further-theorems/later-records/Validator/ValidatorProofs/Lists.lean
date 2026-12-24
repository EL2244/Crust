import Validator.ValidatorProofs.Few
import Validator.ValidatorProofs.Sizes
/-! The finder's lists are short, for every V with Few and Always. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
namespace ShortListsModel
theorem path_one {Op Op' : Str → Str → Prop} (h : ∀ d s s', Op d s → Op' d s' → s = s') {w} :
    ∀ {os d s s'}, Path Op w os d s → Path Op' w os d s' → s = s'
  | [], _, _, _, a, b => h _ _ _ a b
  | _ :: _, _, _, _, ⟨_, a, x⟩, ⟨_, b, y⟩ => path_one h x (h _ _ _ a b ▸ y)
variable {α β : Type} {n : ℕ∞}
theorem of_mem {A : Set α} (h : ∀ a ∈ A, A.encard ≤ n) : A.encard ≤ n :=
  A.eq_empty_or_nonempty.elim (fun e => by simp [e]) fun ⟨a, x⟩ => h a x
theorem list_few {P : α → β → Prop} (h : ∀ z, {a | P z a}.encard ≤ n) : ∀ l : List α, {a | ∃ z ∈ l, P z a}.encard ≤ l.length * n
  | [] => by simp
  | x :: l => by
    rw [show {a | ∃ z ∈ x :: l, P z a} = {a | P x a} ∪ {a | ∃ z ∈ l, P z a} by ext a; simp, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (Set.encard_union_le _ _).trans (add_le_add (h x) (list_few h l))
theorem lt_few {P : ℕ → β → Prop} (h : ∀ z, {a | P z a}.encard ≤ n) (m : ℕ) : {a | ∃ z < m, P z a}.encard ≤ m * n := by simpa using list_few h (.range m)
theorem mem_few (l : List α) : {a | a ∈ l}.encard ≤ l.length := by
  simpa using list_few (P := Eq) (n := 1) (fun z => by simp) l
theorem chain_last : ∀ k a s, ∃ x ∈ (chain (k + 1) a s).1, (chain (k + 1) a s).2 = perm x
  | 0, a, s => ⟨absorb a s, by simp [chain], by simp [chain]⟩
  | k + 1, a, s => by obtain ⟨x, m, e⟩ := chain_last k (perm (absorb a s)) (s.drop 136); rw [chain]; exact ⟨x, .tail _ m, e⟩
theorem st_mid {a b : St} {r} (h : mid a r = mid b r) : ∀ k, st a (r + 1 + k) = st b (r + 1 + k)
  | 0 => by unfold mid at h; simp only [st_succ, h]
  | k + 1 => by have := st_mid h k; rw [← Nat.add_assoc]; generalize r + 1 + k = n at this; simp only [st, this]
/-- Off a pair, the state of its last call names a string. -/
theorem spelled_few {r} (hr : r < 12) {Kn g} {S : Str → Prop} (h : ¬ Pair g S) (s : ∀ x, Spelled r Kn x → S x) : {x | Spelled r Kn x}.encard ≤ {a | Kn a}.encard := by
  choose f m e using fun s : Str => (chain_last _ _ _ : ∃ x ∈ (sponge s).1, (sponge s).2 = perm x)
  refine Set.encard_le_encard_of_injOn (f := fun s => mid (f s) r) (fun s x => x _ (m s)) fun a x b y u => by_contra fun d => h ⟨a, b, s a x, s b y, d, ?_⟩
  have := st_mid u (11 - r)
  rw [show r + 1 + (11 - r) = 12 by omega] at this
  rw [H_eq, H_eq, sponge, sponge, e, e, perm_st, perm_st, this]
variable {V : Validator}
theorem table_congr : ∀ {l U U' φ}, (∀ i < List.length l, U i = U' i) → Table V l U φ → Table V l U' φ
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, e, ⟨a, b, c, ψ, d, h⟩ => ⟨a, b, c, ψ, table_congr (fun i l => e (i + 1) (Nat.succ_lt_succ l)) d, e 0 (Nat.succ_pos _) ▸ h⟩
theorem read_few (f : Few V) (z : Seal) (g : Log) : {a | z.Read V g a}.encard ≤ (2 ^ 17 : ℕ) * ((16 : ℕ) * 1) := of_mem fun _ ⟨i, U, x, _, φ, p, t, m, _⟩ => by
  refine (Set.encard_le_encard ?_).trans (lt_few (fun h => lt_few (fun u => Set.encard_le_one_iff.2 fun _ _ (a : ∀ n < 1600, St.bit _ n = (φ (2 ^ t.lm * t.H *
    ((200 * (h / (2 ^ t.lm * t.H / 2 ^ z.g)) + n / 8) / 2 ^ z.g) + (2 ^ z.g * (h % (2 ^ t.lm * t.H / 2 ^ z.g)) + (200 * (h / (2 ^ t.lm * t.H / 2 ^ z.g)) + n / 8) %
      2 ^ z.g))).testBit (8 * u + n % 8)) b => St.bit_ext fun n l => (a n l).trans (b n l).symm) _) _)
  rintro a ⟨-, U', y, -, φ', p', t', m', e⟩
  obtain rfl := Option.some.inj (m.symm.trans m')
  refine f.1 _ _ (table_congr (fun j l => funext fun q => ?_) p') p ▸ e
  rcases x j q _ (List.getElem?_eq_getElem l) with ⟨p, a, e⟩ | x <;> rcases y j q _ (List.getElem?_eq_getElem l) with ⟨p', a', e'⟩ | y
  · rw [e, e']; exact List.flatMap_congr fun j m => by rw [path_one i (a j (List.mem_range.1 m)) (a' j (List.mem_range.1 m))]
  · exact (y.2 _ ⟨p, a, e⟩).elim
  · exact (x.2 _ ⟨p', a', e'⟩).elim
  · rw [x.1, y.1]
theorem states_few (f : Few V) {R : Report} (l : R.seals.length ≤ 2 ^ 33) (g) : {a | ∃ z ∈ R.seals, z.Read V g a}.encard ≤ 2 ^ 54 :=
  (list_few (fun z => read_few f z g) _).trans ((mul_le_mul_left (Nat.cast_le.2 l) _).trans_eq (by norm_num))
theorem names_list (c) (ch : Chain) (N : Claims) : ∃ M : List Str, M.length ≤
    ((N.signed ++ ch.txs.map (·.2)).flatMap (·.calls)).length + 7 * N.plans.length + 320 * N.accts.length + N.strs.length ∧ ∀ s, N.Pub c ch s → ch.Pub c N.notes s ∨ s ∈ M := by
  refine ⟨((N.signed ++ ch.txs.map (·.2)).flatMap (·.calls) ++ N.plans.flatMap (·.calls) ++ N.accts.flatMap fun a => (List.range 16).flatMap fun p =>
    (List.range 4).flatMap fun d => a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p) ++ N.strs, ?_, ?_⟩
  · simp only [List.length_append, Nat.mul_comm 7, Nat.mul_comm 320]
    refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (ExecLedger.len_const (f := Plan.calls) fun _ _ => le_rfl) _) (ExecLedger.len_const fun a _ => ExecLedger.len_const (w := 20) fun p _ =>
      ExecLedger.len_const (w := 5) fun _ _ => ?_)) _
    cases a.pl p <;> simp [Place.calls]
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    rintro _ (x | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y, z, u⟩)
    exacts [x.imp_right .inr, .inr (.inl (.inl (.inl ⟨_, List.mem_append.1 x, y⟩))), .inr (.inl (.inl (.inr ⟨_, x, y⟩))), .inr (.inl (.inr ⟨_, x, _, y, _, z, u⟩))]
theorem under_one {A S S' : Str → Prop} (n : ¬ Pair (·.take 60) A) (a : ∀ s, S s → A s) (b : ∀ s, S' s → A s) {o : Octet} {i g os s s'}
    (x : o.Under S i g os s) (y : o.Under S' i g os s') : s = s' :=
  path_one (fun d s s' ⟨p, l, t, e⟩ ⟨q, _, t', e'⟩ => by_contra fun k => n ⟨s, s', a s p, b s' q, k, by
    simp only [← e, ← e', List.take_append_of_le_length l]⟩) x y
theorem rows_congr {S U U' a} (e : ∀ p ∈ S, U p = U' p) : Rows V S U a → Rows V S U' a
  | ⟨j, l, φ, ⟨b, D, P, h1, h2, h3, h4, h5, h6⟩, r⟩ =>
    ⟨j, l, φ, ⟨b, D, P, h1, h2, h3, h4, fun q m => by simpa only [e q (Finset.mem_filter.mp m).2] using h5 q m, h6⟩, r⟩
theorem down3 (g) : down 3 (g % 8) = down 3 g := by
  simp only [down, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.cons.injEq, and_true]
  omega
variable {U T N : ℕ} {P : Play V U} {ω : Tape T} {τ : Fin N → Tape T} {b : Bool} {x x' R R'}
theorem ends_one (h : P.Ends ω x R) (h' : P.Ends ω x' R') : x = x' ∧ R = R' := by
  obtain rfl := Q.done.inj (h.1.symm.trans h'.1)
  exact ⟨rfl, Option.some.inj (h.2.symm.trans h'.2)⟩
theorem marks_few : {s | ∃ n, P.Marks ω n ∧ (s = n.c1 ∨ s = n.rt)}.encard ≤ T * 2 := by
  refine (Set.encard_le_encard ?_).trans (lt_few (P := fun j s => ∃ n, (P.next ((List.ofFn ω).take j)).2 = some n ∧ (s = n.c1 ∨ s = n.rt))
    (fun _ => of_mem fun _ ⟨n, e, _⟩ => (Set.encard_le_encard ?_).trans (mem_few [n.c1, n.rt])) T)
  · exact fun _ ⟨n, ⟨j, l, e⟩, u⟩ => ⟨j, l, n, e, u⟩
  · rintro _ ⟨_, e', u⟩; simpa [Option.some.inj (e.symm.trans e')] using u
/-- Off Short, a run knows the public and named strings, two a marked call, and 2^54 more. -/
theorem known_few (f : Few V) (e : P.Ends ω x R) (l : R.seals.length ≤ 2 ^ 33) {g} {S : Str → Prop} (n : ¬ Pair g S) (s : ∀ y, P.Known ω y → S y) :
    {y | P.Known ω y ∧ ¬ ∃ ch ∈ parse x.c x.bs, x.N.Pub x.c ch y}.encard ≤ T * 2 + 2 ^ 54 := by
  refine (Set.encard_le_encard ?_).trans ((Set.encard_union_le _ _).trans (add_le_add (marks_few (P := P) (ω := ω))
    ((spelled_few (by decide) n fun y u => s y ⟨x, R, e, .inr (.inr u)⟩).trans (states_few f l _))))
  rintro y ⟨⟨_, _, e', u⟩, v⟩
  obtain ⟨rfl, rfl⟩ := ends_one e e'
  exact u.resolve_left v
theorem asked {j : Fin T} : ∀ {n : ℕ}, j.1 < n → P.G ω n (P.pt ω j) ≠ none
  | n + 1, l => by
    rw [Play.G, Ne, Option.or_eq_none_iff]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | l
    exacts [by simp, fun y => asked l y.1]
theorem seen_le {ω'} : P.Seen ω τ false ω' → P.Seen ω τ b ω' := .imp_right fun ⟨a, l, h⟩ => ⟨a, l.trans (Bool.false_le b), h⟩
variable (P ω τ) in
def At (fl : V.Files) (o : Octet) (g : ℕ) (a : St) : Prop := ∃ j : Fin T, ∃ m k C, (o.pts.head? = some (P.pt ω j) ∧ P.G ω j (P.pt ω j) = none) ∧
  o.Msg (P.Known ω) g 1 m ∧ o.Msg (P.Known ω) g 6 k ∧ let S := P.cover ω τ false j (P.reads ω τ false j)
  (∀ p ∈ S, ∃ ω', P.Seen ω τ false ω' ∧ o.Col (P.Known ω') g p (C p)) ∧ Rows V {p ∈ S | V.keep fl o m k p (C p)} C a
theorem at_few (f : Few V) (n : ¬ Pair (·.take 60) fun s => ∃ ω', P.Seen ω τ b ω' ∧ P.Known ω' s) (fl o g) : {a | At P ω τ fl o g a}.encard ≤ 2 ^ 17 :=
  of_mem fun _ ⟨j, m, k, C, h, h2, h7, c, _⟩ => by
  refine (Set.encard_le_encard ?_).trans (f.2 {p ∈ P.cover ω τ false j (P.reads ω τ false j) | V.keep fl o m k p (C p)} C)
  rintro a ⟨j', _, _, C', h', k2, k7, c', r⟩
  have e := Option.some.inj (h.1.symm.trans h'.1)
  obtain rfl : j = j' := le_antisymm (not_lt.1 fun l => asked l (e ▸ h.2)) (not_lt.1 fun l => asked l (e ▸ h'.2))
  have s : ∀ s, P.Known ω s → _ := fun s k => (⟨ω, .inl rfl, k⟩ : ∃ ω', P.Seen ω τ b ω' ∧ P.Known ω' s)
  obtain rfl := under_one n s s h2 k2
  obtain rfl := under_one n s s h7 k7
  have e : ∀ p ∈ P.cover ω τ false j (P.reads ω τ false j), C' p = C p := fun p i =>
    let ⟨w, a, b⟩ := c' p i; let ⟨w', a', b'⟩ := c p i; under_one n (fun s k => ⟨w, seen_le a, k⟩) (fun s k => ⟨w', seen_le a', k⟩) b b'
  have := rows_congr (U' := C) (fun p i => e p i.1) r
  rwa [show {p ∈ P.cover ω τ false j (P.reads ω τ false j) | V.keep fl o m k p (C' p) = true} = {p ∈ _ | V.keep fl o m k p (C p) = true} from
    Set.ext fun p => and_congr_right fun i => by rw [e p i]] at this
/-- If the runs read hold no pair, there are 2^61 rows at most. -/
theorem rows_few (f : Few V) (al : Always V) (n : ¬ Pair (·.take 60) fun s => ∃ ω', P.Seen ω τ b ω' ∧ P.Known ω' s) : {a | P.Row ω τ a}.encard ≤ 2 ^ 61 :=
  of_mem fun _ ⟨x, R, _, _, _, _, _, _, e, _⟩ => by
  refine (Set.encard_le_encard ?_).trans ((list_few (fun o => lt_few (at_few f n x.files o) 8) R.octets).trans
    ((mul_le_mul_left (Nat.cast_le.2 (al _ _ _ _ _ R e.2).1.2.1) _).trans_eq (by norm_num)))
  rintro a ⟨_, _, o, j, g, m, k, C, e', ⟨⟨_, _, e'', i⟩, -⟩, h, y, z, c, w⟩
  obtain ⟨rfl, rfl⟩ := ends_one e e'
  obtain ⟨rfl, rfl⟩ := ends_one e e''
  refine ⟨o, i, g % 8, Nat.mod_lt _ (by decide), j, m, k, C, ⟨h, by_contra fun n => ?_⟩, ?_⟩
  · have : P.reads ω τ false j = 0 := Nat.sInf_eq_zero.2 (.inl (.inl fun p h => (n h.2.1).elim))
    obtain ⟨_, -, _, ⟨_, _, _, -, -, -, l, -⟩, -⟩ := w
    obtain ⟨p, m⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt l)
    obtain ⟨k, l, -⟩ := ((@Finset.mem_filter _ _ (_) _ _).1 m).2.1
    omega
  · simp only [Octet.Msg, Octet.Col, Octet.Under, down3]; exact ⟨y, z, c, w⟩
theorem wide_few (f : Few V) (al : Always V) (n : ¬ P.Wide ω τ b) : {a | P.Row ω τ a}.encard ≤ 2 ^ 61 ∧ {s | Spelled 0 (P.Row ω τ) s}.encard ≤ 2 ^ 61 :=
  have := rows_few f al fun ⟨s, t, a, b, c⟩ => n ⟨s, t, .inl a, .inl b, c⟩
  ⟨this, (spelled_few (by decide) n fun _ => .inr).trans this⟩
end ShortListsModel
end ByteValidator
