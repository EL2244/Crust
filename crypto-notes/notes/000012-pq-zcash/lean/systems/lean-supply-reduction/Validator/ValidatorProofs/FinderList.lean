import Validator.Lists
import Validator.ValidatorProofs.PublicList
import Validator.ValidatorProofs.Few
import Validator.ValidatorProofs.Glue
import Validator.ValidatorProofs.LedgerAccepts
import Validator.ValidatorParts.Validator
/-! The finder's lists are short: for every V with Few and Brief, and for theV. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
namespace ShortLists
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
theorem read_few (f : Few V) (z : Seal) (g : Log) : {a | z.Read V g a}.encard ≤ 2 ^ 44 := of_mem fun _ ⟨i, U, x, _⟩ => by
  refine (Set.encard_le_encard ?_).trans (f.1 z U)
  rintro a ⟨-, U', y, e⟩
  refine (funext fun q => ?_ : U' = U) ▸ e
  rcases x q with ⟨p, a, e⟩ | x <;> rcases y q with ⟨p', a', e'⟩ | y
  · rw [e, e']; exact List.flatMap_congr fun j m => by rw [path_one i (a j (List.mem_range.1 m)) (a' j (List.mem_range.1 m))]
  · exact (y.2 _ ⟨p, a, e⟩).elim
  · exact (x.2 _ ⟨p', a', e'⟩).elim
  · rw [x.1, y.1]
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
variable {T N : ℕ} {Γ : Game V} {ω : Tape T} {τ : Fin N → Tape T}
/-- Off a pair, a run knows the public strings and 2^77 more. -/
theorem known_few (f : Few V) (b : Brief V) (n : ¬ Pair (·.take 60) (Γ.Known ω)) :
    {s | Γ.Known ω s ∧ ¬ ∃ ch ∈ Γ.chain ω, ch.Pub Γ.c (Γ.claims ω) s}.encard ≤ 2 ^ 33 * 2 ^ 44 := of_mem fun _ ⟨⟨R, e, _⟩, _⟩ => by
  refine (Set.encard_le_encard ?_).trans ((spelled_few (by decide) n fun y u => ⟨R, e, .inr u⟩).trans
    ((list_few (fun z => read_few f z _) _).trans ((mul_le_mul_left (Nat.cast_le.2 (b _ _ _ _ _ R e).1) _).trans_eq (by norm_num))))
  rintro y ⟨⟨_, e', u⟩, v⟩
  exact Option.mem_unique e' e ▸ u.resolve_left v
theorem asked {j : Fin T} : ∀ {n : ℕ}, j.1 < n → Γ.G ω n (Γ.pt ω j) ≠ none
  | n + 1, l => by
    rw [Game.G, Ne, Option.or_eq_none_iff]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | l
    exacts [by simp, fun y => asked l y.1]
variable (Γ ω τ) in
def At (o : Octet) (g : ℕ) (a : St) : Prop := ∃ j : Fin T, ∃ m k C, (o.pts.head? = some (Γ.pt ω j) ∧ Γ.G ω j (Γ.pt ω j) = none) ∧
  o.Msg (Γ.Known ω) g 1 m ∧ o.Msg (Γ.Known ω) g 6 k ∧ let S := Γ.cover ω τ j (Γ.reads ω τ j)
  (∀ p ∈ S, ∃ ω', Γ.Seen ω τ ω' ∧ o.Col (Γ.Known ω') g p (C p)) ∧ Rows V {p ∈ S | V.keep Γ.files o m k p (C p)} C a
theorem at_few (f : Few V) (n : ¬ Pair (·.take 60) fun s => ∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s) (o g) : {a | At Γ ω τ o g a}.encard ≤ 2 ^ 17 :=
  of_mem fun _ ⟨j, m, k, C, h, h2, h7, c, _⟩ => by
  refine (Set.encard_le_encard ?_).trans (f.2 {p ∈ Γ.cover ω τ j (Γ.reads ω τ j) | V.keep Γ.files o m k p (C p)} C)
  rintro a ⟨j', _, _, C', h', k2, k7, c', r⟩
  have e := Option.some.inj (h.1.symm.trans h'.1)
  obtain rfl : j = j' := le_antisymm (not_lt.1 fun l => asked l (e ▸ h.2)) (not_lt.1 fun l => asked l (e ▸ h'.2))
  have s : ∀ s, Γ.Known ω s → _ := fun s k => (⟨ω, .inl rfl, k⟩ : ∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s)
  obtain rfl := under_one n s s h2 k2
  obtain rfl := under_one n s s h7 k7
  have e : ∀ p ∈ Γ.cover ω τ j (Γ.reads ω τ j), C' p = C p := fun p i =>
    let ⟨w, a, b⟩ := c' p i; let ⟨w', a', b'⟩ := c p i; under_one n (fun s k => ⟨w, a, k⟩) (fun s k => ⟨w', a', k⟩) b b'
  have := rows_congr (U' := C) (fun p i => e p i.1) r
  rwa [show {p ∈ Γ.cover ω τ j (Γ.reads ω τ j) | V.keep Γ.files o m k p (C' p) = true} = {p ∈ _ | V.keep Γ.files o m k p (C p) = true} from
    Set.ext fun p => and_congr_right fun i => by rw [e p i]] at this
/-- If the runs read hold no pair, there are 2^61 rows at most. -/
theorem rows_few (f : Few V) (b : Brief V) (n : ¬ Pair (·.take 60) fun s => ∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s) : {a | Γ.Row ω τ a}.encard ≤ 2 ^ 61 :=
  of_mem fun _ ⟨_, _, _, _, _, _, ⟨⟨R, e, _⟩, _⟩, _⟩ => by
  refine (Set.encard_le_encard ?_).trans ((list_few (fun o => lt_few (at_few f n o) 8) R.octets).trans
    ((mul_le_mul_left (Nat.cast_le.2 (b _ _ _ _ _ R e).2) _).trans_eq (by norm_num)))
  rintro a ⟨o, j, g, m, k, C, ⟨⟨_, e', i⟩, -⟩, h, y, z, c, w⟩
  obtain rfl := Option.mem_unique e e'
  refine ⟨o, i, g % 8, Nat.mod_lt _ (by decide), j, m, k, C, ⟨h, by_contra fun n => ?_⟩, ?_⟩
  · have : Γ.reads ω τ j = 0 := Nat.sInf_eq_zero.2 (.inl (.inl fun p h => (n h.2.1).elim))
    obtain ⟨_, -, _, ⟨_, _, _, -, -, -, l, -⟩, -⟩ := w
    obtain ⟨p, m⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt l)
    obtain ⟨k, l, -⟩ := ((@Finset.mem_filter _ _ (_) _ _).1 m).2.1
    omega
  · simp only [Octet.Msg, Octet.Col, Octet.Under, down3]; exact ⟨y, z, c, w⟩
end ShortLists
open ShortLists in
theorem finderListed {V : Validator} (f : Few V) (b : Brief V) : FinderListed V := fun _ _ _ _ _ =>
  ⟨or_iff_not_imp_left.2 (known_few f b), or_iff_not_imp_left.2 fun n =>
    have := rows_few f b fun ⟨s, t, x, y, z⟩ => n ⟨s, t, .inl x, .inl y, z⟩
    ⟨this, (spelled_few (by decide) n fun _ => .inr).trans this⟩⟩
theorem publicListed {X : Type} (M : Mods X) : PublicListed (mkV M) := fun _ _ _ _ _ e => by
  obtain ⟨_, x⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨-, s, _, t, -⟩ := run_ok x
  obtain ⟨p, -, v⟩ := (ledgerV_ok _ _ _ _ _ _ t).1
  exact ⟨s.ch, p, fun cl => ⟨ExecLedger.pub_list v cl, ExecLedger.cut_claims v⟩⟩
theorem listed : Listed theV := ⟨publicListed theM, finderListed (few theM) (brief theM)⟩
end ByteValidator
#print axioms ByteValidator.listed
