import Validator.Planted.ClaimBites
/-! The comments "unique" of the statement, proved for every V: the existential choices in Read and Row are not free. -/
open Classical
namespace ByteValidator.PlantedCases
theorem path_one {Op Op' : Str → Str → Prop} (h : ∀ d s s', Op d s → Op' d s' → s = s') {w} :
    ∀ {os d s s'}, Path Op w os d s → Path Op' w os d s' → s = s'
  | [], _, _, _, a, b => h _ _ _ a b
  | _ :: _, _, _, _, ⟨_, a, x⟩, ⟨_, b, y⟩ => path_one h x (h _ _ _ a b ▸ y)
theorem one_of {α β : Type} {P : β → Prop} {Q : β → α → Prop} {n : ℕ∞} (u : ∀ x y a, P x → P y → Q y a → Q x a) (f : ∀ x, {a | Q x a}.encard ≤ n) :
    {a | ∃ x, P x ∧ Q x a}.encard ≤ n := by
  by_cases e : ∃ x, P x
  · obtain ⟨x, p⟩ := e
    refine le_trans (Set.encard_le_encard ?_) (f x)
    rintro a ⟨y, q, r⟩; exact u x y a p q r
  · rw [show {a | ∃ x, P x ∧ Q x a} = ∅ from Set.eq_empty_of_forall_notMem fun a ⟨y, q, _⟩ => e ⟨y, q⟩, Set.encard_empty]; exact zero_le
/-- A seal names at most 2^44 states. -/
theorem read_few {V} (f : Few V) (z : Seal) (g : Log) : {a | z.Read V g a}.encard ≤ 2 ^ 44 := by
  by_cases i : ∀ d p p', Gave g d p → Gave g d p' → p = p'
  · refine le_trans (Set.encard_le_encard fun a (h : z.Read V g a) => h.2) (one_of (P := fun U : ℕ → Str => ∀ q, z.Found g q (U q) ∨ (U q = [] ∧ ∀ u, ¬ z.Found g q u)) (fun U U' a x y h => ?_) (f.1 z))
    refine (funext fun q => ?_ : U' = U) ▸ h
    rcases x q with ⟨p, a, e⟩ | x <;> rcases y q with ⟨p', a', e'⟩ | y
    · rw [e, e']; exact List.flatMap_congr fun j m => by rw [path_one i (a j (List.mem_range.mp m)) (a' j (List.mem_range.mp m))]
    · exact (y.2 _ ⟨p, a, e⟩).elim
    · exact (x.2 _ ⟨p', a', e'⟩).elim
    · rw [x.1, y.1]
  · rw [show {a | z.Read V g a} = ∅ from Set.eq_empty_of_forall_notMem fun a h => i h.1, Set.encard_empty]; exact zero_le
theorem under_one {A S S' : Str → Prop} (n : ¬ Pair (·.take 60) A) (a : ∀ s, S s → A s) (b : ∀ s, S' s → A s) {o : Octet} {i g os s s'}
    (x : o.Under S i g os s) (y : o.Under S' i g os s') : s = s' :=
  path_one (fun d s s' ⟨p, l, t, e⟩ ⟨q, _, t', e'⟩ => by_contra fun k => n ⟨s, s', a s p, b s' q, k, by
    simp only [← e, ← e', List.take_append_of_le_length l]⟩) x y
theorem rows_congr {V S U U' a} (e : ∀ p ∈ S, U p = U' p) : Rows V S U a → Rows V S U' a
  | ⟨j, l, φ, ⟨b, D, P, h1, h2, h3, h4, h5, h6⟩, r⟩ =>
    ⟨j, l, φ, ⟨b, D, P, h1, h2, h3, h4, fun q m => by simpa only [e q (Finset.mem_filter.mp m).2] using h5 q m, h6⟩, r⟩
variable {V} (Γ : Game V) {T N : ℕ} (ω : Tape T) (τ : Fin N → Tape T)
def RowAt (o : Octet) (j : Fin T) (g : ℕ) (a : St) : Prop := let S := Γ.cover ω τ j (Γ.reads ω τ j); ∃ x : Str × Str × (ℕ → Str),
  (o.Msg (Γ.Known ω) g 1 x.1 ∧ o.Msg (Γ.Known ω) g 6 x.2.1 ∧ ∀ p ∈ S, ∃ ω', Γ.Seen ω τ ω' ∧ o.Col (Γ.Known ω') g p (x.2.2 p)) ∧
  Rows V {p ∈ S | V.keep Γ.files o x.1 x.2.1 p (x.2.2 p)} x.2.2 a
/-- If the runs read hold no pair, an octet, a call and a group name at most 2^17 rows. -/
theorem row_few (f : Few V) (n : ¬ Pair (·.take 60) fun s => ∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s) (o j g) :
    {a | RowAt Γ ω τ o j g a}.encard ≤ 2 ^ 17 := by
  have f := f.2
  generalize (2 : ℕ∞) ^ 17 = c at f ⊢
  unfold RowAt
  refine one_of ?_ fun x => f _ _
  · rintro ⟨m, k, U⟩ ⟨m', k', U'⟩ a x y h
    have s : ∀ s, Γ.Known ω s → _ := fun s k => (⟨ω, .inl rfl, k⟩ : ∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s)
    obtain rfl : m = m' := under_one n s s x.1 y.1
    obtain rfl : k = k' := under_one n s s x.2.1 y.2.1
    have e : ∀ p ∈ Γ.cover ω τ j (Γ.reads ω τ j), U' p = U p := fun p i =>
      let ⟨w, a, b⟩ := y.2.2 p i; let ⟨w', a', b'⟩ := x.2.2 p i; under_one n (fun s k => ⟨w, a, k⟩) (fun s k => ⟨w', a', k⟩) b b'
    have := rows_congr (U' := U) (fun p i => e p i.1) h
    rwa [show {p ∈ Γ.cover ω τ j (Γ.reads ω τ j) | V.keep Γ.files o m k p (U' p) = true} = {p ∈ Γ.cover ω τ j (Γ.reads ω τ j) | V.keep Γ.files o m k p (U p) = true} from
      Set.ext fun p => and_congr_right fun i => by rw [e p i]] at this
theorem down3 (g) : down 3 (g % 8) = down 3 g := by
  simp only [down, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.cons.injEq, and_true]
  omega
/-- Every row comes from a reported octet, the FIRST call of its head, and one of eight groups. -/
theorem row_src {a} (h : Γ.Row ω τ a) : ∃ R ∈ Γ.report ω, ∃ o ∈ R.octets, ∃ j : Fin T, ∃ g < 8, o.pts.head? = some (Γ.pt ω j) ∧
    Γ.G ω j (Γ.pt ω j) = none ∧ RowAt Γ ω τ o j g a := by
  obtain ⟨o, j, g, m, k, U, ⟨⟨R, r, i⟩, -⟩, e, x, y, c, w⟩ := h
  refine ⟨R, r, o, i, j, g % 8, Nat.mod_lt _ (by decide), e, by_contra fun n => ?_, (m, k, U), ?_, w⟩
  · have : Γ.reads ω τ j = 0 := Nat.sInf_eq_zero.mpr (.inl (.inl fun p h => (n h.2.1).elim))
    obtain ⟨_, -, _, ⟨_, _, _, -, -, -, l, -⟩, -⟩ := w
    obtain ⟨p, m⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt l)
    obtain ⟨k, l, -⟩ := ((@Finset.mem_filter _ _ (_) _ _).mp m).2.1
    omega
  · simp only [Octet.Msg, Octet.Col, Octet.Under, down3]; exact ⟨x, y, c⟩
/-- No pair from padding. -/
theorem pad_inj {s t : Str} (h : pad s = pad t) : s = t := by
  have k : ∀ (m n : ℕ) (a b : Str), zero m ++ 0x1F :: a = zero n ++ 0x1F :: b → a = b := by
    intro m; induction m with
    | zero => rintro (_ | n) a b e; exacts [(List.cons.inj e).2, absurd (List.cons.inj e).1 (by decide)]
    | succ m ih => rintro (_ | n) a b e; exacts [absurd (List.cons.inj e).1 (by decide), ih n a b (List.cons.inj e).2]
  have := congrArg List.reverse h
  rw [pad_eq_fast] at this; unfold Fast.pad at this
  split at this <;> split at this <;> simp only [zero, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_replicate,
    List.cons_append, List.append_assoc, List.cons.injEq] at this
  · exact List.reverse_inj.mp this.2
  · exact absurd this.1 (by decide)
  · exact absurd this.1 (by decide)
  · exact List.reverse_inj.mp (k _ _ _ _ this.2)
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.read_few
#print axioms ByteValidator.PlantedCases.row_few
#print axioms ByteValidator.PlantedCases.row_src
#print axioms ByteValidator.PlantedCases.pad_inj
