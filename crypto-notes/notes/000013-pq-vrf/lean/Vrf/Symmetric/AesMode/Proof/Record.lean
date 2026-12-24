import Vrf.Symmetric.AesMode.Statement
import Vrf.Symmetric.AesMode.Proof.Entries
import Vrf.Symmetric.AesMode.Proof.Cost
/-! # Records of the game on a fixed hash: entries, tests and their cost -/
noncomputable section
namespace Vrf.Symmetric.AesMode.Setting
open Classical Common Vrf.Core Function Vrf.Tape Finset
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable (C : Setting)
abbrev Msg := C.Call ⊕ C.Sys.Ask
abbrev Rep : C.Msg → Type := Two C.Ans C.Sys.Reply
abbrev Key := C.A ⊕ C.A'
/-- The secret key and the ciphers. -/
abbrev Tp := C.X × (C.Key → Equiv.Perm C.X)
variable {C} (g : C.PK × C.In → C.A × C.X) (pk : C.PK) (ω : C.Tp)
def at' (a : C.Key) (b : C.X) : C.X := ω.2 a (b + ω.1) + ω.1
def val (x : C.In) : C.X := at' ω (.inl (g (pk, x)).1) (g (pk, x)).2
def keyOf (s : C.Seed) : C.X × C.X :=
  (at' ω (.inr (C.base s false).1) (C.base s false).2, at' ω (.inr (C.base s true).1) (C.base s true).2)
def reply : (x : C.Msg) → C.Rep x
  | .inl (.inl c) => Core.both (ω.2 c.1) c.2
  | .inl (.inr z) => g z
  | .inr (.output x) => .some (val g pk ω x)
  | .inr (.act (.inr _)) => ()
  | .inr (.act (.inl a)) => a.elim
  | .inr (.peek p) => p.elim
def host : Host C.Rep := fun _ => reply g pk ω
/-- The entry that a query shows, the keyed entry behind a value, and what else a true answer meets. -/
def query : (x : C.Msg) × C.Rep x → Option (Ent C.Key C.X)
  | ⟨.inl (.inl (a, true, u)), w⟩ => .some (a, u, w)
  | ⟨.inl (.inl (a, false, w)), u⟩ => .some (a, u, w)
  | _ => none
def entry : (x : C.Msg) × C.Rep x → Option (Ent C.Key C.X)
  | ⟨.inr (.output x), r⟩ => .some (.inl (g (pk, x)).1, (g (pk, x)).2, r.getD 0)
  | _ => none
def plain : (x : C.Msg) × C.Rep x → Prop
  | ⟨.inl (.inr z), r⟩ => r = g z
  | ⟨.inr (.output _), r⟩ => r.isSome
  | _ => True
def Qs (l : Rec C.Rep) : List (Ent C.Key C.X) := l.filterMap query
def pub : List (Ent C.Key C.X) := [(.inr (C.base pk.1 false).1, (C.base pk.1 false).2, pk.2.1),
  (.inr (C.base pk.1 true).1, (C.base pk.1 true).2, pk.2.2)]
def Vs (l : Rec C.Rep) : Finset (Ent C.Key C.X) := (l.filterMap (entry g pk) ++ pub pk).toFinset
def asked (l : Rec C.Rep) (x : C.In) : Prop := ∃ r, ⟨.inr (.output x), r⟩ ∈ l
theorem at_iff (a b v) : v = at' ω a b ↔ ω.2 a (b + ω.1) = v + ω.1 := by
  rw [at']; refine ⟨fun e => by rw [e, add_assoc, C.xor, add_zero], fun e => by rw [e, add_assoc, C.xor, add_zero]⟩
theorem reply_iff (e : (x : C.Msg) × C.Rep x) : e.2 = reply g pk ω e.1 ↔ plain g e ∧
    (∀ q ∈ query e, ω.2 q.1 q.2.1 = q.2.2) ∧ ∀ v ∈ entry g pk e, ω.2 v.1 (v.2.1 + ω.1) = v.2.2 + ω.1 := by
  obtain ⟨(⟨a, _ | _, u⟩ | z) | (x | (a | a) | p), r⟩ := e
  · exact ⟨fun e => ⟨trivial, by rintro _ ⟨⟩; exact (Equiv.eq_symm_apply _).1 e, by rintro _ ⟨⟩⟩,
      fun e => (Equiv.eq_symm_apply _).2 (e.2.1 _ rfl)⟩
  · exact ⟨fun e => ⟨trivial, by rintro _ ⟨⟩; exact e.symm, by rintro _ ⟨⟩⟩, fun e => (e.2.1 _ rfl).symm⟩
  · exact ⟨fun e => ⟨e, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩, fun e => e.1⟩
  · cases r
    · exact ⟨by rintro ⟨⟩, fun e => by cases e.1⟩
    · exact ⟨fun e => ⟨rfl, by rintro _ ⟨⟩, by rintro _ ⟨⟩; exact (at_iff ..).1 (Option.some.inj e)⟩,
        fun e => congrArg Option.some ((at_iff ..).2 (e.2.2 _ rfl))⟩
  · exact a.elim
  · exact ⟨fun e => ⟨trivial, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩, fun _ => rfl⟩
  · exact p.elim
theorem fits_all {l : Rec C.Rep} : Fits (host g pk ω) l ↔ ∀ e ∈ l, e.2 = reply g pk ω e.1 := by
  induction l with
  | nil => simp [Fits]
  | cons e l ih => simp only [Fits, ih, List.forall_mem_cons]; rfl
theorem fits_iff {l : Rec C.Rep} : keyOf ω pk.1 = pk.2 ∧ Fits (host g pk ω) l ↔
    (∀ e ∈ l, plain g e) ∧ Agree (known (Qs l).toFinset (Vs g pk l) ω.1) ω.2 := by
  have k : keyOf ω pk.1 = pk.2 ↔ ∀ v ∈ pub pk, ω.2 v.1 (v.2.1 + ω.1) = v.2.2 + ω.1 := by
    simp only [pub, List.forall_mem_cons, keyOf, Prod.ext_iff, ← at_iff]; simp [eq_comm]
  simp only [k, fits_all, reply_iff, Agree, known, mem_union, mem_image, Vs, Qs, List.mem_toFinset, List.mem_append,
    List.mem_filterMap]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun e he => (h₂ e he).1, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨fun v hv => h₂ _ (.inr ⟨v, .inr hv, rfl⟩),
    fun e he => ⟨h₁ e he, fun q hq => h₂ _ (.inl ⟨e, he, hq⟩), fun v hv => h₂ _ (.inr ⟨v, .inl ⟨e, he, hv⟩, rfl⟩)⟩⟩⟩
  rintro e (⟨u, hu, hq⟩ | ⟨v, ⟨u, hu, hv⟩ | hv, rfl⟩)
  · exact (h₂ u hu).2.1 _ hq
  · exact (h₂ u hu).2.2 _ hv
  · exact h₁ v hv

/-- No keyed entry so far has the cipher key and input of x. -/
def New (l : Rec C.Rep) (x : C.In) : Prop := ∀ v ∈ Vs g pk l, v.1 = .inl (g (pk, x)).1 → v.2.1 ≠ (g (pk, x)).2
/-- The keys at which the call brings a query and a keyed entry together. -/
def tests (l : Rec C.Rep) : C.Msg → Finset C.X
  | .inl (.inl (a, true, u)) => ((Vs g pk l).filter (·.1 = a)).image (u - ·.2.1)
  | .inl (.inl (a, false, w)) => ((Vs g pk l).filter (·.1 = a)).image (w - ·.2.2)
  | .inr (.output x) => if New g pk l x then
      (((Qs l).filter (·.1 = .inl (g (pk, x)).1)).map (·.2.1 - (g (pk, x)).2)).toFinset else ∅
  | _ => ∅
def cost (l : Rec C.Rep) : C.Msg → ℕ
  | .inl (.inl c) => load (Vs g pk l) c.1
  | .inr (.output x) => if New g pk l x then ((Qs l).filter (·.1 = .inl (g (pk, x)).1)).length else 0
  | .inr (.act _) => 1
  | _ => 0
def spent (l : Rec C.Rep) : ℕ := ((Qs l).map fun q => load (Vs g pk l) q.1).sum + l.countP (C.guesses ·.1)
theorem tests_le (l x) : (tests g pk l x).card ≤ cost g pk l x := by
  rcases x with (⟨a, _ | _, u⟩ | z) | (x | a | p) <;> simp only [tests, cost]
  · exact card_image_le
  · exact card_image_le
  · rfl
  · split_ifs
    · exact (List.toFinset_card_le _).trans (by simp)
    · rfl
  · simp
  · rfl
theorem load_mono {κ X : Type} {S S' : Finset (Ent κ X)} (h : S ⊆ S') (a) : load S a ≤ load S' a :=
  card_le_card (filter_subset_filter _ h)
theorem pay (l x r) : spent g pk l + cost g pk l x ≤ spent g pk (⟨x, r⟩ :: l) := by
  rcases x with (⟨a, _ | _, u⟩ | z) | (x | a | p)
  · exact le_of_eq (add_right_comm .. |>.trans (congrArg (· + _) (add_comm ..)))
  · exact le_of_eq (add_right_comm .. |>.trans (congrArg (· + _) (add_comm ..)))
  · rfl
  · have v : Vs g pk (⟨.inr (.output x), r⟩ :: l) = insert (.inl (g (pk, x)).1, (g (pk, x)).2, r.getD 0) (Vs g pk l) := by
      simp [Vs, entry]
    have q : Qs (⟨.inr (.output x), r⟩ :: l) = Qs l := rfl
    simp only [spent, cost, v, q, List.countP_cons, guesses]
    rw [add_right_comm]
    refine add_le_add ?_ (Nat.le_add_right _ _)
    generalize Qs l = L
    split_ifs with n
    · induction L with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        split_ifs with e1
        · have : load (insert (.inl (g (pk, x)).1, (g (pk, x)).2, r.getD 0) (Vs g pk l)) e.1 = load (Vs g pk l) e.1 + 1 := by
            rw [load, filter_insert, if_pos (of_decide_eq_true e1).symm,
              card_insert_of_notMem fun m => n _ (mem_filter.1 m).1 rfl rfl]; rfl
          rw [this, List.length_cons]; omega
        · have := load_mono (subset_insert (.inl (g (pk, x)).1, (g (pk, x)).2, r.getD 0) (Vs g pk l)) e.1
          omega
    · exact List.sum_le_sum fun e _ => load_mono (subset_insert _ _) _
  · exact le_of_eq ((add_assoc ..).trans (congrArg₂ _ rfl (List.countP_cons_of_pos rfl).symm))
  · exact p.elim
theorem spent_mono {l l' : Rec C.Rep} (h : l' <:+ l) : spent g pk l' ≤ spent g pk l := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => rfl
  | cons e t ih => exact ih.trans ((Nat.le_add_right _ _).trans (pay g pk _ e.1 e.2))
theorem Vs_mono {l l' : Rec C.Rep} (h : l' <:+ l) : Vs g pk l' ⊆ Vs g pk l := fun v hv => by
  simp only [Vs, List.mem_toFinset, List.mem_append, List.mem_filterMap] at hv ⊢
  exact hv.imp_left fun ⟨e, he, x⟩ => ⟨e, h.subset he, x⟩
/-- The first call after which the key is not clean tests it. -/
theorem first_touch {l : Rec C.Rep} (w : keyOf ω pk.1 = pk.2) (f : Fits (host g pk ω) l)
    (h : ¬ Clean (Qs l).toFinset (Vs g pk l) ω.1) :
    ∃ e l', e :: l' <:+ l ∧ Clean (Qs l').toFinset (Vs g pk l') ω.1 ∧ ω.1 ∈ tests g pk l' e.1 := by
  induction l with
  | nil => exact (h (by simp [Clean, Qs])).elim
  | cons e l ih =>
    by_cases c : Clean (Qs l).toFinset (Vs g pk l) ω.1
    swap
    · obtain ⟨e', l', s, r⟩ := ih f.2 c
      exact ⟨e', l', s.trans (List.suffix_cons _ _), r⟩
    refine ⟨e, l, List.suffix_refl _, c, ?_⟩
    have ag := ((fits_iff g pk ω).1 ⟨w, f⟩).2
    simp only [Clean, not_forall, not_not] at h
    obtain ⟨q, hq, v, hv, k, t⟩ := h
    have av := ag _ (mem_union_right _ (mem_image_of_mem _ hv))
    have aq := ag _ (mem_union_left _ hq)
    obtain ⟨(⟨a, _ | _, u⟩ | z) | (x | a | p), r⟩ := e
    · simp only [Qs, Vs, List.filterMap_cons, query, entry, List.toFinset_cons, mem_insert] at hq hv
      rcases hq with rfl | hq
      · refine mem_image.2 ⟨v, mem_filter.2 ⟨hv, k.symm⟩, ?_⟩
        simp only [shift] at av aq k t
        rw [← aq, t, k, av, add_sub_cancel_left]
      · exact (c q hq v hv k t).elim
    · simp only [Qs, Vs, List.filterMap_cons, query, entry, List.toFinset_cons, mem_insert] at hq hv
      rcases hq with rfl | hq
      · exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, k.symm⟩, by simp only at t; rw [t, add_sub_cancel_left]⟩
      · exact (c q hq v hv k t).elim
    · exact (c q hq v hv k t).elim
    · simp only [Qs, Vs, List.filterMap_cons, query, entry, List.cons_append, List.toFinset_cons, mem_insert] at hq hv
      rcases hv with rfl | hv
      · have n : New g pk l x := fun v hv k' t' => c q hq v hv (k.trans k'.symm) (by rw [t, t'])
        simp only [tests, if_pos n, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨q, ⟨List.mem_toFinset.1 hq, k⟩, by simp only at t; rw [t, add_sub_cancel_left]⟩
      · exact (c q hq v hv k t).elim
    · exact (c q hq v hv k t).elim
    · exact p.elim
end Vrf.Symmetric.AesMode.Setting
