import InBand.ListsSlotsBooks
/-! What the clause J gives: the pattern of repeats, read by place, is the same on both sides. -/
namespace PrivacyGame
open Hide
variable {G : Sig} {N : Nat} {H : Hist G} {β : Bij} {σ : Mat} {π : List (List Nat)}
abbrev Pay (G : Sig) := Bool → Side G
abbrev Pay.n (p : Pay G) : Nat := (p false).slots.length
def Hist.sh (H : Hist G) : Hide.Sh := H.pays.map fun p => (Pay.n p.2, fun _ => 0)
/-- the orders are listed as the payments are named -/
def Adm (H : Hist G) (σ : Mat) : Prop :=
  ∃ β, J H β ∧ ∀ (i u : Nat) (p : Pay G), H.pays[i]? = some (u, p) → Keeps (σ i) p.n ∧ ∀ j < p.n, σ i (β u j) = j
/-- the slot at place q of the i-th payment named -/
def slotAt (π : List (List Nat)) (i q : Nat) : Nat := (perm (π.getD i [])).getD q 0
theorem Adm.keeps (h : Adm H σ) : KeepsAll H.sh σ := fun u x e => by
  obtain ⟨β, -, g⟩ := h
  simp only [Hist.sh, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨p, a, rfl⟩ := e; exact (g u _ _ a).1
theorem J0.perm (h : J0 H β) {u} {p : Pay G} (m : (u, p) ∈ H.pays) : (p true).slots.length = p.n ∧
    ∃ τ : Equiv.Perm Nat, Keeps τ p.n ∧ ∀ j < p.n, τ j = β u j := by
  have a := h _ m
  have l : (p true).slots.length = p.n := by simpa using a.length_eq.symm
  exact ⟨l, permOf (a.trans (.of_eq (congrArg _ l)))⟩
theorem adm_ex (h : J H β) : ∃ σ, Adm H σ := by
  have : ∀ i : Nat, ∃ τ : Equiv.Perm Nat, ∀ u (p : Pay G), H.pays[i]? = some (u, p) →
      Keeps τ p.n ∧ ∀ j < p.n, τ (β u j) = j := fun u => by
    cases e : H.pays[u]? with
    | none => exact ⟨.refl _, nofun⟩
    | some p =>
      obtain ⟨-, τ, a, b⟩ := h.1.perm (u := p.1) (p := p.2) (List.mem_of_getElem? e)
      exact ⟨τ.symm, fun _ _ c => by cases c; exact ⟨a.symm, fun j hj => by rw [← b j hj]; simp⟩⟩
  choose σ g using this; exact ⟨σ, β, h, g⟩
theorem mem_showings {a} : a ∈ H.showings β ↔ a ∈ H.asks ∨ ∃ y ∈ H.forms, ∃ p : Pay G, H.pays.lookup y.u = some p ∧
    ∃ j < p.n, a = ⟨y.e, y.e + 2, fun d => (p d).name y.u (if d then β y.u j else j)⟩ := by
  simp [Hist.showings, eq_comm]
structure Hist.Le (H H' : Hist G) : Prop where
  pays : H.pays <+: H'.pays
  forms : H.forms ⊆ H'.forms
  asks : H.asks ⊆ H'.asks
theorem Pub.le_add (E) (C : Pub G) (q) : C.toHist.Le (C.add E q) :=
  ⟨List.prefix_append .., List.subset_append_left .., List.subset_append_left ..⟩
theorem Hist.Le.look {H'} (l : H.Le H') {u p} (e : H.pays.lookup u = some p) : H'.pays.lookup u = some p := by
  obtain ⟨x, g⟩ := l.pays; exact g ▸ look_app e
theorem Adm.mono {H'} (l : H.Le H') (h : Adm H' σ) : Adm H σ := by
  obtain ⟨β, ⟨j0, j1, j2, j3⟩, g⟩ := h
  have z := l.pays.subset
  have s : ∀ a ∈ H.showings β, a ∈ H'.showings β := fun a m => mem_showings.2
    ((mem_showings.1 m).imp (l.asks ·) fun ⟨y, a, p, b, c⟩ => ⟨y, l.forms a, p, l.look b, c⟩)
  exact ⟨β, ⟨fun p m => j0 p (z m), fun p m => j1 p (z m), fun a m b m' => j2 a (s a m) b (s b m'),
    fun y m z m' a b p c => j3 y (l.forms m) z (l.forms m') a b p (l.look c)⟩,
    fun i u p a => g i u p (by obtain ⟨x, e⟩ := l.pays; exact e ▸ get_app a)⟩
theorem perm_len (c) : (perm c).length = c.length := by simpa using (perm_perm c).length_eq
/-- u is the i-th payment named, with the plans p -/
def Hist.At (H : Hist G) (i u : Nat) (p : Pay G) : Prop := H.pays.lookup u = some p ∧ i = (H.pays.map (·.1)).idxOf u
theorem Hist.At.get {i u p} (a : H.At i u p) : H.pays[i]? = some (u, p) := a.2 ▸ look_idx a.1
theorem Hist.At.mono {H' i u p} (l : H.Le H') (a : H.At i u p) : H'.At i u p := by
  obtain ⟨x, e⟩ := l.pays
  exact ⟨l.look a.1, by rw [← e, List.map_append, List.idxOf_append_of_mem (a := u) (List.mem_map.2 ⟨_, look_mem a.1, rfl⟩), a.2]⟩
theorem slot_act {i u q p} (f : Fits N H.sh π) (e : H.At i u p) (hq : q < p.n)
    (g : Keeps (σ i) p.n ∧ ∀ j < p.n, σ i (β u j) = j) : slotAt π i q < p.n ∧ slotAt (act σ π) i q = β u (slotAt π i q) := by
  have hx : H.sh[i]? = some (p.n, fun _ => 0) := by simp [Hist.sh, e.get]
  have a := perm_act' f hx g.1
  obtain ⟨c, hc, l⟩ := f.get hx
  have l1 : q < (perm (π.getD i [])).length := by simpa [perm_len, List.getD, hc, l]
  have l2 : q < (perm ((act σ π).getD i [])).length := by rwa [← a, List.length_map] at l1
  have lt : slotAt π i q < p.n := by
    have := (perm_perm _).subset (List.getElem_mem l1)
    rw [slotAt, getD_lt l1]; simpa [List.getD, hc, l] using this
  refine ⟨lt, (σ i).injective ?_⟩
  rw [g.2 _ lt, slotAt, slotAt, ← a, getD_lt l2, getD_lt (l := List.map _ _) (by simpa using l2)]; simp

/-- a published value: word b of the pair at place q of a form, the word for epoch f of an Ask, or word b of the pair
at an open place -/
inductive Pos (G : Sig) | ver (i : Nat) (p : Pay G) (y : Frm) (q : Nat) (b : Bool) | ask (x : Showing G) (f : Nat)
  | opn (i : Nat) (p : Pay G) (u q : Nat) (b : Bool)
def Pos.Ok (H : Hist G) : Pos G → Prop
  | .ver i p y q _ => y ∈ H.forms ∧ H.At i y.u p ∧ q < p.n
  | .ask x f => x ∈ H.asks ∧ x.lo ≤ f ∧ f < x.hi ∧ ∀ d, (x.x d).isOut = false
  | .opn i p u q _ => H.At i u p ∧ q < p.n
/-- two values are one word on side d iff they have one label -/
def Pos.label (d : Bool) (π : List (List Nat)) : Pos G → Thing G × Nat
  | .ver i p y q b => lab ((p d).name y.u (slotAt π i q)) y.e b.toNat | .ask x f => (x.x d, f)
  | .opn i p u q b => (.out u (slotAt π i q), if ((p d).opn (slotAt π i q)).isSome then b.toNat else b.toNat + 2)
theorem name_out {p : Side G} {u j} : (p.name u j).isOut ↔ p.name u j = .out u j := by
  unfold Side.name; split <;> simp [Thing.isOut]
theorem opn_name {p : Side G} {u j} (h : (p.opn j).isSome) : p.name u j = .out u j := by
  unfold Side.opn at h; split at h; simp only [Side.name, *]; cases h
theorem Pos.Ok.mono {H'} (l : H.Le H') : ∀ {a : Pos G}, a.Ok H → a.Ok H'
  | .ver .., h => ⟨l.forms h.1, h.2.1.mono l, h.2.2⟩ | .ask .., h => ⟨l.asks h.1, h.2⟩ | .opn .., h => ⟨h.1.mono l, h.2⟩
theorem Adm.opn (h : Adm H σ) (f : Fits N H.sh π) {i u q p} (e : H.At i u p) (hq : q < p.n) :
    (p false).opn (slotAt π i q) = (p true).opn (slotAt (act σ π) i q) := by
  obtain ⟨β, j, g⟩ := h
  obtain ⟨a, b⟩ := slot_act f e hq (g _ _ _ e.get)
  rw [b]; exact (j.2.1 _ (look_mem e.1) _ a).1
theorem Adm.txt (h : Adm H σ) (f : Fits N H.sh π) {i u q p} (e : H.At i u p) (hq : q < p.n)
    (o : ((p false).opn (slotAt π i q)).isSome) : (p false).txt (slotAt π i q) = (p true).txt (slotAt (act σ π) i q) := by
  obtain ⟨β, j, g⟩ := h
  obtain ⟨a, b⟩ := slot_act f e hq (g _ _ _ e.get)
  rw [b]; exact (j.2.1 _ (look_mem e.1) _ a).2 o
theorem Adm.label (h : Adm H σ) (f : Fits N H.sh π) {a b : Pos G} (oa : a.Ok H) (ob : b.Ok H) :
    a.label false π = b.label false π ↔ a.label true (act σ π) = b.label true (act σ π) := by
  have op := @Adm.opn _ _ _ _ _ h f
  obtain ⟨β, ⟨-, -, j2, j3⟩, g⟩ := h
  have sa := fun {i u q p} (e : H.At i u p) (hq : q < p.n) => slot_act f e hq (g _ _ _ e.get)
  have inj : ∀ {i u p i' u' p' j j'}, H.At i u p → H.At i' u' p' → j < p.n → j' < p'.n →
      (u = u' ∧ j = j' ↔ u = u' ∧ β u j = β u' j') := fun a b l l' => and_congr_right fun e => by
    subst e; cases a.2.trans b.2.symm
    exact ⟨congrArg _, fun e => by rw [← (g _ _ _ a.get).2 _ l, ← (g _ _ _ b.get).2 _ l', e]⟩
  have va : ∀ {i p y q c x f}, (Pos.ver i p y q c).Ok H → (Pos.ask x f).Ok H →
      ((Pos.ver i p y q c).label false π = (Pos.ask x f).label false π ↔
      (Pos.ver i p y q c).label true (act σ π) = (Pos.ask x f).label true (act σ π)) := by
    rintro i p y q c x k ⟨a1, a2, a3⟩ ⟨b1, b2, b3, b4⟩
    obtain ⟨l, e⟩ := sa a2 a3
    have := j2 _ (mem_showings.2 (.inr ⟨y, a1, p, a2.1, _, l, rfl⟩)) _ (mem_showings.2 (.inl b1))
    have t := c.toNat_le
    simp only [Pos.label, lab, e, Prod.mk.injEq, Bool.false_eq_true, if_false, if_true] at this ⊢
    constructor <;> rintro ⟨u, v⟩ <;> simp only [u, b4, Bool.false_eq_true, if_false] at v
    · simp [(this (by omega)).1 u, b4, v]
    · simp [(this (by omega)).2 u, b4, v]
  have oa' : ∀ {i p u q c x f d π}, (Pos.ask x f).Ok H → (Pos.opn i p u q c).label d π ≠ (Pos.ask x f).label d π :=
    fun o e => by have := o.2.2.2 ‹_›; rw [← (Prod.mk.inj e).1] at this; cases this
  have ov : ∀ {i p u q c i' p' y q' c'}, (Pos.opn i p u q c).Ok H → (Pos.ver i' p' y q' c').Ok H →
      ((Pos.opn i p u q c).label false π = (Pos.ver i' p' y q' c').label false π ↔
      (Pos.opn i p u q c).label true (act σ π) = (Pos.ver i' p' y q' c').label true (act σ π)) := by
    rintro i p u q c i' p' y q' c' ⟨a1, a2⟩ ⟨-, b1, b2⟩
    have key : ∀ d π, (Pos.opn i p u q c).label d π = (Pos.ver i' p' y q' c').label d π ↔
        (u = y.u ∧ slotAt π i q = slotAt π i' q') ∧ ((p d).opn (slotAt π i q)).isSome ∧ c = c' := fun d π => by
      simp only [Pos.label, lab, Prod.mk.injEq]
      constructor
      · rintro ⟨e, e'⟩
        have := name_out.1 (congrArg Thing.isOut e.symm); rw [← e] at e' this
        refine ⟨Thing.out.inj this, ?_⟩
        cases c <;> cases c' <;> split at e' <;> simp_all [Thing.isOut]
      · rintro ⟨⟨rfl, e⟩, o, rfl⟩
        cases a1.1.symm.trans b1.1
        simp [← e, opn_name o, o, Thing.isOut]
    rw [key, key, op a1 a2, (sa a1 a2).2, (sa b1 b2).2, inj a1 b1 (sa a1 a2).1 (sa b1 b2).1]
  rcases a with ⟨i, p, y, q, c⟩ | ⟨x, k⟩ | ⟨i, p, u, q, c⟩ <;> rcases b with ⟨i', p', y', q', c'⟩ | ⟨x', k'⟩ | ⟨i', p', u', q', c'⟩
  · obtain ⟨a1, a2, a3⟩ := oa; obtain ⟨b1, b2, b3⟩ := ob
    obtain ⟨l, e⟩ := sa a2 a3
    obtain ⟨l', e'⟩ := sa b2 b3
    have h2 := j2 _ (mem_showings.2 (.inr ⟨y, a1, p, a2.1, _, l, rfl⟩)) _ (mem_showings.2 (.inr ⟨y', b1, p', b2.1, _, l', rfl⟩))
    have h3 := fun u v => j3 y a1 y' b1 u v p a2.1 _ l
    have t := c.toNat_le; have t' := c'.toNat_le
    simp only [Pos.label, lab, e, e', Prod.mk.injEq, Bool.false_eq_true, if_false, if_true, ← name_out] at h2 h3 ⊢
    generalize slotAt π i q = j at *; generalize slotAt π i' q' = j' at *
    by_cases s : y.u = y'.u ∧ j = j'
    · obtain ⟨s, rfl⟩ := s
      rw [← s] at b2 ⊢; cases a2.1.symm.trans b2.1
      have := h3 s
      by_cases w : y.e = y'.e
      · simp only [true_and, w]; split <;> split <;> omega
      · simp only [true_and, this w]
    have o : ∀ d k k', ¬ (y.u = y'.u ∧ k = k') → (p d).name y.u k = (p' d).name y'.u k' →
        ((p' d).name y'.u k').isOut = false := fun d k k' s u => by
      by_contra c; have c := Bool.of_not_eq_false c
      have d := name_out.1 (u ▸ c); rw [name_out.1 c, d] at u; exact s (by simpa using u)
    have o0 := o false _ _ s
    have o1 := o true _ _ (mt (inj a2 b2 l l').2 s)
    constructor <;> rintro ⟨u, v⟩
    · simp only [u, o0 u, Bool.false_eq_true, if_false] at v
      have := (h2 (by omega)).1 u; simp [this, o1 this, v]
    · simp only [u, o1 u, Bool.false_eq_true, if_false] at v
      have := (h2 (by omega)).2 u; simp [this, o0 this, v]
  · exact va oa ob
  · rw [eq_comm, ov ob oa, eq_comm]
  · rw [eq_comm, va ob oa, eq_comm]
  · have := j2 _ (mem_showings.2 (.inl oa.1)) _ (mem_showings.2 (.inl ob.1))
    obtain ⟨-, a2, a3, -⟩ := oa; obtain ⟨-, b2, b3, -⟩ := ob
    simp only [Pos.label, Prod.mk.injEq]
    exact and_congr_left fun e => this (by omega)
  · exact iff_of_false (oa' oa).symm (oa' oa).symm
  · exact ov oa ob
  · exact iff_of_false (oa' ob) (oa' ob)
  · simp only [Pos.label, Prod.mk.injEq, Thing.out.injEq, op oa.1 oa.2, op ob.1 ob.2]
    rw [inj oa.1 ob.1 (sa oa.1 oa.2).1 (sa ob.1 ob.2).1, ← (sa oa.1 oa.2).2, ← (sa ob.1 ob.2).2]
end PrivacyGame
