import EKEX.Cost

/-! # Two parties who take turns

`Dialogue turn now μ s` says that two parties with private coins and circuits of `s` gates can hold a conversation after which the
messages and their two memories have the law `μ`. The rules of this file build such a conversation one message at a time. -/

noncomputable section
namespace EKEX.Program
open Complexity
variable {Ω Ω' α α' β β' γ A A' B B' C C' M M' N : Type} [Bits α] [Bits α'] [Bits β] [Bits β'] [Bits γ] [Bits A] [Bits A'] [Bits B] [Bits B']
  [Bits C] [Bits C'] [Bits M] [Bits M'] [Bits N] {s t u now : ℕ}

/-! ## What can be computed from what -/

/-- A circuit of `s` gates computes the bits of `f ω` from those of `known ω`. -/
def From (known : Ω → α) (f : Ω → β) (s : ℕ) : Prop := @HasCirc Ω β (writtenAs known) _ f s

/-- Every bit of `f ω` is a bit of `g ω`. -/
def Among (f : Ω → α) (g : Ω → β) : Prop := ∀ j, ∃ i, ∀ ω, bit j (f ω) = bit i (g ω)

theorem Among.refl (f : Ω → α) : Among f f := fun j => ⟨j, fun _ => rfl⟩

theorem Among.prod {f : Ω → α} {g : Ω → β} {f' : Ω → α'} {g' : Ω → β'} (h : Among f g) (h' : Among f' g') :
    Among (fun ω => (f ω, f' ω)) fun ω => (g ω, g' ω)
  | .inl j => (h j).elim fun i same => ⟨.inl i, same⟩
  | .inr j => (h' j).elim fun i same => ⟨.inr i, same⟩

theorem Among.fst (f : Ω → α × β) : Among (fun ω => (f ω).1) f := fun j => ⟨.inl j, fun _ => rfl⟩
theorem Among.snd (f : Ω → α × β) : Among (fun ω => (f ω).2) f := fun j => ⟨.inr j, fun _ => rfl⟩

namespace From
variable {known : Ω → α} {f : Ω → β}

theorem mono (h : From known f s) (le : s ≤ t) : From known f t := letI := writtenAs known; HasCirc.mono h le

theorem wires (h : Among f known) : From known f 0 := letI := writtenAs known; Circuit.recode (f := fun ω : Ω => ω) Circuit.input h

theorem pair {g : Ω → γ} (hf : From known f s) (hg : From known g t) : From known (fun ω => (f ω, g ω)) (s + t) :=
  letI := writtenAs known; Circuit.pair hf hg

theorem apply {g : β → γ} (hf : From known f s) (hg : HasCirc g t) : From known (fun ω => g (f ω)) (s + t) :=
  letI := writtenAs known; (Circuit.after hg f hf).mono (add_comm t s).le

/-- With more to read and less to write. -/
theorem rewire (h : From known f s) (e : Ω' → Ω) {known' : Ω' → α'} {f' : Ω' → β'} (more : Among (fun ω => known (e ω)) known')
    (less : Among f' fun ω => f (e ω)) : From known' f' s :=
  letI := writtenAs known; letI := writtenAs known'
  Circuit.recode (Circuit.after (t := 0) h e (wires more)) less

end From

/-! ## One party -/

/-- The bits of `m` at the positions with the property `P`. -/
def part (P : Idx M → Prop) (m : M) (i : {i // P i}) : F2 := bit i.1 m

/-- From its `coins` and the earlier messages, a party computes what is `said` in each turn of the same parity as `now`. From its coins
and all messages it computes its `memory`. -/
structure Party (turn : Idx M → ℕ) (now : ℕ) (coins : Ω → C) (said : Ω → M) (memory : Ω → A) (s : ℕ) : Prop where
  speaks : ∀ t, t % 2 = now % 2 → From (fun ω => (coins ω, part (turn · < t) (said ω))) (fun ω => part (turn · = t) (said ω)) s
  knows : From (fun ω => (coins ω, said ω)) memory s

namespace Party
variable {turn : Idx M → ℕ} {coins : Ω → C} {said : Ω → M} {memory : Ω → A}

theorem mono {now' : ℕ} (h : Party turn now coins said memory s) (same : now' % 2 = now % 2) (le : s ≤ t) :
    Party turn now' coins said memory t :=
  ⟨fun t mine => (h.speaks t (mine.trans same)).mono le, h.knows.mono le⟩

/-- The party may have further coins. -/
theorem comap (h : Party turn now coins said memory s) (e : Ω' → Ω) (coins' : Ω' → C') (more : Among (fun ω => coins (e ω)) coins') :
    Party turn now coins' (fun ω => said (e ω)) (fun ω => memory (e ω)) s :=
  ⟨fun t mine => (h.speaks t mine).rewire e (more.prod (.refl _)) (.refl _), h.knows.rewire e (more.prod (.refl _)) (.refl _)⟩

theorem remember {f : A → A'} (h : Party turn now coins said memory s) (hf : HasCirc f t) :
    Party turn now coins said (fun ω => f (memory ω)) (s + t) :=
  ⟨fun t mine => (h.speaks t mine).mono (by omega), h.knows.apply hf⟩

/-- One more message, at a turn `last` after all others. If it is this party's turn, it must be able to compute the message. -/
theorem append (h : Party turn now coins said memory s) {last : ℕ} (past : ∀ i, turn i < last) (new : Ω → N)
    (own : last % 2 = now % 2 → From (fun ω => (coins ω, said ω)) new s) :
    Party (M := M × N) (Sum.elim turn fun _ => last) now coins (fun ω => (said ω, new ω)) memory s := by
  refine ⟨fun t mine => ?_, h.knows.rewire id ((Among.refl _).prod (.fst fun ω => (said ω, new ω))) (.refl _)⟩
  by_cases same : last = t
  · subst same
    refine (own mine).rewire id ((Among.refl _).prod fun i => ⟨⟨⟨.inl i, past i⟩, ()⟩, fun _ => rfl⟩) ?_
    rintro ⟨⟨i | i, e⟩, _⟩
    exacts [absurd e (past i).ne, ⟨i, fun _ => rfl⟩]
  · refine (h.speaks t mine).rewire id ((Among.refl _).prod fun i => ⟨⟨⟨.inl i.1.1, i.1.2⟩, ()⟩, fun _ => rfl⟩) ?_
    rintro ⟨⟨i | i, e⟩, _⟩
    exacts [⟨⟨⟨i, e⟩, ()⟩, fun _ => rfl⟩, absurd e same]

/-- The same bits in another order, and `delay` turns later. -/
theorem recode (h : Party turn now coins said memory s) {turn' : Idx M' → ℕ} (delay : ℕ) (f : M → M') (e : Idx M → Idx M')
    (onto : e.Surjective) (same : ∀ i, turn' (e i) = turn i + delay ∧ ∀ m, bit (e i) (f m) = bit i m) :
    Party turn' (now + delay) coins (fun ω => f (said ω)) memory s := by
  refine ⟨fun t mine => ?_, h.knows.rewire id ((Among.refl _).prod fun i => ⟨e i, fun _ => ((same i).2 _).symm⟩) (.refl _)⟩
  rcases lt_or_ge t delay with early | late
  · refine (From.wires ?_).mono s.zero_le
    rintro ⟨⟨j, at_t⟩, _⟩
    obtain ⟨i, rfl⟩ := onto j
    have := (same i).1
    omega
  refine (h.speaks (t - delay) (by omega)).rewire id ((Among.refl _).prod ?_) ?_
  · rintro ⟨⟨i, before⟩, _⟩
    exact ⟨⟨⟨e i, by have := (same i).1; omega⟩, ()⟩, fun _ => ((same i).2 _).symm⟩
  · rintro ⟨⟨j, at_t⟩, _⟩
    obtain ⟨i, rfl⟩ := onto j
    exact ⟨⟨⟨i, by have := (same i).1; omega⟩, ()⟩, fun _ => (same i).2 _⟩

/-- Two conversations at once. -/
theorem prod {turn' : Idx M' → ℕ} {said' : Ω → M'} {memory' : Ω → A'} (h : Party turn now coins said memory s)
    (h' : Party turn' now coins said' memory' t) :
    Party (M := M × M') (Sum.elim turn turn') now coins (fun ω => (said ω, said' ω)) (fun ω => (memory ω, memory' ω)) (s + t) := by
  refine ⟨fun t mine => ?_, .pair (h.knows.rewire id ((Among.refl _).prod (.fst fun ω => (said ω, said' ω))) (.refl _))
    (h'.knows.rewire id ((Among.refl _).prod (.snd fun ω => (said ω, said' ω))) (.refl _))⟩
  refine (From.pair (known := fun ω => (coins ω, part (M := M × M') (Sum.elim turn turn' · < t) (said ω, said' ω)))
    ((h.speaks t mine).rewire id ((Among.refl _).prod ?_) (.refl _))
    ((h'.speaks t mine).rewire id ((Among.refl _).prod ?_) (.refl _))).rewire id (.refl _) ?_
  · exact fun i => ⟨⟨⟨.inl i.1.1, i.1.2⟩, ()⟩, fun _ => rfl⟩
  · exact fun i => ⟨⟨⟨.inr i.1.1, i.1.2⟩, ()⟩, fun _ => rfl⟩
  · rintro ⟨⟨i | i, e⟩, _⟩
    exacts [⟨.inl ⟨⟨i, e⟩, ()⟩, fun _ => rfl⟩, ⟨.inr ⟨⟨i, e⟩, ()⟩, fun _ => rfl⟩]

end Party

/-! ## Two parties -/

/-- After `now` turns, `μ` is the law of the messages, the memory of the party who speaks next, and the memory of the other, up to an error
of 2⁻²⁰⁰⁰ for each gate. Bit `i` of the messages was sent in turn number `turn i`. -/
structure Dialogue (turn : Idx M → ℕ) (now : ℕ) (μ : Law (M × A × B)) (s : ℕ) : Prop where
  past : ∀ i, turn i < now
  parties : ∃ (C D : Type) (_ : Bits C) (_ : Bits D) (a : Law C) (b : Law D) (play : C × D → M × A × B),
    Samples (fun _ : Unit => a) s ∧ Samples (fun _ : Unit => b) s ∧ Close (s / 2 ^ 2000) ((a.prod b).map play) μ ∧
    Party turn now Prod.fst (fun c => (play c).1) (fun c => (play c).2.1) s ∧
    Party turn (now + 1) Prod.snd (fun c => (play c).1) (fun c => (play c).2.2) s

theorem error_mono (le : s ≤ t) : (s / 2 ^ 2000 : ℝ) ≤ t / 2 ^ 2000 :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 le) (pow_nonneg zero_le_two _)

theorem error_add : (s / 2 ^ 2000 + t / 2 ^ 2000 : ℝ) = (s + t : ℕ) / 2 ^ 2000 := by rw [Nat.cast_add, add_div]

namespace Dialogue
variable {turn : Idx M → ℕ} {μ : Law (M × A × B)}

theorem mono {ν : Law (M × A × B)} (h : Dialogue turn now μ s) (le : s ≤ t) (same : ∀ φ, μ.ex φ = ν.ex φ) : Dialogue turn now ν t :=
  have ⟨C, D, _, _, a, b, play, ha, hb, close, first, second⟩ := h.parties
  ⟨h.past, C, D, _, _, a, b, play, ha.mono le, hb.mono le, Law.ext' same ▸ close.mono (error_mono le), first.mono rfl le, second.mono rfl le⟩

/-- Before the first message, each party draws its secrets. -/
theorem start (silence : M) (empty : IsEmpty (Idx M)) {a : Law A} {b : Law B} (ha : Samples (fun _ : Unit => a) s)
    (hb : Samples (fun _ : Unit => b) s) : Dialogue turn 0 ((a.prod b).map (silence, ·)) s := by
  have party {C : Type} [Bits C] (now) (coins : A × B → C) : Party turn now coins (fun _ => silence) coins s :=
    ⟨fun _ _ => From.mono (.wires fun i => empty.elim i.1.1) s.zero_le, (From.wires (.fst fun ω => (coins ω, silence))).mono s.zero_le⟩
  exact ⟨empty.elim, A, B, _, _, a, b, _, ha, hb, .of_eq rfl (div_nonneg s.cast_nonneg (pow_nonneg zero_le_two _)), party _ _, party _ _⟩

/-- A party may say nothing. -/
theorem pass (h : Dialogue turn now μ s) : Dialogue turn (now + 1) (μ.map fun x => (x.1, x.2.2, x.2.1)) s := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, first, second⟩ := h.parties
  refine ⟨fun i => (h.past i).trans now.lt_succ_self, D, C, _, _, b, a, fun c => ((play c.swap).1, (play c.swap).2.2, (play c.swap).2.1), hb, ha,
    ?_, second.comap Prod.swap _ (.refl _), (first.comap Prod.swap _ (.refl _)).mono (by omega) le_rfl⟩
  exact (congrArg (Close _ · _) (Law.ext' fun φ => Law.ex_comm a b _)).mp (close.map fun x => (x.1, x.2.2, x.2.1))

/-- **One message.** From the messages so far and its memory, the party draws the next message and its new memory. -/
theorem say (h : Dialogue turn now μ s) {K : M × A → Law (N × A')} (move : Samples K t) :
    Dialogue (M := M × N) (Sum.elim turn fun _ => now) (now + 1) (μ.bind fun x => (K (x.1, x.2.1)).map fun y => ((x.1, y.1), x.2.2, y.2))
      (s + t) := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, first, second⟩ := h.parties
  obtain ⟨r, few, f, circuit, near⟩ := move
  let old (c : D × C × (Fin r → Bool)) : C × D := (c.2.1, c.1)
  let new (c : D × C × (Fin r → Bool)) : N × A' := f (((play (old c)).1, (play (old c)).2.1), c.2.2)
  replace first := first.comap old Prod.snd (.fst Prod.snd)
  have computed : From (fun c => (c.2, (play (old c)).1)) new (s + t) :=
    have fresh : From (fun c => (c.2, (play (old c)).1)) (fun c => c.2.2) 0 := .wires fun j => ⟨.inl (.inr j), fun _ => rfl⟩
    ((((From.wires (.snd fun c => (c.2, (play (old c)).1))).pair first.knows).pair fresh).apply circuit).mono (by omega)
  have fair : Samples (fun _ : Unit => unif (Fin r → Bool)) t :=
    ((Samples.pi (Fintype.card_fin r).le fun _ => Samples.fair).mono (by omega)).congr fun _ => unif_pi _
  refine ⟨Sum.rec (fun i => (h.past i).trans now.lt_succ_self) fun _ => now.lt_succ_self, _, _, _, _, b, a.prod (unif (Fin r → Bool)),
    fun c => (((play (old c)).1, (new c).1), (play (old c)).2.2, (new c).2), hb.mono (by omega), ha.prod fair, ?_,
    ((second.comap old Prod.fst (.refl _)).mono rfl (by omega)).append h.past _ (by omega),
    Party.append ⟨(first.mono (by omega) (by omega)).speaks, computed.rewire id (.refl _) (.snd new)⟩ h.past _
      fun _ => computed.rewire id (.refl _) (.fst new)⟩
  rw [← error_add]
  refine (congrArg (Close _ · _) (Law.ext' fun φ => ?_)).mp
    (close.bind_bind fun x => (near (x.1, x.2.1)).map fun y => ((x.1, y.1), x.2.2, y.2))
  simp -implicitDefEqProofs only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law]
  exact Law.ex_comm a b _

/-- The same bits in another order, and `delay` turns later. -/
theorem recode (h : Dialogue turn now μ s) {turn' : Idx M' → ℕ} (delay : ℕ) (f : M → M') (e : Idx M → Idx M') (onto : e.Surjective)
    (same : ∀ i, turn' (e i) = turn i + delay ∧ ∀ m, bit (e i) (f m) = bit i m) :
    Dialogue turn' (now + delay) (μ.map fun x => (f x.1, x.2)) s := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, first, second⟩ := h.parties
  refine ⟨onto.forall.2 fun i => (same i).1.trans_lt (Nat.add_lt_add_right (h.past i) _), C, D, _, _, a, b,
    fun c => (f (play c).1, (play c).2), ha, hb, ?_, first.recode delay f e onto same,
    (second.recode delay f e onto same).mono (by omega) le_rfl⟩
  exact (congrArg (Close _ · _) (Law.map_map ..)).mp (close.map fun x => (f x.1, x.2))

/-- The parties may compute on their memories. -/
theorem remember (h : Dialogue turn now μ s) {f : A → A'} {g : B → B'} (hf : HasCirc f t) (hg : HasCirc g t) :
    Dialogue turn now (μ.map fun x => (x.1, f x.2.1, g x.2.2)) (s + t) := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, first, second⟩ := h.parties
  refine ⟨h.past, C, D, _, _, a, b, fun c => ((play c).1, f (play c).2.1, g (play c).2.2), ha.mono (by omega), hb.mono (by omega), ?_,
    first.remember hf, second.remember hg⟩
  exact (congrArg (Close _ · _) (Law.map_map ..)).mp ((close.map fun x => (x.1, f x.2.1, g x.2.2)).mono (error_mono (by omega)))

/-- Two independent conversations at once. -/
theorem prod {turn' : Idx M' → ℕ} {μ' : Law (M' × A' × B')} (h : Dialogue turn now μ s) (h' : Dialogue turn' now μ' t) :
    Dialogue (M := M × M') (Sum.elim turn turn') now
      ((μ.prod μ').map fun x => ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), x.1.2.2, x.2.2.2)) (s + t) := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, first, second⟩ := h.parties
  obtain ⟨C', D', _, _, a', b', play', ha', hb', close', first', second'⟩ := h'.parties
  let left (c : (C × C') × D × D') : C × D := (c.1.1, c.2.1)
  let right (c : (C × C') × D × D') : C' × D' := (c.1.2, c.2.2)
  let join (x : (M × A × B) × M' × A' × B') := ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), x.1.2.2, x.2.2.2)
  refine ⟨Sum.rec h.past h'.past, _, _, _, _, a.prod a', b.prod b', fun c => join (play (left c), play' (right c)), ha.prod ha', hb.prod hb', ?_,
    (first.comap left Prod.fst (.fst Prod.fst)).prod (first'.comap right Prod.fst (.snd Prod.fst)),
    (second.comap left Prod.snd (.fst Prod.snd)).prod (second'.comap right Prod.snd (.snd Prod.snd))⟩
  rw [← error_add]
  refine (congrArg (Close _ · _) (Law.ext' fun φ => ?_)).mp ((close.prod close').map join)
  simp -implicitDefEqProofs only [Law.ex_map, Law.ex_prod]
  exact Law.ex_congr a fun _ => Law.ex_comm b a' _

/-- One message for each of many runs. -/
theorem say_each {J : Type} [Finite J] {μ : Law ((J → M) × A × B)} (h : Dialogue (fun i : Idx (J → M) => turn i.2) now μ s)
    {K : (J → M) × A → Law ((J → N) × A')} (move : Samples K t) :
    Dialogue (fun i : Idx (J → M × N) => Sum.elim turn (fun _ => now) i.2) (now + 1)
      (μ.bind fun x => (K (x.1, x.2.1)).map fun y => (fun j => (x.1 j, y.1 j), x.2.2, y.2)) (s + t) := by
  refine ((h.say move).recode 0 (fun m j => (m.1 j, m.2 j))
    (Sum.elim (fun i : Idx (J → M) => Sigma.mk i.1 (.inl i.2)) fun i : Idx (J → N) => Sigma.mk i.1 (.inr i.2)) ?_ ?_).mono le_rfl fun _ => ?_
  · rintro ⟨j, i | i⟩
    exacts [⟨.inl ⟨j, i⟩, rfl⟩, ⟨.inr ⟨j, i⟩, rfl⟩]
  · rintro (_ | _) <;> exact ⟨rfl, fun _ => rfl⟩
  · simp -implicitDefEqProofs only [Law.ex_bind, Law.ex_map]

end Dialogue
end EKEX.Program
