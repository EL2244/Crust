import Hiding.Proofs.OweBack
/-! Rows are few; Tame. -/
set_option linter.deprecated false
namespace ByteValidator
open ShortListsModel Classical in
theorem rows' {V : Validator} (f : Few V) (al : ∀ c fl r g bs R, V.run c fl r g bs = some R → R.Brief) {T N} (P : Play V 0) (ω : Tape T) (τ : Fin N → Tape T) :
    P.Wide' ω τ ∨ {a | P.Row' ω τ a}.encard ≤ 2 ^ 61 ∧ {s | Spelled 0 (P.Row' ω τ) s}.encard ≤ 2 ^ 61 := or_iff_not_imp_left.2 fun n => by
  suffices h : _ from ⟨h, (spelled_few (by decide) n fun _ => .inr).trans h⟩
  refine of_mem fun _ ⟨x, R, _, _, _, _, _, _, e, _⟩ => (Set.encard_le_encard ?_).trans ((list_few (n := (8 : ℕ) * 2 ^ 17) (fun o : Octet => lt_few (P := fun g a => ∃ j : Fin T, ∃ m k C,
    (o.pts.head? = some (P.pt ω j) ∧ P.G ω j (P.pt ω j) = none) ∧ o.Msg (P.Known ω) g 1 m ∧ o.Msg (P.Known ω) g 6 k ∧ let S := P.cover' ω τ j (P.reads' ω τ j)
    (∀ p ∈ S, o.Col (P.Seen' ω τ) g p (C p)) ∧ Rows V {p ∈ S | V.keep x.files o m k p (C p)} C a) (fun g => of_mem fun _ ⟨j, m, k, C, h, h2, h7, c, _⟩ => ?_) 8) R.octets).trans
    ((mul_le_mul_left (Nat.cast_le.2 (al _ _ _ _ _ R e.2).2.1) _).trans_eq (by norm_num)))
  · rintro a ⟨_, _, o, j, g, m, k, C, e', ⟨⟨_, _, e'', i⟩, -⟩, h, y, z, c, w⟩
    obtain ⟨rfl, rfl⟩ := ends_one e e'
    obtain ⟨rfl, rfl⟩ := ends_one e e''
    refine ⟨o, i, g % 8, Nat.mod_lt _ (by decide), j, m, k, C, ⟨h, by_contra fun n => ?_⟩, ?_⟩
    · have : P.reads' ω τ j = 0 := Nat.sInf_eq_zero.2 (.inl (.inl fun p h => (n h.2.1).elim))
      obtain ⟨_, -, _, ⟨_, _, _, -, -, -, l, -⟩, -⟩ := w
      obtain ⟨p, m⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt l)
      obtain ⟨k, l, -⟩ := ((@Finset.mem_filter _ _ (_) _ _).1 m).2.1
      omega
    · simp only [Octet.Msg, Octet.Col, Octet.Under, down3]; exact ⟨y, z, c, w⟩
  refine (Set.encard_le_encard ?_).trans (f.2 {p ∈ P.cover' ω τ j (P.reads' ω τ j) | V.keep x.files o m k p (C p)} C)
  rintro a ⟨j', _, _, C', h', k2, k7, c', r⟩
  have e := Option.some.inj (h.1.symm.trans h'.1)
  obtain rfl : j = j' := le_antisymm (not_lt.1 fun l => asked l (e ▸ h.2)) (not_lt.1 fun l => asked l (e ▸ h'.2))
  have s : ∀ s, P.Known ω s → _ := fun s k => (.inl ⟨ω, .inl rfl, k⟩ : P.Seen' ω τ s ∨ Spelled 0 (P.Row' ω τ) s)
  obtain rfl := under_one n s s h2 k2
  obtain rfl := under_one n s s h7 k7
  have e : ∀ p ∈ P.cover' ω τ j (P.reads' ω τ j), C' p = C p := fun p i => under_one n (fun _ => .inl) (fun _ => .inl) (c' p i) (c p i)
  have := rows_congr (U' := C) (fun p i => e p i.1) r
  rwa [show {p ∈ P.cover' ω τ j (P.reads' ω τ j) | V.keep x.files o m k p (C' p) = true} = {p ∈ _ | V.keep x.files o m k p (C p) = true} from
    Set.ext fun p => and_congr_right fun i => by rw [e p i]] at this
/-- **Tame**, given its second clause. -/
theorem tame_of {Y} (B : Prover (plainZ Y).Files) (h : B.lax = fun c x => laxU c (Raws.of x)) (o : B.owed = fun b c x => oweU b c (Raws.of x))
    (t : B.room = fun c x => roomU c (Raws.of x)) (d : ∀ fl J y i s t, (∀ z ∈ J, z.1.Fits) → (B.pack fl J y i).Deep 64 ∧ (∀ z ∈ J, (B.check fl {z.1 with stub := t} s).Deep 64) ∧
    ∀ ty m : Wd 32, (B.wire fl ty m i s y).Deep 64 ∧ ∀ w, (B.chap fl ty m i s w).Deep 64) : Tame B := by
  refine ⟨fun _ _ => rows' (V := B.V) (.same (V' := theU) rfl rfl rfl rfl fewU) fun c x r g bs R e => ?_, d, fun b c x r g g' bs z u e _ m => ?_⟩
  · obtain ⟨_, R, -, rfl, -, -, n, -⟩ := lax_in (show laxU c (Raws.of x) r g bs = _ from (congrArg (· c x r g bs) h).symm.trans e)
    simpa only [Report.Brief, Report.wider, List.length_map] using n
  · rw [t] at m
    rw [h, o]
    cases b
    exacts [owe_back (full := false) e m, owe_back (full := true) e m]
end ByteValidator
#print axioms ByteValidator.tame_of
