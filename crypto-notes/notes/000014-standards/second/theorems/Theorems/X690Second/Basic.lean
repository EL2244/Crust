import Theorems.X690Second.Types

/-! X.690: a distinguished encoding is a basic encoding, and the examples of the sender's options are basic only. -/
namespace Standards.X690Second.Mathematics

theorem octets_basic {r} {e : Encoding} {x} (h : e.Octets r x) : e.Octets .basic x := by
  obtain ⟨i, hi, ⟨l, d, -, e⟩ | ⟨-, h⟩⟩ := h
  · exact ⟨i, hi, .inl ⟨l, d, nofun, e⟩⟩
  · exact ⟨i, hi, .inr ⟨rfl, h⟩⟩

theorem pairs_imp {α β : Type} {R S : α → β → Prop} (h : ∀ {a b}, R a b → S a b) {a b} (p : Pairs R a b) :
    Pairs S a b := pairs_iff.2 ((pairs_iff.1 p).imp fun _ _ => h)

theorem series_basic {r es x} : Series r es x → Series .basic es x :=
  fun ⟨xs, h, e⟩ => ⟨xs, pairs_imp octets_basic h, e⟩

theorem segmented_basic {γ : Type} {r n k} {C D : List γ → Bytes → Prop} (h : ∀ {v c}, C v c → D v c) {v e}
    (s : Segmented r n k C v e) : Segmented .basic n k D v e := by
  induction s with
  | primitive c => exact .primitive (h c)
  | constructed l _ _ d s ih => exact .constructed l rfl ih d (series_basic s)

theorem bitString_basic {r v e} : BitString r v e → BitString .basic v e :=
  segmented_basic fun ⟨i, s, u, a, b, c, d, _⟩ => ⟨i, s, u, a, b, c, d, nofun⟩

theorem nested_basic {r e} (h : Nested r e) : Nested .basic e := by
  have typed {e} (h : Typed r e) : Typed .basic e := fun n t => by
    obtain ⟨a, b, c, d, e, f, g, i⟩ := h n t
    exact ⟨a, fun h => (b h).imp_right fun ⟨v, o, x, y, _⟩ => ⟨v, o, x, y, nofun⟩, c,
      fun h => (d h).imp fun _ => bitString_basic, e, f, g, fun h => (i h).imp fun _ => segmented_basic id⟩
  induction h with
  | primitive h => exact .primitive (typed h)
  | constructed es h s _ ih => exact .constructed es (typed h) (series_basic s) ih

mutual
theorem encodes_basic {r} : ∀ {α : Type} (T : Ty α) {v e}, T.Encodes r v e → T.Encodes .basic v e
  | _, .boolean, _, _, h => by
    obtain ⟨c, e, o, x, y, _⟩ := h; exact ⟨c, e, o, x, y, nofun⟩
  | _, .integer, _, _, h | _, .null, _, _, h | _, .objectIdentifier, _, _, h => h
  | _, .bitString, _, _, h => bitString_basic h
  | _, .namedBits, _, _, h => by
    obtain ⟨b, h, t, _⟩ := h; exact ⟨b, bitString_basic h, t, nofun⟩
  | _, .octetString, _, _, h => segmented_basic id h
  | _, .sequence C, _, _, h => by
    obtain ⟨c, es, e, h, s⟩ := h; exact ⟨c, es, e, components_basic C h, series_basic s⟩
  | _, .sequenceOf T, _, _, h => by
    obtain ⟨c, es, e, h, s⟩ := h; exact ⟨c, es, e, pairs_imp (encodes_basic T) h, series_basic s⟩
  | _, .set C, _, _, h => by
    obtain ⟨c, es, sent, e, h, p, s, _⟩ := h; exact ⟨c, es, sent, e, components_basic C h, p, series_basic s, nofun⟩
  | _, .setOf T, _, _, h => by
    obtain ⟨l, es, xs, e, v, h, s, _⟩ := h
    exact ⟨l, es, xs, e, v, pairs_imp (encodes_basic T) h, pairs_imp octets_basic s, nofun⟩
  | _, .choice T _, .inl _, _, h | _, .choice _ T, .inr _, _, h | _, .via T .., _, _, h => encodes_basic T h
  | _, .explicit _ T, _, _, h => by
    obtain ⟨c, b, e, h, o⟩ := h; exact ⟨c, b, e, encodes_basic T h, octets_basic o⟩
  | _, .implicit _ T, _, _, h => by
    obtain ⟨b, e, h⟩ := h; exact ⟨b, e, encodes_basic T h⟩
  | _, .any, _, _, h => by
    obtain ⟨e, h⟩ := h; exact ⟨e, nested_basic h⟩
  | _, .containing true _, _, _, h => by
    obtain ⟨i, x, h, o, s⟩ := h; exact ⟨i, x, h, o, segmented_basic id s⟩
  | _, .containing false T, _, _, h => by
    obtain ⟨i, x, h, o, s⟩ := h; exact ⟨i, x, encodes_basic T h, octets_basic o, segmented_basic id s⟩

theorem components_basic {r} : ∀ {α : Type} (C : Components α) {v es}, C.Encodes r v es → C.Encodes .basic v es
  | _, .nil, _, _, h => h
  | _, .required T C, ⟨a, _⟩, _, h => by
    obtain ⟨e, es, p, h, h'⟩ := h; exact ⟨e, es, p, encodes_basic T h, components_basic (C a) h'⟩
  | _, .optional _ C, (none, _), _, h => components_basic C h
  | _, .optional T C, (some _, _), _, h => by
    obtain ⟨e, es, p, h, h'⟩ := h; exact ⟨e, es, p, encodes_basic T h, components_basic C h'⟩
  | _, .default T _ C _, (_, _), _, h => h.imp (.imp_right (components_basic C))
    fun ⟨_, e, es, p, h, h'⟩ => ⟨nofun, e, es, p, encodes_basic T h, components_basic C h'⟩
end

/-- 10: the distinguished encoding is one of the basic encodings. -/
theorem represents_basic {α : Type} {T : Ty α} {r v x} : T.Represents r v x → T.Represents .basic v x :=
  fun ⟨e, h, o⟩ => ⟨e, encodes_basic T h, octets_basic o⟩

theorem definite {e : Encoding} {x} (h : e.octets = some x := by decide) : e.Octets .basic x :=
  octets_basic (octets_iff.2 h)

theorem indefinite {t c x} (h : x = identifier t .constructed ++ [0x80] ++ c ++ [0, 0] := by decide) :
    Encoding.Octets .basic ⟨t, .constructed, c⟩ x := ⟨_, identifier_iff.2 rfl, .inr ⟨rfl, rfl, h⟩⟩

/-- 8.1.3.5, note 2. -/
theorem example_length : Definite 201 [0x82, 0, 201] ∧ ¬Fewest 201 [0x82, 0, 201] :=
  ⟨.inr (longForm_iff.2 ⟨2, by decide⟩), fun h => absurd (h _ (length_iff.2 rfl).1) (by decide)⟩

/-- 8.6.4.2. -/
theorem example_bits :
    let v := (bitsMsb 0x0a3b5f291cd#44).toList
    let x := [0x23, 0x80, 0x03, 0x03, 0x00, 0x0a, 0x3b, 0x03, 0x05, 0x04, 0x5f, 0x29, 0x1c, 0xd0, 0, 0]
    Ty.bitString.Represents .basic v x ∧ ¬Ty.bitString.Represents .distinguished v x := by
  refine ⟨⟨⟨universal 3, .constructed, [0x03, 0x03, 0x00, 0x0a, 0x3b, 0x03, 0x05, 0x04, 0x5f, 0x29, 0x1c, 0xd0]⟩, ?_,
    indefinite⟩, by rw [represents_iff (T := .bitString) trivial]; decide +kernel⟩
  rw [show (bitsMsb 0x0a3b5f291cd#44).toList = (bitsMsb 0x0a3b#16).toList ++ ((bitsMsb 0x5f291cd#28).toList ++ []) by
    decide +kernel]
  refine Segmented.constructed (k := 8) [((bitsMsb 0x0a3b#16).toList, ⟨universal 3, .primitive, [0, 0x0a, 0x3b]⟩),
    ((bitsMsb 0x5f291cd#28).toList, ⟨universal 3, .primitive, [4, 0x5f, 0x29, 0x1c, 0xd0]⟩)] rfl ?_ (by simp)
    ⟨[_, _], ⟨definite rfl, definite rfl, trivial⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨bitString_basic (.primitive (bit_iff.2 (by decide +kernel))),
    bitString_basic (.primitive (bit_iff.2 (by decide +kernel)))⟩

/-- 8.23.5.4. -/
theorem example_string :
    let c := [0x04, 0x03, 0x4a, 0x6f, 0x6e, 0x04, 0x02, 0x65, 0x73]
    ∀ x ∈ [[0x3a, 0x09] ++ c, [0x3a, 0x80] ++ c ++ [0, 0]],
      (Ty.characterString 26).Represents .basic [0x4a, 0x6f, 0x6e, 0x65, 0x73] x := by
  intro c
  have : (Ty.characterString 26).Encodes .basic [0x4a, 0x6f, 0x6e, 0x65, 0x73] ⟨universal 26, .constructed, c⟩ :=
    ⟨⟨universal 4, .constructed, c⟩, rfl, .constructed [([0x4a, 0x6f, 0x6e], ⟨_, _, _⟩), ([0x65, 0x73], ⟨_, _, _⟩)] rfl
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨.primitive rfl, .primitive rfl⟩) (by simp) ⟨[_, _], ⟨definite rfl, definite rfl, trivial⟩, by decide⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨_, this, definite⟩, ⟨_, this, indefinite⟩⟩

end Standards.X690Second.Mathematics
