import SumsOfProducts.Views.Constructions

/-!
# Cutting one axis (Lemma 11.7)

An old player's symbol `a` on an axis is represented by a unit vector. This vector is cut into pieces in `n` ways, and
the pieces are indexed by words `η`. A collector has `n` words and a small space, which must contain those pieces of the
`p`-th cutting whose words are far from its `p`-th word. The cutting may depend on the collector's class, but the number
of classes must not grow with `n`.

The construction is that of coded caching. The symbol is written as a string, and one entry of the class is a sum of one
term for each of several places `p`. For each of these places, the other places' terms depend only on the fraction
`1 / h` of the string that is *cached* at that place, the paper's `J_p`. The vectors `part` and `piece` are the paper's
`g` and `ζ`.
-/

noncomputable section

namespace SumsOfProducts.Views

open Module Finset Submodule

/-- The objects of Lemma 11.7, for the alphabet `A` and words with the positions `J`. -/
structure Cutting (A J : Type) [DecidableEq A] [Fintype J] [DecidableEq J] (n q h : ℕ) : Type 1 where
  Class : Type
  [finiteClasses : Fintype Class]
  /-- The class into which the symbol puts a collector with the given words. -/
  classOf : A → (Fin n → J → Fin q) → Class
  /-- The space of a collector. -/
  space : (Fin n → J → Fin q) → View A
  piece : A → Class → Fin n → (J → Option (Fin q)) → A → 𝔽₂
  sum_piece : ∀ a θ p, ∑ η, piece a θ p η = Pi.single a 1
  piece_mem : ∀ a c p η, h * #{j | η j = some (c p j)} ≤ Fintype.card J → piece a (classOf a c) p η ∈ space c

attribute [instance] Cutting.finiteClasses

/-- Vectors that depend on their index only through `key` span a space of dimension at most the number of keys. -/
theorem finrank_span_le_of_key {A B X : Type} [Fintype B] [Fintype X] (f : A → X → 𝔽₂) (key : A → B)
    (h : f.FactorsThrough key) : finrank 𝔽₂ (span 𝔽₂ (Set.range f)) ≤ Fintype.card B := by
  obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff f).1 h
  exact (finrank_mono (span_mono (Set.range_comp_subset_range key g))).trans (finrank_range_le_card g)

/-- The positions of a word. -/
abbrev Position (n h v : ℕ) := (Fin n → Fin h) × Fin v

namespace Caching

variable {n q h v : ℕ} {Y : Type}

/-- Change the `p`-th coordinate of a position. -/
def move (d : Position n h v) (p : Fin n) (t : Fin h) : Position n h v := (Function.update d.1 p t, d.2)

@[simp] theorem move_self (d : Position n h v) (p : Fin n) (t : Fin h) : (move d p t).1 p = t := by simp [move]

@[simp] theorem move_back (d : Position n h v) (p : Fin n) (t : Fin h) : move (move d p t) p (d.1 p) = d := by
  simp [move]

variable [NeZero h]

/-- A position is cached at the place `p` if its `p`-th coordinate is zero. This is the fraction `1 / h` of them. -/
theorem card_cached (p : Fin n) : h * #{d : Position n h v | d.1 p = 0} ≤ Fintype.card (Position n h v) := by
  have := Fintype.card_le_of_injective (fun x : Fin h × {d : Position n h v // d.1 p = 0} => move x.2.1 p x.1) <| by
    rintro ⟨t, d, hd⟩ ⟨t', d', hd'⟩ (e : move d p t = move d' p t')
    obtain rfl : t = t' := by rw [← move_self d p t, e, move_self]
    obtain rfl : d = d' := by rw [← move_back d p t, e, hd, ← hd', move_back]
    rfl
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at this

/-- A class has one vector for each position, value of a coordinate, and letter. -/
abbrev Class (n q h v : ℕ) (Y : Type) := Position n h v → Fin h → Fin q → Y → 𝔽₂

variable [DecidableEq Y]

/-- What the place `p` wants at the position `d`: the entry of the symbol, filed under the letter of its word. -/
def wanted (a : Position n h v → Y) (c : Fin n → Position n h v → Fin q) (p : Fin n) (d : Position n h v) (o : Fin q) :
    Y → 𝔽₂ :=
  if c p d = o then Pi.single (a d) 1 else 0

/-- An entry of the class adds up what several places want. -/
def classOf (a : Position n h v → Y) (c : Fin n → Position n h v → Fin q) : Class n q h v Y :=
  fun d t o => ∑ p with d.1 p = 0, wanted a c p (move d p t) o

/-- The part of the unit vector at the position `d` that is filed under the letter `o`. -/
def filed (θ : Class n q h v Y) (p : Fin n) (d : Position n h v) (o : Fin q) : Y → 𝔽₂ :=
  if d.1 p = 0 then 0 else θ (move d p 0) (d.1 p) o

/-- The parts of the unit vector at the position `d`. The blank gets whatever the letters leave. -/
def part (a : Position n h v → Y) (θ : Class n q h v Y) (p : Fin n) (d : Position n h v) : Option (Fin q) → Y → 𝔽₂
  | some o => filed θ p d o
  | none => Pi.single (a d) 1 - ∑ o, filed θ p d o

/-- A piece is the tensor product of one part for each position. -/
def piece (a : Position n h v → Y) (θ : Class n q h v Y) (p : Fin n) (η : Position n h v → Option (Fin q)) :
    (Position n h v → Y) → 𝔽₂ :=
  fun x => ∏ d, part a θ p d (η d) (x d)

theorem sum_piece (a x : Position n h v → Y) (θ : Class n q h v Y) (p : Fin n) :
    ∑ η, piece a θ p η x = if x = a then 1 else 0 := by
  rw [← TensorFamily.prod_single_apply]
  refine (Fintype.prod_sum fun d o => part a θ p d o (x d)).symm.trans (prod_congr rfl fun d _ => ?_)
  simp [Fintype.sum_option, part]

/-- For the collector's own class, a piece depends on the symbol only at the cached positions and at those where `η`
agrees with the collector's word. -/
theorem piece_congr {a a' : Position n h v → Y} (c : Fin n → Position n h v → Fin q) (p : Fin n)
    (η : Position n h v → Option (Fin q)) (same : ∀ d, d.1 p = 0 ∨ η d = some (c p d) → a d = a' d) :
    piece a (classOf a c) p η = piece a' (classOf a' c) p η := by
  suffices ∀ d, part a (classOf a c) p d (η d) = part a' (classOf a' c) p d (η d) from
    funext fun x => prod_congr rfl fun d _ => by rw [this]
  intro d
  by_cases cached : d.1 p = 0
  · cases η d <;> simp [part, filed, cached, same d (.inl cached)]
  let others (a : Position n h v → Y) (o : Fin q) :=
    ∑ p' ∈ ({p' | (move d p 0).1 p' = 0} : Finset (Fin n)).erase p, wanted a c p' (move (move d p 0) p' (d.1 p)) o
  have split (a o) : filed (classOf a c) p d o = wanted a c p d o + others a o := by
    rw [filed, ite_eq_right cached, classOf, ← add_sum_erase _ _ (a := p) (by simp), move_back]
  have others_cached (o) : others a o = others a' o := sum_congr rfl fun p' hp' => by
    rw [wanted, wanted, same _ (.inl (by simp [move, Function.update_of_ne (ne_of_mem_erase hp').symm]))]
  cases letter : η d with
  | none => simp [part, split, others_cached, sum_add_distrib, wanted]
  | some o =>
    simp only [part, split, others_cached, wanted]
    split_ifs with agree
    · rw [same d (.inr (agree ▸ letter))]
    · rfl

/-- A collector's space is spanned by the pieces that it has to contain. -/
def space (Y : Type) [DecidableEq Y] (c : Fin n → Position n h v → Fin q) : View (Position n h v → Y) :=
  ⨆ k : {k : Fin n × (Position n h v → Option (Fin q)) //
      h * #{d | k.2 d = some (c k.1 d)} ≤ Fintype.card (Position n h v)},
    span 𝔽₂ (Set.range fun a => piece a (classOf a c) k.1.1 k.1.2)

theorem finrank_space [Fintype Y] (hY : Fintype.card Y = (q + 1) ^ h) (c : Fin n → Position n h v → Fin q) :
    finrank 𝔽₂ (space Y c) ≤ n * (q + 1) ^ (3 * Fintype.card (Position n h v)) := by
  refine (finrank_iSup_le _).trans
    ((sum_le_card_nsmul _ _ ((q + 1) ^ (2 * Fintype.card (Position n h v))) ?_).trans ?_)
  · rintro ⟨⟨p, η⟩, far⟩ -
    let T : Finset (Position n h v) := {d | d.1 p = 0 ∨ η d = some (c p d)}
    have few : h * #T ≤ 2 * Fintype.card (Position n h v) := by
      unfold T
      grw [filter_or, card_union_le, mul_add, two_mul]
      exact Nat.add_le_add (card_cached p) far
    refine (finrank_span_le_of_key _ (fun (a : Position n h v → Y) (d : T) => a d) fun a a' same =>
      piece_congr c p η fun d hd => congrFun same ⟨d, by simpa [T] using hd⟩).trans ?_
    rw [Fintype.card_fun, hY, ← pow_mul, Fintype.card_coe]
    exact Nat.pow_le_pow_right q.succ_pos few
  · refine (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
    ring

end Caching

/-- Lemma 11.7. For words of length `β`, the number of classes does not depend on `n`, and a collector's space is
smaller than the alphabet by a large power. -/
theorem exists_cutting {A : Type} [Fintype A] [DecidableEq A] {n q h v β : ℕ} (hh : 0 < h)
    (hβ : Fintype.card (Position n h v) = β) (hA : Fintype.card A ≤ (q + 1) ^ (h * β)) :
    ∃ C : Cutting A (Position n h v) n q h, Fintype.card C.Class = (2 ^ (h * β)) ^ (q * (q + 1) ^ h) ∧
      ∀ c, finrank 𝔽₂ (C.space c) ≤ n * (q + 1) ^ (3 * β) := by
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨string⟩ : Nonempty (A ↪ (Position n h v → Fin ((q + 1) ^ h))) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fun, hβ, Fintype.card_fin, ← pow_mul])
  have classes : Fintype.card (Caching.Class n q h v (Fin ((q + 1) ^ h))) = (2 ^ (h * β)) ^ (q * (q + 1) ^ h) := by
    simp only [Caching.Class, Fintype.card_fun, hβ, Fintype.card_fin, ZMod.card, ← pow_mul]
    exact congrArg _ (by ring)
  refine ⟨{
    Class := Caching.Class n q h v (Fin ((q + 1) ^ h))
    classOf := fun a => Caching.classOf (string a)
    space := fun c => (Caching.space _ c).map (LinearMap.funLeft 𝔽₂ 𝔽₂ string)
    piece := fun a θ p η => Caching.piece (string a) θ p η ∘ string
    sum_piece := fun a θ p => funext fun x => ?_
    piece_mem := fun a c p η far => ⟨_, mem_iSup_of_mem ⟨(p, η), far⟩ (subset_span ⟨string a, rfl⟩), rfl⟩ },
    classes, fun c => (finrank_map_le _ _).trans (hβ ▸ Caching.finrank_space (Fintype.card_fin _) c)⟩
  simp only [Finset.sum_apply, Function.comp_apply, Caching.sum_piece, string.injective.eq_iff, Pi.single_apply]

end SumsOfProducts.Views
