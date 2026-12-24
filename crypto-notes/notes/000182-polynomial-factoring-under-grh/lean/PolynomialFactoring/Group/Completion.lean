import PolynomialFactoring.Group.Translations
import PolynomialFactoring.Group.HiddenGroup

/-!
# Completing a group chunk to a group (Section 12.4)

As in Weil's theorem on birational group laws, the group consists of the words of two letters, two words being equal
if they act alike on a generic element.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

namespace GroupChunk

variable {Ω T B : Type} [Fintype Ω] [Coding Ω T] [Coding Ω B] {M : Coloring Ω} (P : M.GroupChunk T) {b : B} {ξ : T}
  {p q r : T × T}

/-- The action of a word of two letters. -/
def act (p : T × T) (ξ : T) : T := P.mul p.1 (P.mul p.2 ξ)

/-- The two words agree at a generic element. -/
def Equivalent (p q : T × T) : Prop := ∃ ξ, M.rk ξ (p, q) = 1 ∧ P.act p ξ = P.act q ξ

/-- The words `pq` and `r` agree at a generic element. -/
def Composite (p q r : T × T) : Prop := ∃ ξ, M.rk ξ (p, q, r) = 1 ∧ P.act p (P.act q ξ) = P.act r ξ

variable [M.Short 800 T] [M.Short 700 B]

@[invariant] theorem invariantMap_act : M.InvariantMap () fun x : (T × T) × T => P.act x.1 x.2 := by
  unfold act
  invariant

variable {P}

theorem IsTranslation.word {f : T → T} (hf : P.IsTranslation b f) (p : T × T) (hp : M.Determines b p := by determined) :
    P.IsTranslation b fun ξ => P.act p (f ξ) := (hf.cons p.2).cons p.1

/-- Words can be compared at any generic element. -/
theorem equivalent_iff (generic : M.rk ξ b = 1) (p q : T × T) (h : M.Determines b (p, q) := by determined) :
    P.Equivalent p q ↔ P.act p ξ = P.act q ξ :=
  have id := P.isTranslation_id (p, q)
  (id.word p).agree_iff (id.word q) generic h

theorem composite_iff (generic : M.rk ξ b = 1) (p q r : T × T) (h : M.Determines b (p, q, r) := by determined) :
    P.Composite p q r ↔ P.act p (P.act q ξ) = P.act r ξ :=
  have id := P.isTranslation_id (p, q, r)
  ((id.word q).word p).agree_iff (id.word r) generic h

variable (P)

/-- A word takes a generic element to a generic element. -/
theorem rk_act (generic : M.rk ξ b = 1) (p : T × T) (h : M.Determines b p := by determined) :
    M.rk (P.act p ξ) b = 1 := by ranks [((P.isTranslation_id b).word p).det generic]

/-- A word of four letters is equivalent to a word of two. -/
theorem exists_composite (p q : T × T) : ∃ r, P.Composite p q r := by
  obtain ⟨ξ, generic⟩ := P.exists_generic (p, q)
  obtain ⟨ξ', further⟩ := P.exists_generic ((p, q), ξ)
  exact ⟨_, (composite_iff further p q (P.act p (P.act q ξ), P.inv ξ)).2
    ((((P.isTranslation_id (p, q)).word q).word p).eq_word generic further)⟩

/-- Equivalence of words. -/
@[instance_reducible] def words : Setoid (T × T) where
  r := P.Equivalent
  iseqv.refl p := let ⟨ξ, generic⟩ := P.exists_generic (p, p); ⟨ξ, generic, rfl⟩
  iseqv.symm {p q} := fun ⟨_, generic, e⟩ => (equivalent_iff generic q p).2 e.symm
  iseqv.trans {p q r} := by
    obtain ⟨ξ, generic⟩ := P.exists_generic (p, q, r)
    rw [equivalent_iff generic p q, equivalent_iff generic q r, equivalent_iff generic p r]
    exact Eq.trans

/-- Words of two letters, up to equivalence. -/
def Completion : Type := Quotient P.words

/-- The element that a word stands for. -/
def word (p : T × T) : P.Completion := Quotient.mk _ p

theorem word_surjective : P.word.Surjective := Quotient.mk_surjective

theorem word_eq_word : P.word p = P.word q ↔ P.Equivalent p q := Quotient.eq

/-- Some word for an element. -/
def spell (g : P.Completion) : T × T := Quotient.out g

theorem word_spell (g : P.Completion) : P.word (P.spell g) = g := Quotient.out_eq g

instance : Mul P.Completion := ⟨fun g h => P.word (P.exists_composite (P.spell g) (P.spell h)).choose⟩

instance : One P.Completion := ⟨P.word (P.inv P.nonempty.some, P.nonempty.some)⟩

instance : Inv P.Completion := ⟨fun g => P.word (P.inv (P.spell g).2, P.inv (P.spell g).1)⟩

/-- The product is the concatenation of any words for the factors. -/
theorem word_mul_word : P.word p * P.word q = P.word r ↔ P.Composite p q r := by
  obtain ⟨p', q', r', hp, hq, h, e⟩ : ∃ p' q' r', P.Equivalent p' p ∧ P.Equivalent q' q ∧ P.Composite p' q' r' ∧
      P.word p * P.word q = P.word r' :=
    ⟨_, _, _, P.word_eq_word.1 (P.word_spell _), P.word_eq_word.1 (P.word_spell _), Exists.choose_spec _, rfl⟩
  obtain ⟨ξ, generic⟩ := P.exists_generic (p, q, r, p', q', r')
  rw [e, word_eq_word, equivalent_iff generic r' r, composite_iff generic p q r, ← (composite_iff generic p' q' r').1 h,
    (equivalent_iff generic q' q).1 hq, (equivalent_iff (P.rk_act generic q) p' p).1 hp]

/-! Each law of a group is checked at an element that is generic over all the words in it. -/

theorem completion_mul_assoc (g h k : P.Completion) : g * h * k = g * (h * k) := by
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩, r, rfl⟩ := P.word_surjective g, P.word_surjective h, P.word_surjective k
  obtain ⟨pq, hpq⟩ := P.exists_composite p q
  obtain ⟨qr, hqr⟩ := P.exists_composite q r
  obtain ⟨v, hv⟩ := P.exists_composite p qr
  obtain ⟨ξ, generic⟩ := P.exists_generic (p, q, r, pq, qr, v)
  rw [P.word_mul_word.2 hpq, P.word_mul_word.2 hqr, P.word_mul_word.2 hv, word_mul_word, composite_iff generic pq r v]
  calc P.act pq (P.act r ξ) = P.act p (P.act q (P.act r ξ)) := ((composite_iff (P.rk_act generic r) p q pq).1 hpq).symm
    _ = P.act p (P.act qr ξ) := by rw [(composite_iff generic q r qr).1 hqr]
    _ = P.act v ξ := (composite_iff generic p qr v).1 hv

theorem completion_one_mul (g : P.Completion) : 1 * g = g := by
  obtain ⟨p, rfl⟩ := P.word_surjective g
  refine P.word_mul_word.2 ?_
  generalize P.nonempty.some = a
  obtain ⟨ξ, generic⟩ := P.exists_generic (a, p)
  rw [composite_iff generic (P.inv a, a) p p]
  exact P.inv_mul_cancel (((P.isTranslation_id (a, p)).word p).independent generic a)

theorem completion_inv_mul_cancel (g : P.Completion) : g⁻¹ * g = 1 := by
  refine (congrArg (g⁻¹ * ·) (P.word_spell g)).symm.trans (P.word_mul_word.2 ?_)
  generalize P.nonempty.some = a, P.spell g = p
  obtain ⟨ξ, generic⟩ := P.exists_generic (a, p)
  have id := P.isTranslation_id (a, p)
  rw [composite_iff generic (P.inv p.2, P.inv p.1) p (P.inv a, a)]
  simp only [act, P.inv_mul_cancel ((id.cons p.2).independent generic p.1),
    P.inv_mul_cancel (id.independent generic p.2), P.inv_mul_cancel (id.independent generic a)]

instance : Group P.Completion := .ofLeftAxioms P.completion_mul_assoc P.completion_one_mul P.completion_inv_mul_cancel

/-- The words with one last letter are all different. -/
theorem word_left_injective {a a' c : T} (e : P.word (a, c) = P.word (a', c)) : a = a' := by
  obtain ⟨ξ, generic⟩ := P.exists_generic (a, a', c)
  have last := (P.isTranslation_id (a, a', c)).cons c
  rw [← P.mul_inv_cancel (last.independent generic a), ← P.mul_inv_cancel (last.independent generic a')]
  exact congrArg (P.mul · _) ((equivalent_iff generic (a, c) (a', c)).1 (P.word_eq_word.1 e))

/-- The completion is an invariant group of rank one. -/
theorem hidesGroup_completion : ∃ _ : Coding Ω P.Completion, M.HidesGroup P.Completion := by
  obtain ⟨coding, short, map⟩ := exists_coding_of_surjective (M := M) 700 P.word_surjective
    (by simp only [word_eq_word, Equivalent]; invariant)
  have law (g h k : P.Completion) :
      g * h = k ↔ ∃ p q r, P.word p = g ∧ P.word q = h ∧ P.word r = k ∧ P.Composite p q r := by
    simp only [← word_mul_word]
    exact ⟨fun e => ⟨_, _, _, P.word_spell _, P.word_spell _, P.word_spell _, by simpa only [word_spell] using e⟩,
      fun ⟨_, _, _, hp, hq, hr, e⟩ => by rw [← hp, ← hq, ← hr, e]⟩
  -- The rank is at most one, as an element is known from its value at one generic element,
  have le_one (p : T × T) : M.rank (P.word p) ≤ 1 := by
    obtain ⟨ξ, generic⟩ := P.exists_generic p
    obtain ⟨ξ', further⟩ := P.exists_generic (p, ξ)
    have known : M.Determines (P.act p ξ, ξ) (P.word p) := by
      rw [P.word_eq_word.2 ((equivalent_iff further p (P.act p ξ, P.inv ξ)).2
        (((P.isTranslation_id p).word p).eq_word generic further))]
      determined
    ranks only [generic, P.rank_eq ξ, P.rank_eq (P.act p ξ), (P.word p, ξ), (P.act p ξ, ξ)]
  -- and it is one for a word whose first letter is generic over the last.
  obtain ⟨c⟩ := P.nonempty
  obtain ⟨a, free⟩ := P.exists_generic c
  have := M.determines_the_only (fun x => P.word (a, c) = P.word (x, c)) (P.word (a, c), c) a rfl
    fun _ => P.word_left_injective
  exact ⟨coding, ⟨by simp only [law, Composite]; invariant⟩, P.word_surjective.forall.2 le_one,
    P.word (a, c), by ranks [le_one (a, c)]⟩

end GroupChunk

end PolynomialFactoring.Coloring
