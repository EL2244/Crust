import QuantumLubyRackoff.Feistel.Triples
import QuantumLubyRackoff.FiveRounds.Good

/-! # The triples of a rigid database can be read back (Section 11.1)

An encryption with the hidden word b leaves the three values f₂(a) = r + b, f₃(b) = a + c and f₄(c) = d + b. The middle one
points to its two partners, and in a rigid database there is only one way to follow all these pointers. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Finset
variable {G : Type}

/-- The points at which the inner function `i` is defined. -/
def domain [Fintype G] (D : Triple G) (i : InnerRound) : Finset G := {w | (D (i, w)).isSome}

theorem mem_domain [Fintype G] {D : Triple G} {i : InnerRound} {w : G} : w ∈ domain D i ↔ ∃ v, D (i, w) = some v := by
  simp [domain, Option.isSome_iff_exists]

theorem notMem_domain [Fintype G] {D : Triple G} {i : InnerRound} {w : G} : w ∉ domain D i ↔ D (i, w) = none := by simp [domain]

variable [AddCommGroup G] {k : Key G} {I I' : Finset (Entry G)} {b b' : Entry G → G} {D D' : Triple G} {e : Entry G}

/-- The inputs of the three inner functions in the encryption `e` with the hidden word `b`. -/
def input (k : Key G) (e : Entry G) (b : G) : InnerRound → G
  | side s => word k s e
  | middle => b

/-- Their outputs. -/
def output (k : Key G) (e : Entry G) (b : G) : InnerRound → G
  | side s => half s e + b
  | middle => word k false e + word k true e

theorem word_add_output [Module (ZMod 2) G] (k : Key G) (s : Bool) (e : Entry G) (b : G) :
    word k s e + output k e b middle = word k (!s) e := by
  cases s
  exacts [cancel_xor_left _ _, (add_comm _ _).trans (cancel_xor_right _ _)]

/-- `I` is rigid, the hidden words `b e` are distinct, and `D` is the triple [I, b] of (11.2). -/
structure IsTriple (k : Key G) (I : Finset (Entry G)) (b : Entry G → G) (D : Triple G) : Prop where
  rigid : IsRigid k I
  distinct : Set.InjOn b I
  cells : ∀ i w v, D (i, w) = some v ↔ ∃ e ∈ I, input k e (b e) i = w ∧ output k e (b e) i = v

namespace IsTriple

theorem apply (h : IsTriple k I b D) (he : e ∈ I) (i : InnerRound) : D (i, input k e (b e) i) = some (output k e (b e) i) :=
  (h.cells _ _ _).2 ⟨e, he, rfl, rfl⟩

theorem apply_side (h : IsTriple k I b D) (he : e ∈ I) (s : Bool) : D (side s, word k s e) = some (half s e + b e) :=
  h.apply he (side s)

theorem apply_middle (h : IsTriple k I b D) (he : e ∈ I) : D (middle, b e) = some (output k e (b e) middle) :=
  h.apply he middle

theorem injOn (h : IsTriple k I b D) : ∀ i, Set.InjOn (fun e => input k e (b e) i) I
  | side s => h.rigid.injOn s
  | middle => h.distinct

/-- The network finds in the triple the answers that the database records. -/
theorem lookup [Module (ZMod 2) G] (h : IsTriple k I b D) (he : e ∈ I) (s : Bool) :
    lookupInner D (s, word k s e, half s e) = some (word k (!s) e, half (!s) e) := by
  simp only [lookupInner, h.apply_side he, h.apply_middle he, word_add_output, Option.bind_some, cancel_xor_left,
    Option.map_some]
  rw [add_comm, cancel_xor_right]

variable [Fintype G] [DecidableEq G]

theorem domain_eq (h : IsTriple k I b D) (i : InnerRound) : domain D i = I.image fun e => input k e (b e) i := by
  ext w
  rw [mem_domain, mem_image]
  exact ⟨fun ⟨v, hv⟩ => ((h.cells i w v).1 hv).imp fun _ he => ⟨he.1, he.2.1⟩, fun ⟨e, he, same⟩ => ⟨_, same ▸ h.apply he i⟩⟩

/-- The three databases have the same size. -/
theorem card_domain (h : IsTriple k I b D) (i : InnerRound) : #(domain D i) = #I := by
  rw [h.domain_eq, card_image_iff.2 (h.injOn i)]

/-- The XOR of the outputs of f₃ is the XOR of the inputs of f₂ and f₄. -/
theorem sum_middle (h : IsTriple k I b D) :
    ∑ w, (D (middle, w)).getD 0 = ∑ a ∈ domain D (side false), a + ∑ c ∈ domain D (side true), c := by
  rw [← sum_subset (subset_univ (domain D middle)) fun w _ out => by rw [notMem_domain.1 out, Option.getD_none]]
  simp only [h.domain_eq, sum_image (h.injOn _), ← sum_add_distrib]
  exact sum_congr rfl fun e he => by rw [h.apply he]; rfl

/-- **Lemma 11.2.** The middle database and the domains of the other two determine which a and c go with each b. -/
theorem same_words (h : IsTriple k I b D) (h' : IsTriple k I' b' D') (sides : ∀ s, domain D' (side s) = domain D (side s))
    (links : ∀ w, D' (middle, w) = D (middle, w)) (he : e ∈ I) : ∃ e' ∈ I', b' e' = b e ∧ ∀ s, word k s e' = word k s e := by
  -- Pair the entries of the two databases by their hidden words.
  choose! partner mem hidden link using fun e (he : e ∈ I) => (h'.cells middle _ _).1 ((links _).trans (h.apply_middle he))
  have onto : I.image partner = I' := (image_subset_iff.2 mem).antisymm fun e' he' => by
    obtain ⟨e, he, same, -⟩ := (h.cells middle _ _).1 ((links _).symm.trans (h'.apply_middle he'))
    exact mem_image.2 ⟨e, he, h'.distinct (mem e he) he' ((hidden e he).trans same)⟩
  have words (s : Bool) : I.image (word k s ∘ partner) = I.image (word k s) := by
    rw [← image_image, onto]
    exact (h'.domain_eq (side s)).symm.trans ((sides s).trans (h.domain_eq (side s)))
  exact ⟨partner e, mem e he, hidden e he, Bool.forall_bool.2 (Rigid.eq_of_links h.rigid (words false) (words true) link he)⟩

/-- **Lemma 11.2.** The outputs of f₂ and f₄ then give r and d, so a triple has only one reading. -/
theorem subset (h : IsTriple k I b D) (h' : IsTriple k I' b' D) : I ⊆ I' := fun e he => by
  obtain ⟨e', he', hidden, words⟩ := h.same_words h' (fun _ => rfl) (fun _ => rfl) he
  have blocks (s : Bool) : pick s e' = pick s e := by
    have outputs := h'.apply_side he' s
    rw [words, hidden, h.apply_side he] at outputs
    exact mix_injective k s (Prod.ext (words s) (add_right_cancel (Option.some.inj outputs)).symm)
  exact Prod.ext (blocks false) (blocks true) ▸ he'

end IsTriple
end QuantumLubyRackoff.Five
