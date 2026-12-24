import ThreeXors.PublicKeys.Encryption.PublishingRandomString

/-! # Notions of security that survive packaging

Between the key encapsulation and the final scheme, only two things happen to an encryption scheme. Its coins, keys and
ciphertexts are padded to a common length, and a random string on which it depends is drawn with the key and published
(Lemma 29.2). A `Notion` is any notion of security that survives both. The files of this folder carry out the
construction for an arbitrary one. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Cca
open Pke.IndependentFactors Pke.Keys Unif

/-- A way to write the elements of X as strings of B bits. -/
structure Padding (X : Type) [Bits X] [Finite X] [Nonempty X] (B : ℕ) (pad : X → V B) (cut : V B → X) : Prop where
  /-- Padding needs no gates. -/
  isProj_pad : IsProj pad
  /-- Nor does removing it. -/
  isProj_cut : IsProj cut
  /-- Cutting undoes padding. -/
  cut_pad : ∀ x, cut (pad x) = x
  /-- Cutting a uniform string gives a uniform element. -/
  law_cut : law cut = unif X

/-- A notion of security for schemes that encrypt one bit. `Holds E s ε` says that attackers of size s have advantage at
most ε. -/
structure Notion : Type 1 where
  /-- The scheme meets the notion with the given size and advantage. -/
  Holds : ∀ {Ω PK R C : Type} [Finite Ω] [Nonempty Ω] [Bits PK] [Finite R] [Nonempty R] [Bits C] [DecidableEq C],
    System Ω PK R F2 C → ℕ → ℝ → Prop
  /-- The bound on the advantage may be increased. -/
  mono : ∀ {Ω PK R C : Type} [Finite Ω] [Nonempty Ω] [Bits PK] [Finite R] [Nonempty R] [Bits C] [DecidableEq C]
    {E : System Ω PK R F2 C} {s : ℕ} {ε ε' : ℝ}, Holds E s ε → ε ≤ ε' → Holds E s ε'
  /-- Padding to B bits costs a factor O(B) in the size of the attacker. -/
  pad : ∀ {Ω PK R C : Type} [Finite Ω] [Nonempty Ω] [Bits PK] [Finite PK] [Nonempty PK] [Finite R] [Nonempty R] [Bits C]
    [Finite C] [Nonempty C] [DecidableEq C] {E : System Ω PK R F2 C} {B s s' : ℕ} {ε : ℝ} {cutΩ : V B → Ω}
    {padK : PK → V B} {cutK : V B → PK} {cutR : V B → R} {padC : C → V B} {cutC : V B → C},
    law cutΩ = unif Ω → Padding PK B padK cutK → law cutR = unif R → Padding C B padC cutC →
    Holds E s ε → s' * (2 * B + 3) ≤ s → Holds (E.pad cutΩ padK cutK cutR padC cutC) s' ε
  /-- Publishing a random string adds the fraction of bad strings to the advantage. -/
  draw : ∀ {D Ω PK R C : Type} [Bits D] [Finite D] [Nonempty D] [Finite Ω] [Nonempty Ω] [Bits PK] [Finite R]
    [Nonempty R] [Bits C] [DecidableEq C] {E : D → System Ω PK R F2 C} {s : ℕ} {ε η : ℝ},
    0 ≤ ε → ((unif D).pr fun y => ¬Holds (E y) s ε) ≤ η → Holds (System.draw E) s (ε + η)

variable {α : Type} {e : α → Unif.Tree}

/-- A space of at most B bits has a padding to B bits that is applied and removed in polynomial time. -/
theorem exists_padding {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] [∀ a, Finite (X a)] {B : α → ℕ} (h : PSpace e X) (hB : PTime e B)
    (le : ∀ a, len (X a) ≤ B a) :
    ∃ (pad : ∀ a, X a → V (B a)) (cut : ∀ a, V (B a) → X a), (PTime (ext e X) fun p => pad p.1 p.2) ∧
      (PTime (ext e fun a => V (B a)) fun p => cut p.1 p.2) ∧ ∀ a, Padding (X a) (B a) (pad a) (cut a) :=
  let ⟨pad, cut, hpad, hcut, inverse⟩ := h.idx.exists_padding hB le
  ⟨fun a => pad a, fun a => cut a, (hpad.pull _ ptree_ext).eval (h.read.pull _ ptree_ext) (by ptime) .var,
    (hcut.pull _ ptree_ext).eval (by ptime) (h.pull _ ptree_ext) .var,
    fun a => ⟨hpad.isProj a, hcut.isProj a, inverse a,
      law_of_surjective (cut a) (Function.LeftInverse.surjective (inverse a))⟩⟩

namespace Notion
variable (P : Notion)

/-- A polynomial-time scheme on any spaces can be written on strings of one length B. -/
theorem exists_on_strings {Ω PK R C : α → Type} [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))]
    [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Bits (PK a)] [∀ a, Coded (PK a)]
    [∀ a, Coded (Idx (PK a))] [∀ a, AddCommGroup (PK a)] [∀ a, LinearBits (PK a)] [∀ a, Finite (PK a)] [∀ a, Bits (R a)]
    [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)] [∀ a, Finite (R a)]
    [∀ a, Bits (C a)] [∀ a, Coded (C a)] [∀ a, Coded (Idx (C a))] [∀ a, AddCommGroup (C a)] [∀ a, LinearBits (C a)]
    [∀ a, Finite (C a)] [∀ a, DecidableEq (C a)] {B : α → ℕ} {E : ∀ a, System (Ω a) (PK a) (R a) F2 (C a)}
    (hΩ : PSpace e Ω) (hK : PSpace e PK) (hR : PSpace e R) (hC : PSpace e C)
    (key : PTime (ext e Ω) fun p => (E p.1).key p.2)
    (encrypt : PTime (ext e fun a => PK a × F2 × R a) fun p => (E p.1).enc p.2.1 p.2.2.1 p.2.2.2)
    (decrypt : PTime (ext e fun a => Ω a × C a) fun p => (E p.1).dec p.2.1 p.2.2) (hB : PTime e B)
    (le : ∀ a, len (Ω a) + len (PK a) + len (R a) + len (C a) ≤ B a) :
    ∃ E' : ∀ a, System (V (B a)) (V (B a)) (V (B a)) F2 (V (B a)), UCca e E' ∧ ∀ a,
      (∀ δ, (E a).Correct δ → (E' a).Correct δ) ∧
      ∀ S S' ε, P.Holds (E a) S ε → (S' + 1) * (2 * B a + 3) ≤ S → P.Holds (E' a) S' ε := by
  obtain ⟨_, cutΩ, -, secret, goodΩ⟩ := exists_padding hΩ hB fun a => by have := le a; omega
  obtain ⟨padK, cutK, padKey, cutKey, goodK⟩ := exists_padding hK hB fun a => by have := le a; omega
  obtain ⟨_, cutR, -, coins, goodR⟩ := exists_padding hR hB fun a => by have := le a; omega
  obtain ⟨padC, cutC, padText, cutText, goodC⟩ := exists_padding hC hB fun a => by have := le a; omega
  refine ⟨fun a => (E a).pad (cutΩ a) (padK a) (cutK a) (cutR a) (padC a) (cutC a),
    ⟨hB, hB, hB, hB, ?_, ?_, ?_⟩,
    fun a => ⟨fun δ h => h.pad (goodΩ a).law_cut (goodK a).cut_pad (goodC a).cut_pad, fun S S' ε h large =>
      P.pad (goodΩ a).law_cut (goodK a) (goodR a).law_cut (goodC a) h
        ((Nat.mul_le_mul_right _ S'.le_succ).trans large)⟩⟩
  · unfold System.pad
    ptime [padKey, key, secret]
  · unfold System.pad
    ptime [padText, encrypt, cutKey, coins]
  · have refused : PTime e fun _ => (0 : F2 × F2) := .const _
    unfold System.pad
    ptime [padText, cutText, decrypt, secret]

/-- The same for a scheme that is already on strings. -/
theorem exists_pad {ω k r c B : α → ℕ} {E : ∀ a, System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))}
    (h : UCca e E) (hB : PTime e B) (le : ∀ a, ω a + k a + r a + c a ≤ B a) :
    ∃ E' : ∀ a, System (V (B a)) (V (B a)) (V (B a)) F2 (V (B a)), UCca e E' ∧ ∀ a,
      (∀ δ, (E a).Correct δ → (E' a).Correct δ) ∧
      ∀ S S' ε, P.Holds (E a) S ε → (S' + 1) * (4 * B a + 4) ≤ S → P.Holds (E' a) S' ε :=
  let ⟨E', computed, good⟩ := P.exists_on_strings (.cube h.secret) (.cube h.key_len) (.cube h.coins) (.cube h.text)
    h.key h.enc h.dec hB fun a => by simpa using le a
  ⟨E', computed, fun a => ⟨(good a).1, fun S S' ε secure large =>
    (good a).2 S S' ε secure (le_trans (Nat.mul_le_mul_left _ (by omega)) large)⟩⟩

/-- A string on which the scheme depends is drawn with the key and published. The error and the advantage each grow by
the fraction of bad strings. -/
theorem exists_draw {D : α → Type} [∀ a, Bits (D a)] [∀ a, Coded (D a)] [∀ a, Coded (Idx (D a))]
    [∀ a, AddCommGroup (D a)] [∀ a, LinearBits (D a)] [∀ a, Finite (D a)] (hD : PSpace e D) {ω k r c : (Σ a, D a) → ℕ}
    {E : ∀ p, System (V (ω p)) (V (k p)) (V (r p)) F2 (V (c p))} (h : UCca (ext e D) E) :
    ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E' => ∀ (S S' : ℕ) (δ ε η : ℝ), 0 ≤ δ → 0 ≤ ε →
      ((unif (D a)).pr fun y => ¬((E ⟨a, y⟩).Correct δ ∧ P.Holds (E ⟨a, y⟩) S ε)) ≤ η → (S' + 1) * Z a ≤ S →
      E'.Correct (δ + η) ∧ P.Holds E' S' (ε + η) := by
  -- First make the lengths independent of the string.
  obtain ⟨b, hb, le⟩ := (((h.secret.pbound.add h.key_len.pbound).add h.coins.pbound).add
    h.text.pbound).exists_forall_le hD.bounded
  obtain ⟨B, hB, le'⟩ := hb.exists_ptime
  obtain ⟨E₁, h₁, good₁⟩ := P.exists_pad h (B := fun p => B p.1) hB.weaken fun p => (le p).trans (le' p.1)
  -- Then draw the string, and write the result on strings again.
  have hL := PTime.len hD.idx
  obtain ⟨E₂, h₂, good₂⟩ := P.exists_on_strings (B := fun a => 2 * len (D a) + 4 * B a)
    (E := fun a => System.draw fun y => E₁ ⟨a, y⟩) (hD.prod (.cube hB)) (hD.prod (.cube hB)) (.cube hB) (.cube hB)
    ((PTime.var (e := e)).fst.pair h₁.key⟪fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩⟫)
    (by exact h₁.enc⟪fun p => ⟨⟨p.1, p.2.1.1⟩, p.2.1.2, p.2.2⟩⟫)
    (by exact h₁.dec⟪fun p => ⟨⟨p.1, p.2.1.1⟩, p.2.1.2, p.2.2⟩⟫)
    (by ptime) fun a => by simp; omega
  refine ⟨fun a => (2 * (2 * len (D a) + 4 * B a) + 4) * (4 * B a + 4), PTime.pbound (by ptime), _, _, _, _, E₂, h₂,
    fun a S S' δ ε η hδ hε few large => ⟨(good₂ a).1 _ (System.draw_correct hδ (le_trans ?_ few)),
      (good₂ a).2 _ S' _ (P.draw hε (le_trans ?_ few)) le_rfl⟩⟩
  · exact Law.pr_mono _ fun y bad good => bad ((good₁ ⟨a, y⟩).1 δ good.1)
  · refine Law.pr_mono _ fun y bad good => bad ((good₁ ⟨a, y⟩).2 S _ ε good.2 (le_trans ?_ large))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ _ (_ + 3)]; omega)

/-- A scheme for the indices that pass an efficient test extends to all indices. -/
theorem exists_extend {Q : α → Prop} (hQ : PDec e Q) {ω k r c : {a // Q a} → ℕ}
    {E : ∀ a, System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))} (h : UCca (sub e Q) E) :
    ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E' => ∀ pass : Q a, (∀ δ, (E ⟨a, pass⟩).Correct δ → E'.Correct δ) ∧
      ∀ S S' ε, P.Holds (E ⟨a, pass⟩) S ε → (S' + 1) * Z a ≤ S → P.Holds E' S' ε := by
  classical
  -- Pad the lengths to a polynomial B that is defined for all indices.
  obtain ⟨i, hi⟩ := (((h.secret.addNat h.key_len).addNat h.coins).addNat h.text).pbound
  obtain ⟨B, hB, le⟩ := (((PBound.size (e := e)).add (.const 1)).pow i).exists_ptime
  obtain ⟨E', hE', same⟩ := P.exists_pad h (hB.pull _ ptree_sub) fun a => (hi a).trans (le a.1)
  -- If the index fails the test, then all three maps output zero.
  refine ⟨fun a => 4 * B a + 4, by ptime, B, B, B, B,
    fun a => ⟨fun x => if pass : Q a then (E' ⟨a, pass⟩).key x else 0,
      fun pk m x => if pass : Q a then (E' ⟨a, pass⟩).enc pk m x else 0,
      fun x y => if pass : Q a then (E' ⟨a, pass⟩).dec x y else 0⟩,
    ⟨hB, hB, hB, hB, .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime)⟩,
    fun a pass => by simpa only [pass, dite_true] using same ⟨a, pass⟩⟩
  · exact hE'.key.pull (fun p : {p : Σ a, V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact hE'.enc.pull (fun p : {p : Σ a, V (B a) × F2 × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact hE'.dec.pull (fun p : {p : Σ a, V (B a) × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self

end Notion
end Pke.Cca
