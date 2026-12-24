import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.PublicKeys.Encryption.LengtheningKeysAndCiphertexts
import ThreeXors.PublicKeys.Encryption.RandomMemberOfFamily
import Foundations.PolyTime.Bits.Padding

/-! # Publishing a random string

This is Lemma 29.2(a) and (b) with running times. If a polynomial-time scheme depends on a random string, then key
generation can draw that string and publish it (`UCca.exists_draw`). The lengths of the scheme may depend on the string,
so they are first padded to a common bound (`UCca.exists_pad`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree}

/-- A polynomial-time scheme whose secret and public keys lie in any spaces can be padded so that all four kinds of
strings have `B` bits. -/
private theorem exists_pad_spaces {Ω PK : α → Type} [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))]
    [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Bits (PK a)] [∀ a, Coded (PK a)]
    [∀ a, Coded (Idx (PK a))] [∀ a, AddCommGroup (PK a)] [∀ a, LinearBits (PK a)] [∀ a, Finite (PK a)]
    {r c B : α → ℕ} {E : ∀ a, Cca.System (Ω a) (PK a) (V (r a)) F2 (V (c a))} (hΩ : PSpace e Ω) (hK : PSpace e PK)
    (hr : PTime e r) (hc : PTime e c) (key : PTime (ext e Ω) fun p => (E p.1).key p.2)
    (encrypt : PTime (ext e fun a => PK a × F2 × V (r a)) fun p => (E p.1).enc p.2.1 p.2.2.1 p.2.2.2)
    (decrypt : PTime (ext e fun a => Ω a × V (c a)) fun p => (E p.1).dec p.2.1 p.2.2) (hB : PTime e B)
    (le : ∀ a, len (Ω a) + len (PK a) + r a + c a ≤ B a) :
    ∃ E' : ∀ a, Cca.System (V (B a)) (V (B a)) (V (B a)) F2 (V (B a)), UCca e E' ∧ ∀ a,
      (∀ δ, (E a).Correct δ → (E' a).Correct δ) ∧
      ∀ S S' ε, (E a).Secure S ε → (S' + 1) * (2 * B a + 3) ≤ S → (E' a).Secure S' ε := by
  obtain ⟨_, cutΩ, -, secret, goodΩ⟩ := hΩ.exists_padding hB fun a => by have := le a; omega
  obtain ⟨padK, cutK, pad, cut, goodK⟩ := hK.exists_padding hB fun a => by have := le a; omega
  have text (a) : ∀ x, resize (B a) (c a) (resize (c a) (B a) x) = x := resize_resize (by have := le a; omega)
  have coins (a) : law (resize (B a) (r a)) = unif _ := law_of_surjective (resize _ _).toAddMonoidHom
    (Function.LeftInverse.surjective (resize_resize (by have := le a; omega)))
  refine ⟨fun a => (E a).pad (cutΩ a) (padK a) (cutK a) (resize _ _) (resize _ _) (resize _ _),
    ⟨hB, hB, hB, hB, ?_, ?_, ?_⟩, fun a => ⟨fun δ h => h.pad (goodΩ a).2.2.1 (goodK a).2.1 (text a), fun S S' ε h le =>
      h.pad (goodΩ a).2.2.1 (goodK a).2.1 (text a) (coins a) (goodK a).1 isProj_resize isProj_resize ?_⟩⟩
  · unfold Cca.System.pad
    ptime [pad, key, secret]
  · unfold Cca.System.pad
    ptime [PTime.resize_apply, encrypt, cut]
  · have refused : PTime e fun _ => (0 : F2 × F2) := .const _
    unfold Cca.System.pad
    ptime [PTime.resize_apply, decrypt, secret]
  · exact le_trans (Nat.mul_le_mul S'.le_succ (by simp)) le

/-- A polynomial-time scheme on strings can be padded to any common length `B`. This costs a factor `O(B)` in the size
of the adversary. -/
theorem UCca.exists_pad {ω k r c B : α → ℕ} {E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))}
    (h : UCca e E) (hB : PTime e B) (le : ∀ a, ω a + k a + r a + c a ≤ B a) :
    ∃ E' : ∀ a, Cca.System (V (B a)) (V (B a)) (V (B a)) F2 (V (B a)), UCca e E' ∧ ∀ a,
      (∀ δ, (E a).Correct δ → (E' a).Correct δ) ∧
      ∀ S S' ε, (E a).Secure S ε → (S' + 1) * (4 * B a + 4) ≤ S → (E' a).Secure S' ε :=
  let ⟨E', computed, good⟩ := exists_pad_spaces (.cube h.secret) (.cube h.key_len) h.coins h.text h.key h.enc h.dec hB
    fun a => by simpa using le a
  ⟨E', computed, fun a => ⟨(good a).1, fun S S' ε secure large =>
    (good a).2 S S' ε secure (le_trans (Nat.mul_le_mul_left _ (by omega)) large)⟩⟩

variable {D : α → Type} [∀ a, Bits (D a)] [∀ a, Coded (D a)] [∀ a, Coded (Idx (D a))] [∀ a, AddCommGroup (D a)]
  [∀ a, LinearBits (D a)] [∀ a, Finite (D a)]

/-- Polynomial-time schemes that are indexed by a string in `D` give one scheme, which draws and publishes the string.
The error and the advantage each grow by the fraction `η` of bad strings, and the size of the adversary shrinks by a
polynomial factor `Z`. -/
theorem UCca.exists_draw (hD : PSpace e D) {ω k r c : (Σ a, D a) → ℕ}
    {E : ∀ p, Cca.System (V (ω p)) (V (k p)) (V (r p)) F2 (V (c p))} (h : UCca (ext e D) E) :
    ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E' => ∀ (S S' : ℕ) (δ ε η : ℝ), 0 ≤ δ → 0 ≤ ε →
      ((unif (D a)).pr fun y => ¬((E ⟨a, y⟩).Correct δ ∧ (E ⟨a, y⟩).Secure S ε)) ≤ η → (S' + 1) * Z a ≤ S →
      E'.Correct (δ + η) ∧ E'.Secure S' (ε + η) := by
  -- First make the lengths independent of the string.
  obtain ⟨b, hb, le⟩ := (((h.secret.pbound.add h.key_len.pbound).add h.coins.pbound).add
    h.text.pbound).exists_forall_le hD.bounded
  obtain ⟨B, hB, le'⟩ := hb.exists_ptime
  obtain ⟨E₁, h₁, good₁⟩ := h.exists_pad (B := fun p => B p.1) hB.weaken fun p => (le p).trans (le' p.1)
  -- Then draw the string, and write the result on strings again.
  have hL := PTime.len hD.idx
  obtain ⟨E₂, h₂, good₂⟩ := exists_pad_spaces (B := fun a => 2 * len (D a) + 4 * B a)
    (E := fun a => Cca.System.draw fun y => E₁ ⟨a, y⟩) (hD.prod (.cube hB)) (hD.prod (.cube hB)) hB hB
    ((PTime.var (e := e)).fst.pair h₁.key⟪fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩⟫)
    (by exact h₁.enc⟪fun p => ⟨⟨p.1, p.2.1.1⟩, p.2.1.2, p.2.2⟩⟫)
    (by exact h₁.dec⟪fun p => ⟨⟨p.1, p.2.1.1⟩, p.2.1.2, p.2.2⟩⟫)
    (by ptime) fun a => by simp; omega
  -- The loss is that of the two paddings.
  refine ⟨fun a => (2 * (2 * len (D a) + 4 * B a) + 4) * (4 * B a + 4), PTime.pbound (by ptime), _, _, _, _, E₂, h₂,
    fun a S S' δ ε η hδ hε few large => ⟨(good₂ a).1 _ (Cca.System.draw_correct hδ (le_trans ?_ few)),
      (good₂ a).2 _ S' _ (Cca.System.draw_secure hε (le_trans ?_ few)) le_rfl⟩⟩
  · exact Law.pr_mono _ fun y bad good => bad ((good₁ ⟨a, y⟩).1 δ good.1)
  · refine Law.pr_mono _ fun y bad good => bad ((good₁ ⟨a, y⟩).2 S _ ε good.2 (le_trans ?_ large))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ _ (_ + 3)]; omega)

end Pke.IndependentFactors
