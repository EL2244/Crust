import TwoRelators.Groups.Conjugation

/-!
# The long word (Section 3)

The relation `(tⁿ)^ℓ = tⁿ⁺¹` lays out a row of letters `tₖ`, any stretch of which has a common power. An element that can be
written both to the left and to the right of a letter therefore commutes with that letter. In the long word `W`, each
commutator `X` stands at both ends. At one end this principle gives `Xⁿ = 1` and at the other `Xⁿ⁺¹ = 1`, so the layers of
`W` come off one by one.
-/

namespace TwoRelators

open Subgroup

variable {G H : Type} [Group G] [Group H] {n : ℕ} {t ℓ x y : G} {i j k : ℤ}

/-! ## The row of letters -/

/-- The Baumslag–Solitar relation (3.1). -/
def BaumslagSolitar (n : ℕ) (t ℓ : G) : Prop := (t ^ n) ^ᶜ ℓ = t ^ (n + 1)

/-- The letter `tₖ`. -/
def letter (t ℓ : G) (k : ℤ) : G := t ^ᶜ (ℓ ^ k)

/-- The words in `tᵢ, …, tₖ`. -/
def stretch (t ℓ : G) (i k : ℤ) : Subgroup G := closure (letter t ℓ '' Set.Icc i k)

/-- The common power `z` of `tᵢ, …, tₖ`, from (3.2). -/
def commonPower (n : ℕ) (t ℓ : G) (i k : ℤ) : G := letter t ℓ i ^ (n + 1) ^ (k - i).toNat

theorem letter_conj (i k : ℤ) : letter t ℓ i ^ᶜ (ℓ ^ k) = letter t ℓ (i + k) := by simp [letter, conj_conj, zpow_add]

theorem stretch_mono {i' k' : ℤ} (h : x ∈ stretch t ℓ i k) (hi : i' ≤ i := by omega) (hk : k ≤ k' := by omega) :
    x ∈ stretch t ℓ i' k' :=
  closure_mono (Set.image_mono (Set.Icc_subset_Icc hi hk)) h

/-- A word in `a = t₁` and `b = t₀`, shifted by `k`, is a word in `tₖ` and `tₖ₊₁`. -/
theorem conj_mem_stretch (h : x ∈ closure {t ^ᶜ ℓ, t}) (k : ℤ) : x ^ᶜ (ℓ ^ k) ∈ stretch t ℓ k (k + 1) := by
  refine (closure_le ((stretch t ℓ k (k + 1)).comap (conjHom (ℓ ^ k)))).2 ?_ h
  rintro _ (rfl | rfl)
  · exact subset_closure ⟨1 + k, ⟨by omega, by omega⟩, by simp [letter, conj_conj, zpow_add, -map_conj]⟩
  · exact subset_closure ⟨k, ⟨by omega, by omega⟩, rfl⟩

/-- Powers of `n` and of `n + 1` are coprime. -/
theorem commute_of_powers {d e : ℕ} (h : Commute x (y ^ n ^ d)) (h' : Commute x (y ^ (n + 1) ^ e)) : Commute x y := by
  obtain ⟨p, q, bezout⟩ : IsCoprime ((n : ℤ) ^ d) ((n + 1) ^ e) := IsCoprime.pow ⟨-1, 1, by ring⟩
  have := (h.zpow_right p).mul_right (h'.zpow_right q)
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul', ← zpow_mul', ← zpow_add] at this
  push_cast at this
  rwa [bezout, zpow_one] at this

namespace BaumslagSolitar

variable (bs : BaumslagSolitar n t ℓ)
include bs

theorem map (φ : G →* H) : BaumslagSolitar n (φ t) (φ ℓ) := by simpa [BaumslagSolitar] using congrArg φ bs

theorem eq_one_of_commute (h : Commute t ℓ) : t = 1 := by
  rw [BaumslagSolitar, conj_eq_self.2 (h.pow_left n), pow_succ] at bs
  simpa using bs.symm

theorem neighbors (k : ℤ) : letter t ℓ k ^ (n + 1) = letter t ℓ (k + 1) ^ n := by
  rw [letter, letter, ← pow_conj, ← pow_conj, ← bs, conj_conj, add_comm k, zpow_add, zpow_one]

theorem letter_pow (i : ℤ) : ∀ d : ℕ, letter t ℓ i ^ (n + 1) ^ d = letter t ℓ (i + d) ^ n ^ d
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ, pow_mul, letter_pow i d, ← pow_mul, pow_mul', bs.neighbors, ← pow_mul, ← pow_succ', Nat.cast_succ,
      add_assoc]

/-- The common power of a stretch is a power of each of its letters. -/
theorem commonPower_eq (hi : i ≤ j) (hk : j ≤ k) :
    commonPower n t ℓ i k = (letter t ℓ j ^ n ^ (j - i).toNat) ^ (n + 1) ^ (k - j).toNat := by
  rw [commonPower, show (k - i).toNat = (j - i).toNat + (k - j).toNat by omega, pow_add, pow_mul, bs.letter_pow,
    show i + (j - i).toNat = j by omega]

theorem commute_commonPower (h : x ∈ stretch t ℓ i k) : Commute x (commonPower n t ℓ i k) := by
  refine commute_of_mem_closure ?_ h
  rintro _ ⟨j, hj, rfl⟩
  rw [bs.commonPower_eq hj.1 hj.2]
  exact (Commute.self_pow _ _).pow_right _

/-- A word in the letters that commutes with `ℓ` can be shifted to either side of any letter, so it commutes with it. -/
theorem commute_letter_of_commute (hik : i ≤ k) (hx : x ∈ stretch t ℓ i k) (hℓ : Commute x ℓ) (j : ℤ) :
    Commute x (letter t ℓ j) := by
  have shift {i : ℤ} {e : ℕ} (h : Commute x (letter t ℓ i ^ e)) : Commute x (letter t ℓ j ^ e) := by
    rwa [← commute_conj (ℓ ^ (j - i)), conj_eq_self.2 (hℓ.zpow_right _), pow_conj, letter_conj, add_sub_cancel] at h
  have h := bs.commute_commonPower hx
  exact commute_of_powers (n := n) (d := (k - i).toNat)
    (shift (i := k) (by simpa [bs.commonPower_eq hik le_rfl] using h)) (shift h)

/-- **The principle of Section 2.** Let `x` be a word in the letters up to `tⱼ`, and `y` a word in the letters from `tⱼ`
onward. If `x y = 1`, or merely if `x y` commutes with all letters, then `x` and `y` commute with `tⱼ`. -/
theorem commute_letter (hij : i ≤ j) (hx : x ∈ stretch t ℓ i j) (hy : y ∈ stretch t ℓ j k)
    (h : ∀ m, Commute (x * y) (letter t ℓ m)) : Commute x (letter t ℓ j) ∧ Commute y (letter t ℓ j) := by
  have left : Commute y (commonPower n t ℓ i j) := by
    simpa using (bs.commute_commonPower hx).inv_left.mul_left ((h i).pow_right _)
  have : Commute y (letter t ℓ j) :=
    commute_of_powers (d := (j - i).toNat) (by simpa [bs.commonPower_eq hij le_rfl] using left) (bs.commute_commonPower hy)
  exact ⟨by simpa using (h j).mul_left this.inv_left, this⟩

/-- `aⁿ = bⁿ⁺¹` is central in `⟨a, b⟩`. -/
theorem commute_pow_succ (h : x ∈ closure {t ^ᶜ ℓ, t}) : Commute x (t ^ (n + 1)) := by
  simpa [commonPower, letter] using bs.commute_commonPower (conj_mem_stretch h 0)

theorem commute_pow (h : x ∈ closure {t ^ᶜ ℓ, t}) : Commute x ((t ^ᶜ ℓ) ^ n) := by
  rw [← pow_conj, bs]
  exact bs.commute_pow_succ h

end BaumslagSolitar

/-! ## The layers -/

/-- The commutator `X = [A^g, B^h]` of (3.3). There `A` is a power of `a`, and `B` is a power of `b`. -/
def layer (A B g h : G) : G := comm (A ^ᶜ g) (B ^ᶜ h)

/-- The word `W` of (3.4), with the middle `W₀`. The list holds the pairs `(gₖ, hₖ)`, outermost first. -/
def longWord (ℓ A B W₀ : G) : List (G × G) → G
  | [] => W₀
  | (g, h) :: L =>
    layer A B g h ^ᶜ g⁻¹ ^ᶜ (ℓ ^ (L.length + 1))⁻¹ * longWord ℓ A B W₀ L * layer A B g h ^ᶜ h⁻¹ ^ᶜ (ℓ ^ (L.length + 1))

variable {A B W₀ g h : G} {L : List (G × G)}

theorem map_longWord (φ : G →* H) (L : List (G × G)) :
    φ (longWord ℓ A B W₀ L) = longWord (φ ℓ) (φ A) (φ B) (φ W₀) (L.map (Prod.map φ φ)) := by
  induction L <;> simp [longWord, layer, *]

/-- Without its layers, the long word is its middle. -/
theorem longWord_eq_middle (hL : ∀ p ∈ L, layer A B p.1 p.2 = 1) : longWord ℓ A B W₀ L = W₀ := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [longWord, hL p List.mem_cons_self, ih (List.forall_mem_cons.1 hL).2]

theorem layer_mem {a b : G} (hA : A ∈ zpowers a) (hB : B ∈ zpowers b) (hg : g ∈ closure {a, b})
    (hh : h ∈ closure {a, b}) : layer A B g h ∈ closure {a, b} :=
  comm_mem (conj_mem (zpowers_le.2 (subset_closure (by simp)) hA) hg)
    (conj_mem (zpowers_le.2 (subset_closure (by simp)) hB) hh)

section
variable (hA : A ∈ zpowers (t ^ᶜ ℓ)) (hB : B ∈ zpowers t)
include hA hB

/-- With `m` layers, the long word is a word in `t₋ₘ, …, tₘ₊₁`. -/
theorem longWord_mem (hW₀ : W₀ ∈ closure {t ^ᶜ ℓ, t})
    (hL : ∀ p ∈ L, p.1 ∈ closure {t ^ᶜ ℓ, t} ∧ p.2 ∈ closure {t ^ᶜ ℓ, t}) :
    longWord ℓ A B W₀ L ∈ stretch t ℓ (-L.length) (L.length + 1) := by
  induction L with
  | nil => simpa [longWord] using conj_mem_stretch hW₀ 0
  | cons p L ih =>
    obtain ⟨⟨hg, hh⟩, hL⟩ := List.forall_mem_cons.1 hL
    have hX := layer_mem hA hB hg hh
    rw [longWord, ← zpow_natCast, ← zpow_neg, List.length_cons]
    exact mul_mem (mul_mem (stretch_mono (conj_mem_stretch (conj_mem hX (inv_mem hg)) _)) (stretch_mono (ih hL)))
      (stretch_mono (conj_mem_stretch (conj_mem hX (inv_mem hh)) _))

/-- A layer that commutes with both of its entries has order dividing `n` and `n + 1`, so it is trivial. -/
theorem BaumslagSolitar.layer_eq_one (bs : BaumslagSolitar n t ℓ) (hg : g ∈ closure {t ^ᶜ ℓ, t})
    (hh : h ∈ closure {t ^ᶜ ℓ, t}) (left : Commute (layer A B g h ^ᶜ g⁻¹) (t ^ᶜ ℓ))
    (right : Commute (layer A B g h ^ᶜ h⁻¹) t) : layer A B g h = 1 := by
  have memA : A ^ᶜ g ∈ closure {t ^ᶜ ℓ, t} := conj_mem (zpowers_le.2 (subset_closure (by simp)) hA) hg
  have memB : B ^ᶜ h ∈ closure {t ^ᶜ ℓ, t} := conj_mem (zpowers_le.2 (subset_closure (by simp)) hB) hh
  have central {a A g y : G} {e : ℕ} (hA : A ∈ zpowers a) (hg : Commute g (a ^ e)) (hy : Commute y (a ^ e)) :
      Commute y ((A ^ᶜ g) ^ e) := by
    obtain ⟨u, rfl⟩ := mem_zpowers_iff.1 hA
    rw [← pow_conj, ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, conj_eq_self.2 (hg.zpow_right u).symm]
    exact hy.zpow_right u
  have entry {a A g X : G} (hA : A ∈ zpowers a) (h : Commute (X ^ᶜ g⁻¹) a) : Commute X (A ^ᶜ g) := by
    obtain ⟨u, rfl⟩ := mem_zpowers_iff.1 hA
    simpa only [conj_inv_conj] using (commute_conj g).2 (h.zpow_right u)
  have order_n : layer A B g h ^ n = 1 := (comm_pow_left (entry hA left) n).trans <|
    comm_eq_one.2 (central hA (bs.commute_pow hg) (bs.commute_pow memB)).symm
  have order_succ : layer A B g h ^ (n + 1) = 1 := (comm_pow_right (entry hB right) (n + 1)).trans <|
    comm_eq_one.2 (central hB (bs.commute_pow_succ hh) (bs.commute_pow_succ memA))
  rwa [pow_succ, order_n, one_mul] at order_succ

/-- **Lemma 3.1: one word does the work of many relations.** If `W` commutes with `ℓ`, all of its layers are trivial. -/
theorem BaumslagSolitar.layers_vanish (bs : BaumslagSolitar n t ℓ) (hW₀ : W₀ ∈ closure {t ^ᶜ ℓ, t})
    (hL : ∀ p ∈ L, p.1 ∈ closure {t ^ᶜ ℓ, t} ∧ p.2 ∈ closure {t ^ᶜ ℓ, t})
    (hW : Commute (longWord ℓ A B W₀ L) ℓ) : ∀ p ∈ L, layer A B p.1 p.2 = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨g, h⟩ := p
    have all := bs.commute_letter_of_commute (by omega) (longWord_mem hA hB hW₀ hL) hW
    obtain ⟨⟨hg, hh⟩, hL⟩ := List.forall_mem_cons.1 hL
    -- The three factors of `W` lie side by side in the row.
    have hX : layer A B g h ∈ _ := layer_mem hA hB hg hh
    have first := conj_mem_stretch (conj_mem hX (inv_mem hg)) (-(L.length + 1 : ℕ))
    have inner := longWord_mem hA hB hW₀ hL
    have last := conj_mem_stretch (conj_mem hX (inv_mem hh)) (L.length + 1 : ℕ)
    rw [longWord, ← zpow_natCast, ← zpow_neg] at all
    -- So each end commutes with the letter that it shares with the rest.
    have right := (bs.commute_letter (i := -(L.length + 1 : ℕ)) (by omega)
      (mul_mem (stretch_mono first) (stretch_mono inner)) last all).2
    rw [mul_assoc] at all
    have left := (bs.commute_letter (k := L.length + 2) (by omega)
      first (mul_mem (stretch_mono inner) (stretch_mono last)) all).1
    rw [add_comm _ (1 : ℤ), ← letter_conj, commute_conj, letter, zpow_one] at left
    have outermost : layer A B g h = 1 := bs.layer_eq_one hA hB hg hh left ((commute_conj _).1 right)
    exact List.forall_mem_cons.2 ⟨outermost, ih hL (by simpa [longWord, outermost] using hW)⟩

end

end TwoRelators
