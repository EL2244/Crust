import NoisyXor.Generator.OneStep
import Shared.Cryptography.Spaces

/-! # Feeding the output back (Section 2.3, and the first half of Lemma 6.4)

The words of one application are the seed of the next. After `t` applications an output is computed by a tree of dice.
Unless one of them errs, it is a function of the words at the leaves and the predicates at the inner nodes. We treat both
kinds of data alike: each is the result of one lookup, at a public pointer, in a table that depends only on the key. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

/-- A generator of words of `h'` bits, one for each address in `I`. It is pseudorandom at `(s, ε)`. Except with
probability `K / 2 ^ q`, a word is a function of `K` lookups, which have pointers of `l` bits and values of `h` bits, and of
a mask of `m` bits. So, errors aside, `K * 2 ^ l * h + m` bits of the key determine all words. The pointers, and for each key
the words, are computed from the public string by circuits of size `c`. -/
structure WordGenerator (G : GateSet) (I : Type) [Fintype I] (l h h' K m q c s : ℕ) (ε : ℝ) where
  (Public Key Slot Mask : Type)
  [bits : Bits Public]
  [slots : Fintype Slot]
  [masks : Fintype Mask]
  [some_slot : Nonempty Slot]
  pub : Law Public
  key : Law Key
  word : Public → Key → I → Str h'
  pointer : Public → I → Slot → Str l
  table : Key → Slot → Str l → Str h
  mask : Key → Mask
  combine : Mask → (Slot → Str h) → Str h'
  few : Fintype.card Slot ≤ K
  short_mask : Fintype.card Mask ≤ 2 ^ m
  pointer_circuit : HasCirc pointer c
  word_circuit (κ : Key) : HasCirc (word · κ) c
  pseudorandom : LooksUniformGiven G s ε pub fun w => key.map (word w)
  rare_error (w i) : (key.pr fun κ => word w κ i ≠ combine (mask κ) fun a => table κ a (pointer w i a)) ≤ K / 2 ^ q

namespace WordGenerator
attribute [instance] bits slots masks some_slot
variable {G : GateSet} {X I : Type} [Fintype X] [Fintype I] {k l h h₁ h₂ K m q c s τ d C : ℕ} {μ ε ε₀ : ℝ}

def mono (g : WordGenerator G I l h h₁ K m q c s ε) {K' m' c' : ℕ} {ε' : ℝ} (hK : K ≤ K') (hm : m ≤ m') (hc : c ≤ c')
    (hε : ε ≤ ε') : WordGenerator G I l h h₁ K' m' q c' s ε' :=
  { g with
    few := g.few.trans hK
    short_mask := g.short_mask.trans (two_pow_le hm)
    pointer_circuit := g.pointer_circuit.mono hc
    word_circuit := fun κ => (g.word_circuit κ).mono hc
    pseudorandom := g.pseudorandom.mono le_rfl hε
    rare_error := fun w i => (g.rare_error w i).trans (by gcongr) }

/-- Before the first application, the words are the seed. -/
def seed (address : I ≃ Str l) : WordGenerator G I l h h 1 0 q 0 s 0 where
  Public := Unit
  Key := Str l → Str h
  Slot := Unit
  Mask := Unit
  pub := .pure ()
  key := unif _
  word _ σ i := σ (address i)
  pointer _ i _ := address i
  table σ _ := σ
  mask _ := ()
  combine _ v := v ()
  few := le_rfl
  short_mask := le_rfl
  pointer_circuit := (IsProj.const _).hasCirc
  word_circuit _ := (IsProj.const _).hasCirc
  pseudorandom := .of_eq fun _ => by
    rw [unif_fun, unif_fun I]
    exact Law.pi_map_comp (fun _ => unif (Str h)) address.injective
  rare_error _ _ := (Law.pr_eq_zero _ fun _ ne => ne rfl).trans_le (by positivity)

section Next
variable [Bits X] [Faithful X] (g : WordGenerator G X l h h₁ K m q c (s + 2 ^ stepCost k τ) ε) {F : Law (LocalMap k X I)}

/-- First replace the old words by uniform ones, and then the new words. -/
theorem next_pseudorandom (B : Bets (Str h₂))
    (circ : ∀ coins : StepCoins I h₁ (Str h₂),
      HasCirc (fun p : LocalMap k X I × (X → Str h₁) => applyOnce p.1 p.2 coins) (2 ^ stepCost k τ))
    (once : LooksUniformGiven G s ε₀ F fun f => (unif (X → Str h₁)).bind fun σ => (B.coins μ I h₁).map (applyOnce f σ)) :
    LooksUniformGiven G s (ε + ε₀) (g.pub.prod F) fun w =>
      (g.key.prod (B.coins μ I h₁)).map fun κ => applyOnce w.2 (g.word w.1 κ.1) κ.2 := by
  let next (p : g.Public × (X → Str h₁)) := F.bind fun f => (B.coins μ I h₁).map fun coins =>
    ((p.1, f), applyOnce f p.2 coins)
  have small : HasProbCirc G next (0 + 2 ^ stepCost k τ) := .advice F fun f => .of_coins _ fun coins =>
    (HasCirc.prodMk (IsProj.hasCirc (by fun_prop))
      ((circ coins).comp_proj (f := fun p : g.Public × (X → Str h₁) => (f, p.2)) (by fun_prop))).with
  have reorder (words : g.Public → Law (X → Str h₁)) : (joint g.pub words).bind next =
      joint (g.pub.prod F) fun w => (words w.1).bind fun σ => (B.coins μ I h₁).map (applyOnce w.2 σ) :=
    Law.bind_congr g.pub fun w => Law.bind_comm (words w) F fun σ f => (B.coins μ I h₁).map fun c =>
      ((w, f), applyOnce f σ c)
  have old := IndistWith.bind_circ (ν := joint g.pub fun _ => unif _) (s' := s) g.pseudorandom small (by omega)
  rw [reorder, reorder] at old
  exact old.trans (IndistWith.bind g.pub fun w => IndistWith.map_proj once (f := fun p => ((w, p.1), p.2)) (by fun_prop))

variable [NeZero l] [NeZero h]

open Classical in
/-- One more application. An output needs the lookups of its `k` words, and one for each bit of its truth table. -/
def next (B : Bets (Str h₂)) (settles : B.error μ h₁ ≤ 1 / 2 ^ q)
    (hard : LooksUniformGiven G (s + 2 ^ stepCost k τ) ε₀ F (noisyOutputs μ)) (hI : Fintype.card I ≤ 2 ^ τ) (hX : len X ≤ τ)
    (short₁ : h₁ ≤ τ) (short₂ : h₂ ≤ τ) (before : K * l ≤ τ) (after : (k * K + 2 ^ k) * l ≤ τ) :
    WordGenerator G I l h h₂ (k * K + 2 ^ k) (m + h₁) q (2 ^ stepCost k τ + c) s (ε + h₁ * ε₀) :=
  have circ (coins : StepCoins I h₁ (Str h₂)) := hasCirc_lookups (k := k) (X := X)
    (fun i P words => coins.2 i (coins.1 + trueValues P words)) hI hX (by simpa [len_fun]) (by simpa [len_fun])
  have few : Fintype.card (Fin k × g.Slot ⊕ Str k) ≤ k * K + 2 ^ k := by simpa using Nat.mul_le_mul_left k g.few
  have after_old {Y Z : Type} [Bits Y] [Bits Z] {old : g.Public → Y} {new : LocalMap k X I × Y → Z}
      (hn : HasCirc new (2 ^ stepCost k τ)) (ho : HasCirc old c) :
      HasCirc (fun w : g.Public × LocalMap k X I => new (w.2, old w.1)) (2 ^ stepCost k τ + c) :=
    (hn.comp ((IsProj.id.snd.hasCirc (s := 0)).prodMk (ho.comp_proj IsProj.id.fst))).mono (by omega)
  { Public := g.Public × LocalMap k X I
    Key := g.Key × StepCoins I h₁ (Str h₂)
    Slot := Fin k × g.Slot ⊕ Str k
    Mask := g.Mask × Str h₁
    some_slot := ⟨.inr 0⟩
    pub := g.pub.prod F
    key := g.key.prod (B.coins μ I h₁)
    word := fun w κ => applyOnce w.2 (g.word w.1 κ.1) κ.2
    pointer := fun w i => Sum.elim (fun a => g.pointer w.1 ((w.2 i).1 a.1) a.2) fun z _ => (w.2 i).2 z
    table := fun κ => Sum.elim (fun a => g.table κ.1 a.2) fun _ p _ => p 0
    mask := fun κ => (g.mask κ.1, κ.2.1)
    combine := fun ς v =>
      favoriteFace (B.die μ (ς.2 + trueValues (fun z => v (.inr z) 0) fun j => g.combine ς.1 fun a => v (.inl (j, a))))
    few := few
    short_mask := (Fintype.card_prod ..).trans_le (mul_le_two_pow g.short_mask (by simp))
    pointer_circuit := after_old (hasCirc_lookups (k := k) (X := X)
      (fun (_ : I) P (p : Fin k → g.Slot → Str l) => Sum.elim (fun a : Fin k × g.Slot => p a.1 a.2) fun z _ => P z) hI hX
      (le_trans (by simpa [len_fun] using Nat.mul_le_mul_right l g.few) before)
      (le_trans (by simpa [len_fun] using Nat.mul_le_mul_right l few) after)) g.pointer_circuit
    word_circuit := fun κ => after_old (circ κ.2) (g.word_circuit κ.1)
    pseudorandom := g.next_pseudorandom B circ (B.applyOnce_looks_uniform
      (hard.mono (Nat.add_le_add_left (dice_cost hI hX (by simpa [len_fun])) s) le_rfl))
    rare_error := fun w i => by
      -- Either one of the `k` old words errs, or the new die does.
      have old := g.key.pr_exists_le_card_mul_const fun j => g.rare_error w.1 ((w.2 i).1 j)
      rw [Law.pr_prod]
      refine (g.key.ex_le_add_pr (c := 1 / 2 ^ q) (by positivity) (fun _ => Law.pr_le_one _ _) fun κ fine => ?_).trans
        ((add_le_add le_rfl old).trans ?_)
      · simp only [not_exists, not_not] at fine
        simp only [Sum.elim_inl, Sum.elim_inr, ← fine]
        exact (B.applyOnce_error w.2 (g.word w.1 κ) i).trans_le settles
      · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        rw [Fintype.card_fin, ← mul_div_assoc, ← add_div]
        push_cast
        exact div_le_div_of_nonneg_right (by linarith) (by positivity) }

end Next

/-- The length of an address after `t` applications. -/
def addressLength (d l : ℕ) : ℕ → ℕ
  | 0 => l
  | t + 1 => addressLength d l t + addressLength d l t / d

theorem le_addressLength (d l : ℕ) : ∀ t, l ≤ addressLength d l t
  | 0 => le_rfl
  | t + 1 => (le_addressLength d l t).trans (Nat.le_add_right _ _)

/-- **`t` applications.** Each of them shortens the words by a constant factor `C`, and adds at most `h` bits to the mask. -/
theorem iterate [NeZero l] [NeZero h] (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hC : 12 ≤ (1 - 2 * μ) ^ 2 * C) (short : h ≤ τ) {S : ℕ}
    (generators : ∀ v ≥ l, ∃ F : Law (LocalMap k (Fin (2 ^ v)) (Fin (stretch d v))),
      LooksUniformGiven G S ε F (noisyOutputs μ))
    (t h' s : ℕ) (long : q ≤ h') (words : C ^ t * h' = h) (size : s + t * 2 ^ stepCost k τ ≤ S)
    (addresses : addressLength d l t ≤ τ) (pointers : (k + 2 ^ k) ^ t * l ≤ τ) :
    Nonempty (WordGenerator G (Fin (2 ^ addressLength d l t)) l h h' ((k + 2 ^ k) ^ t) (t * h) q
        (t * 2 ^ stepCost k τ) s (t * (h * ε))) := by
  have C_pos : 0 < C := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hC)
  induction t generalizing h' s with
  | zero =>
    obtain rfl : h' = h := by simpa using words
    have address : Fin (2 ^ l) ≃ Str l := Fintype.equivOfCardEq (by simp)
    exact ⟨(seed address).mono le_rfl (Nat.zero_le _) (Nat.zero_le _) (by simp)⟩
  | succ t ih =>
    have grows : k * (k + 2 ^ k) ^ t + 2 ^ k ≤ (k + 2 ^ k) ^ (t + 1) := by
      rw [pow_succ', add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    have before : (k + 2 ^ k) ^ t * l ≤ τ :=
      (Nat.mul_le_mul_right l (Nat.pow_le_pow_right (by positivity) t.le_succ)).trans pointers
    have shorter : addressLength d l t ≤ τ := (Nat.le_add_right _ _).trans addresses
    rw [pow_succ, mul_assoc] at words
    rw [add_one_mul] at size
    have old_words : C * h' ≤ h := words ▸ Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨g⟩ := ih (C * h') (s + 2 ^ stepCost k τ) (long.trans (Nat.le_mul_of_pos_left _ C_pos)) words
      (by omega) shorter before
    obtain ⟨F, hard⟩ := generators _ (le_addressLength d l t)
    have settles := Die.teams_error_le (W := Str h') (h := C * h') (h' := h') (q := q) h0 h1 (by simp) (by
      have : (q : ℝ) ≤ h' := Nat.cast_le.2 long
      push_cast
      linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg h')])
    refine ⟨(g.next _ settles (hard.mono (by omega) le_rfl) ((Fintype.card_fin _).trans_le (two_pow_le addresses))
      ((len_positions _).trans_le shorter) (old_words.trans short)
        (((Nat.le_mul_of_pos_left _ C_pos).trans old_words).trans short)
      before ((Nat.mul_le_mul_right l grows).trans pointers)).mono grows (by rw [add_one_mul]; omega)
        (by rw [add_one_mul]; omega) ?_⟩
    rw [Nat.cast_succ, add_one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 old_words) (IndistWith.nonneg hard))

end WordGenerator

end NoisyXor
