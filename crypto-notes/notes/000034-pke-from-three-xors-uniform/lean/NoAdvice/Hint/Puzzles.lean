import NoAdvice.Hint.Labels
import NoAdvice.Inverter.Votes
import ThreeXors.AnyPredicate.ToParities.ScoreOfCandidate

/-! # Puzzles from noisy parities

The hidden bits are the sums c v = x v + x (v + 1) of neighbouring key bits, so they determine the parities of the key
up to one public bit. Every bit of the selected label of v is encrypted many times, each time under a noisy parity that
contains the position v. The function φ decrypts these and takes the majority.

Such a puzzle can be made from samples without knowing which label is selected. Where the two labels agree, add the
label to a sample that contains v. Where they differ, add the label for 0 to a sample that contains v + 1, and say that
it contains v. Each sample tosses a coin to decide which of the two uses it is meant for, and is discarded if the labels
call for the other. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice.Puzzle
open Pke Finset Function

variable {R N J : Type} [Fintype R] [DecidableEq R] {n M : ℕ}

/-- The hidden bits. -/
def steps (x : R → ZMod n → F2) (v : R × ZMod n) : F2 := x v.1 v.2 + x v.1 (v.2 + 1)

/-- The key with given hidden bits whose blocks all start with 0. -/
def sums (c : R × ZMod n → F2) (h : R) (v : ZMod n) : F2 := ∑ i ∈ range v.val, c (h, (i : ZMod n))

theorem parity_sums_steps [NeZero n] (x : R → ZMod n → F2) (S : R → ZMod n) :
    parity (sums (steps x)) S + parity x S = parity x fun _ => 0 := by
  have walk (h) (k : ℕ) : ∑ i ∈ range k, steps x (h, (i : ZMod n)) + x h k = x h 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← ih, Nat.cast_succ]
      exact (by decide : ∀ s a b : F2, s + (a + b) + b = s + a) _ _ _
  exact sum_add_distrib.symm.trans (sum_congr rfl fun h _ => by simpa [sums] using walk h (S h).val)

/-- There are M ciphertexts for each block and each bit of a label. -/
abbrev Slot (R J : Type) (M : ℕ) : Type := (R × J) × Fin M

/-- A ciphertext has positions, a mark that says whether it counts, and a bit. -/
abbrev Public (R J : Type) (n M : ℕ) : Type := F2 × (Slot R J M → (R → ZMod n) × F2 × F2)

def encrypt (ν : N → F2) (x : R → ZMod n → F2) (G : R × ZMod n → J → F2) (i : R × J) (s : ((R → ZMod n) × N) × F2) :
    (R → ZMod n) × F2 × F2 := (s.1.1, s.2, s.2 * (parity x s.1.1 + ν s.1.2 + G (i.1, s.1.1 i.1) i.2))

/-- The coins of a puzzle: the key, the selected labels and the coins of the ciphertexts. -/
abbrev Secret (R N J : Type) (n M : ℕ) : Type :=
  (R → ZMod n → F2) × (R × ZMod n → J → F2) × (Slot R J M → ((R → ZMod n) × N) × F2)

def draw (ν : N → F2) (ω : Secret R N J n M) : Public R J n M × (R × ZMod n → F2) :=
  ((parity ω.1 fun _ => 0, fun i => encrypt ν ω.1 ω.2.1 i.1 (ω.2.2 i)), steps ω.1)

/-- The number of ciphertexts for bit t of the label of v that decrypt to b. -/
def votes (y : Public R J n M × (R × ZMod n → F2)) (v : R × ZMod n) (t : J) (b : F2) : ℕ :=
  (univ.filter fun j => ((y.1.2 ((v.1, t), j)).1 v.1 = v.2 ∧ (y.1.2 ((v.1, t), j)).2.1 = 1) ∧
    (y.1.2 ((v.1, t), j)).2.2 + parity (sums y.2) (y.1.2 ((v.1, t), j)).1 + y.1.1 = b).card

def decrypt (y : Public R J n M × (R × ZMod n → F2)) (v : R × ZMod n) (t : J) : F2 :=
  if votes y v t 0 < votes y v t 1 then 1 else 0

/-- The ciphertext that a reduction makes from the sample y, the coin δ and both labels. -/
def forge (Y : R × ZMod n → F2 → J → F2) (i : R × J) (δ : F2) (y : (R → ZMod n) × F2) : (R → ZMod n) × F2 × F2 :=
  let v := y.1 i.1 - if δ = 1 then 1 else 0
  let keep := δ + Y (i.1, v) 0 i.2 + Y (i.1, v) 1 i.2 + 1
  (update y.1 i.1 v, keep, keep * (y.2 + Y (i.1, v) 0 i.2))

variable [NeZero n] [Finite N] [Nonempty N] [Fintype J] {ν : N → F2}

omit [Fintype J] in
/-- A ciphertext that is forged from a noisy parity has the law of an honest one. -/
theorem law_forge (x : R → ZMod n → F2) (Y : R × ZMod n → F2 → J → F2) (i : R × J) :
    (law fun s : ((R → ZMod n) × N) × F2 => forge Y i s.2 (noisyParity ν x s.1)) =
      law (encrypt ν x (fun v => Y v (steps x v)) i) := by
  let coin (v : ZMod n) (b : F2) : F2 := b + Y (i.1, v) 0 i.2 + Y (i.1, v) 1 i.2 + 1
  have twice (v b) : coin v (coin v b) = b := (by decide : ∀ b y y' : F2, b + y + y' + 1 + y + y' + 1 = b) _ _ _
  let σ : ((R → ZMod n) × N) × F2 ≃ ((R → ZMod n) × N) × F2 :=
    ⟨fun s => ((update s.1.1 i.1 (s.1.1 i.1 + if coin (s.1.1 i.1) s.2 = 1 then 1 else 0), s.1.2), coin (s.1.1 i.1) s.2),
      fun s => ((update s.1.1 i.1 (s.1.1 i.1 - if s.2 = 1 then 1 else 0), s.1.2),
        coin (s.1.1 i.1 - if s.2 = 1 then 1 else 0) s.2),
      fun s => by simp only [update_self, add_sub_cancel_right, update_idem, update_eq_self, twice],
      fun s => by simp only [update_self, twice, sub_add_cancel, update_idem, update_eq_self]⟩
  refine (law_equiv σ _).symm.trans (law_congr fun ⟨⟨S, z⟩, keep⟩ => ?_)
  have moved (w) : parity x (update S i.1 w) = parity x S + (x i.1 (S i.1) + x i.1 w) := by
    have : ∀ h, x h (update S i.1 w h) = x h (S h) + if h = i.1 then x i.1 (S i.1) + x i.1 w else 0 := fun h => by
      by_cases same : h = i.1 <;> simp [same, ← add_assoc, CharTwo.add_self_eq_zero]
    simp only [parity, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have back := twice (S i.1) keep
  show forge Y i (coin (S i.1) keep)
    (noisyParity ν x (update S i.1 (S i.1 + if coin (S i.1) keep = 1 then 1 else 0), z)) = _
  simp only [forge, noisyParity, encrypt, update_self, add_sub_cancel_right, update_idem, update_eq_self, moved, steps]
  rw [show coin (S i.1) keep + Y (i.1, S i.1) 0 i.2 + Y (i.1, S i.1) 1 i.2 + 1 = keep from back,
    apply_ite (S i.1 + ·), add_zero, apply_ite (x i.1)]
  exact Prod.ext rfl (Prod.ext rfl ((by decide : ∀ (y : F2 → F2) (k p a b z : F2),
    k * (p + (a + if k + y 0 + y 1 + 1 = 1 then b else a) + z + y 0) = k * (p + z + y (a + b)))
      (fun b => Y (i.1, S i.1) b i.2) _ _ _ _ _))

/-- With the encrypted labels in place of the decrypted ones, a puzzle can be forged from samples. -/
theorem law_forged (x : R → ZMod n → F2) :
    (law fun ω : ((R × ZMod n → F2 → J → F2) × (Slot R J M → F2)) × (Slot R J M → (R → ZMod n) × N) =>
      (fun i => forge ω.1.1 i.1 (ω.1.2 i) (noisyParity ν x (ω.2 i)), ω.1.1)) =
      law fun ω : ((R × ZMod n → J → F2) × (Slot R J M → ((R → ZMod n) × N) × F2)) × (R × ZMod n → J → F2) =>
        (fun i => encrypt ν x ω.1.1 i.1 (ω.1.2 i), labels ω.1.1 (steps x) ω.2) := by
  let σ : (R × ZMod n → F2 → J → F2) × (Slot R J M → ((R → ZMod n) × N) × F2) ≃
      ((R × ZMod n → F2 → J → F2) × (Slot R J M → F2)) × (Slot R J M → (R → ZMod n) × N) :=
    ⟨fun ω => ((ω.1, fun i => (ω.2 i).2), fun i => (ω.2 i).1), fun ω => (ω.1.1, fun i => (ω.2 i, ω.1.2 i)),
      fun _ => rfl, fun _ => rfl⟩
  have uniform :=
    law_comp_fst (fun _ => law_labels (J := J) (steps x)) fun ω : _ × (Slot R J M → ((R → ZMod n) × N) × F2) =>
      (fun i => encrypt ν x (fun v => ω.1 v (steps x v)) i.1 (ω.2 i), ω.1)
  simp only [labels_selected] at uniform
  exact (law_equiv σ _).symm.trans ((law_prod_congr fun Y =>
    law_comp_congr (law_pi_congr fun i : Slot R J M => law_forge (ν := ν) x Y i.1) (·, Y)).trans
      (uniform.symm.trans (law_right_comm _)))

/-- Decryption fails rarely. -/
theorem pr_decrypt_ne {η : ℝ} {E : ℕ} (pos : 0 ≤ η) (noise : ((unif N).pr fun z => ν z = 1) = 1 / 2 - η)
    (many : (E : ℝ) ≤ M * (η ^ 2 * (1 / n * (1 / 2)))) :
    ((unif (Secret R N J n M)).pr fun ω => decrypt (draw ν ω) ≠ ω.2.1) ≤
      Fintype.card ((R × ZMod n) × J) * (1 / 2 ^ E) := by
  let Says (v : R × ZMod n) (b : F2) (s : ((R → ZMod n) × N) × F2) : Prop := (s.1.1 v.1 = v.2 ∧ ν s.1.2 = b) ∧ s.2 = 1
  have chance (v b) : (unif _).pr (Says v b) = 1 / n * ((unif N).pr fun z => ν z = b) * (1 / 2) := by
    rw [pr_unif_and (fun s : (R → ZMod n) × N => s.1 v.1 = v.2 ∧ ν s.2 = b) (· = (1 : F2)),
      pr_unif_and (fun S : R → ZMod n => S v.1 = v.2) fun z => ν z = b,
      pr_eq_of_unif (law_apply (K := fun _ => ZMod n) v.1), pr_unif_eq]
    simp
  have clean : ((unif N).pr fun z => ν z = 0) = 1 - (unif N).pr fun z => ν z = 1 := by
    simp only [(by decide : ∀ b : F2, b = 0 ↔ ¬b = 1), Law.pr_not]
  have tail (v) := NoisyPredicate.pt_tail M E (Says v 0) (Says v 1) η (1 / n * (1 / 2)) pos
    ((Law.pr_mono _ fun _ => And.left).trans (by
      rw [chance]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (Law.pr_le_one ..)) (by norm_num)))
    (by rw [chance, chance, clean, noise]; exact le_of_eq (by ring)) many
  refine le_trans (Law.pr_mono _ (E' := fun ω => ∃ p : (R × ZMod n) × J, decrypt (draw ν ω) p.1 p.2 ≠ ω.2.1 p.1 p.2)
    fun ω ne => not_forall.1 fun all => ne (funext₂ fun v t => all (v, t)))
    (Law.pr_exists_le_card_mul_const _ fun ⟨v, t⟩ => ?_)
  refine Rare.prod (Q := fun x ω => decrypt (draw ν (x, ω)) v t ≠ ω.1 v t) fun x =>
    Rare.prod (Q := fun G s => decrypt (draw ν (x, G, s)) v t ≠ G v t) fun G => le_trans ?_ (tail v)
  rw [← law_restrict (Prod.mk_right_injective (β := Fin M) (v.1, t)), pr_law]
  refine Law.pr_mono _ fun s wrong => ?_
  have count (b) :
      votes (draw ν (x, G, s)) v t b = NoisyPredicate.ptNum fun j => Says v (G v t + b) (s ((v.1, t), j)) := by
    refine congrArg card (Finset.ext fun j => ?_)
    simp only [mem_filter, mem_univ, true_and, draw, encrypt, Says, and_assoc]
    refine and_congr_right fun at_v => ?_
    rw [at_v, ← parity_sums_steps x (s ((v.1, t), j)).1.1]
    exact (by decide : ∀ k p z g q b : F2, k = 1 ∧ k * (p + z + g) + q + (q + p) = b ↔ z = g + b ∧ k = 1) _ _ _ _ _ _
  rw [decrypt, count, count] at wrong
  rcases F2.eq_zero_or_one (G v t) with h | h <;> rw [h] at wrong <;> split_ifs at wrong with lt
  exacts [lt.le, (wrong rfl).elim, (wrong rfl).elim, not_lt.1 lt]

private theorem pr_eq_of_keys {X A B A' B' : Type} [Finite X] [Nonempty X] [Finite A] [Nonempty A] [Finite B]
    [Nonempty B] [Finite A'] [Nonempty A'] [Finite B'] [Nonempty B'] {E : (X × A) × B → Prop} {E' : A' × X × B' → Prop}
    (h : ∀ x, ((unif (A × B)).pr fun p => E ((x, p.1), p.2)) = (unif (A' × B')).pr fun p => E' (p.1, x, p.2)) :
    (unif _).pr E = (unif _).pr E' := by
  classical
  simp only [Law.pr_eq, ex_unif_pair] at h ⊢
  rw [Law.ex_comm (unif A')]
  exact congrArg _ (funext h)

private theorem pr_le_add_sum {A B : Type} (μ : Law A) {ν : Law B} {E Bad : A → Prop} {F : F2 → A → Prop}
    {G H : F2 → B → Prop} (same : ∀ β, μ.pr (F β) = ν.pr (G β)) (split : ∀ a, E a → ¬Bad a → ∃ β, F β a)
    (imp : ∀ β b, G β b → H β b) : μ.pr E ≤ μ.pr Bad + ∑ β, ν.pr (H β) :=
  (μ.pr_mono fun a h => Classical.or_iff_not_imp_left.2 (split a h)).trans ((μ.pr_or_le ..).trans
    (add_le_add le_rfl ((μ.pr_exists_le F).trans (sum_le_sum fun β _ => (same β).trans_le (ν.pr_mono (imp β))))))

/-- **Whoever solves a puzzle finds the key,** once the public bit β is guessed. -/
theorem pr_solved_le (A : Public R J n M × (R × ZMod n → F2 → J → F2) → R × ZMod n → F2) :
    ((unif _).pr fun ω => ∀ i, A (puzzle decrypt (draw ν) ω) i = (draw ν ω.1).2 i) ≤
    ((unif (Secret R N J n M)).pr fun ω => decrypt (draw ν ω) ≠ ω.2.1) + ∑ β : F2,
      (unif (((R × ZMod n → F2 → J → F2) × (Slot R J M → F2)) × (R → ZMod n → F2) × (Slot R J M → (R → ZMod n) × N))).pr
      fun ω => ∃ β',
        ∀ S, parity (sums (A ((β, fun i => forge ω.1.1 i.1 (ω.1.2 i) (noisyParity ν ω.2.1 (ω.2.2 i))), ω.1.1))) S +
          parity ω.2.1 S = β' := by
  have forged (β : F2) : ((unif (Secret R N J n M × (R × ZMod n → J → F2))).pr fun ω =>
      A ((β, (draw ν ω.1).1.2), labels ω.1.2.1 (steps ω.1.1) ω.2) = steps ω.1.1) =
      (unif (((R × ZMod n → F2 → J → F2) × (Slot R J M → F2)) × (R → ZMod n → F2) × (Slot R J M → (R → ZMod n) × N))).pr
        fun ω => A ((β, fun i => forge ω.1.1 i.1 (ω.1.2 i) (noisyParity ν ω.2.1 (ω.2.2 i))), ω.1.1) = steps ω.2.1 := by
    apply pr_eq_of_keys
    intro x
    have := congrArg (Law.pr · fun y => A ((β, y.1), y.2) = steps x) (law_forged (ν := ν) (J := J) (M := M) x).symm
    rw [pr_law, pr_law] at this
    exact this
  rw [← pr_unif_fst (Ξ := R × ZMod n → J → F2) fun ω : Secret R N J n M => decrypt (draw ν ω) ≠ ω.2.1]
  apply pr_le_add_sum _ forged
  · intro ω solved right
    exact ⟨(draw ν ω.1).1.1, by rw [← Classical.not_not.1 right]; exact funext solved⟩
  · intro β ω found
    exact ⟨_, by rw [found]; exact parity_sums_steps _⟩

end NoAdvice.Puzzle
