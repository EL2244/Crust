import Foundations.Math.ExpBounds
import ManyRounds.Hint.Fresh.Room
import ManyRounds.Hint.Hiding.Hashes
import ManyRounds.Hint.Hiding.UnusedEntries

/-! # The fresh masks are jointly close to uniform

Within a class of keys, the entry of a fresh mask can be exchanged with any of N/2 entries that nothing uses. So the
ciphertexts of k fresh masks are guessed with probability at most (2/N)^k. There are far fewer than N masks, and we hash
each to a single bit. -/

noncomputable section
namespace ManyRounds.Hiding
open Pke Finset Function Classical

open Lists

variable {D u R : ℕ} {C : Design D u} {L : Lists C R} {P : ∀ j : Fin R, L.Placement j} {pools : ∀ j : Fin R, L.Pools j}
  {j : Fin R} {key : C.Key R}

/-- Exchanging two unused entries of an S-box permutes the class of the key. -/
theorem exists_exchange {β : Cell D} {a b : Word C.K} (ha : ¬Used P pools j key β a) (hb : ¬Used P pools j key β b) :
    ∃ φ : {k // Alike P pools j key k} → {k // Alike P pools j key k}, Injective φ ∧ ∀ k γ w,
      ((φ k).1.layer (j + 1) γ).1 w = (k.1.layer (j + 1) γ).1 (if γ = β then Equiv.swap a b w else w) := by
  have fixed {w : Word C.K} (used : Used P pools j key β w) : Equiv.swap a b w = w :=
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ used)) fun h => hb (h ▸ used)
  let swap (S : SBox C.K) : SBox C.K :=
    ⟨(Equiv.swap a b).trans S.1, (congrArg S.1 (fixed (.inl fun _ _ => rfl))).trans S.2⟩
  let φ (k : C.Key R) : C.Key R := fun i γ => if i.val = j + 1 ∧ γ = β then swap (k i γ) else k i γ
  have next (k : C.Key R) (γ : Cell D) (w : Word C.K) :
      ((φ k).layer (j + 1) γ).1 w = (k.layer (j + 1) γ).1 (if γ = β then Equiv.swap a b w else w) := by
    simp only [Design.Key.layer, dite_eq_left (Nat.succ_lt_succ j.2), φ, true_and]
    split <;> rfl
  have other (k : C.Key R) (i : ℕ) (ne : i ≠ j + 1) : (φ k).layer i = k.layer i := by
    simp only [Design.Key.layer, φ, ne, false_and, ite_false]
  have twice (k : C.Key R) : φ (φ k) = k := by
    funext i γ
    by_cases h : i.val = j + 1 ∧ γ = β
    · simp only [φ, ite_eq_left h]
      exact Subtype.ext (Equiv.ext fun w => congrArg (k i γ).1 (Equiv.swap_apply_self a b w))
    · simp only [φ, ite_eq_right h]
  refine ⟨fun k => ⟨φ k.1, fun i ne => (other _ i ne).trans (k.2.other i ne), fun γ w used => ?_⟩,
    fun k k' h => Subtype.ext (LeftInverse.injective twice (congrArg Subtype.val h)), fun k => next k.1⟩
  rw [next, ← k.2.used γ w used]
  split
  · next same => rw [fixed (same ▸ used)]
  · rfl

variable (large : Large R D u)
include large

theorem not_used {τ : Test D (seedLength R D u)} {w : Word C.K} (free : w ∉ Freshness.taken P key pools j τ)
    (onlyFresh : ∀ σ, key.state (j + 1) ((P j).selected key (pools j) σ) τ.target = w →
      ∃ m, σ = .inl m ∧ Fresh P key pools j m) : ¬Used P pools j key τ.target w := by
  rintro (allowed | earlier | ⟨σ, stale, uses⟩)
  · refine free (mem_filter.2 ⟨mem_univ _, .inl (allowed _ ?_)⟩)
    rw [Test.target, Cell.fedBy_other]
    exact large.special_partner ..
  · exact free (mem_filter.2 ⟨mem_univ _, .inr earlier⟩)
  · obtain ⟨m, same, fresh⟩ := onlyFresh σ uses
    exact stale m same fresh

/-- Two keys of a class seldom give several fresh masks the same ciphertexts. -/
theorem pr_same_ciphertexts (k : {k // Alike P pools j key k}) (T : Finset {m // Fresh P key pools j m}) :
    (unif {k // Alike P pools j key k}).pr (fun k' => ∀ m ∈ T,
      k.1.encrypt ((P j).mask key (pools j) m.1) = k'.1.encrypt ((P j).mask key (pools j) m.1)) ≤ (2 / 4 ^ u) ^ #T := by
  let entry (m : L.Mask j) (σ : L.Slot j) := key.state (j + 1) ((P j).selected key (pools j) σ) m.1.test.target
  let box (k : {k // Alike P pools j key k}) (m : {m // Fresh P key pools j m}) := (k.1.layer (j + 1) m.1.1.test.target).1
  rw [← one_div_div]
  refine le_trans (Law.pr_mono _ fun k' same m hm => ?_) (pr_guess_le (fun k m => box k m (entry m.1 (.inl m.1)))
    (fun k m => box k m) (fun m => (univ.image (entry m.1) ∪ Freshness.taken P key pools j m.1.1.test)ᶜ) (by positivity)
    (fun m => ?_) (fun k m => (box k m).injective) (fun m a ha => ?_) (fun m => box k m (entry m.1 (.inl m.1))) T)
  · have equiv := alike_equivalence large P pools j
    have := (equiv.trans (equiv.symm k'.2) k.2).outputs_eq (same m hm)
    rw [k'.2.state] at this
    exact congrFun this _
  · have two : 2 ≤ repeats R D u j ^ 11 := le_trans (by have := Freshness.dimensions_le large; omega)
      ((seedLength_le_repeats j).trans (Nat.le_self_pow (by decide) _))
    have room := (Nat.mul_le_mul_left _ two).trans (Freshness.card_taken large P key pools j m.1.1.test)
    have all := (card_add_card_compl (univ.image (entry m.1) ∪ Freshness.taken P key pools j m.1.1.test)).trans C.card_word
    have union := card_union_le (univ.image (entry m.1)) (Freshness.taken P key pools j m.1.1.test)
    have image : #(univ.image (entry m.1)) ≤ Fintype.card (L.Slot j) := card_image_le
    rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : 4 ^ u ≤ #(univ.image (entry m.1) ∪ Freshness.taken P key pools j m.1.1.test)ᶜ * 2)
  · rw [mem_compl, mem_union, not_or] at ha
    have idle (σ : L.Slot j) : entry m.1 σ ≠ a := fun h => ha.1 (mem_image.2 ⟨σ, mem_univ _, h⟩)
    obtain ⟨position, alone, new⟩ := m.2
    obtain ⟨φ, inj, moves⟩ := exists_exchange (not_used large ha.2 fun σ h => absurd h (idle σ))
      (not_used large (w := entry m.1 (.inl m.1))
        (fun h => (mem_filter.1 h).2.elim position fun ⟨i, lt, σ, h⟩ => new i lt σ h)
        fun σ h => ⟨m.1, not_not.1 fun other => alone σ other h, m.2⟩)
    refine ⟨φ, inj, fun k => ⟨(moves ..).trans ?_, fun m' ne => (moves ..).trans ?_⟩⟩
    · rw [ite_eq_left rfl, Equiv.swap_apply_left]
    · split
      · next cell =>
        have same : entry m'.1 (.inl m'.1) = entry m.1 (.inl m'.1) := congrArg (key.state (j + 1) _) cell
        rw [Equiv.swap_apply_of_ne_of_ne (same ▸ idle _) (same ▸ alone _ fun h => ne (Subtype.ext (Sum.inl.inj h)))]
      · rfl

/-- Lemma 9.6. The masks of the fresh plaintexts are close to uniform, even given all the hash functions. -/
theorem fresh_masks_are_uniform : Close (1 / seedLength R D u)
    (law fun p : Hashes L × {k // Alike P pools j key k} =>
      (p.1, fun m : {m // Fresh P key pools j m} => p.1 j m.1 (p.2.1.encrypt ((P j).mask key (pools j) m.1))))
    (unif _) := by
  refine hashes_are_uniform (hash := fun (z : Hashes L) (m : {m // Fresh P key pools j m}) => z j m.1)
    ((law_comp (law_apply (K := fun j : Fin R => L.Mask j → State D C.K → F2) j) _).trans
      (law_restrict Subtype.val_injective))
    (fun (k : {k // Alike P pools j key k}) m => k.1.encrypt ((P j).mask key (pools j) m.1)) (by positivity) ?_
    (pr_same_ciphertexts large)
  have le := seedLength_le_repeats (R := R) (D := D) (u := u) j
  have big := Freshness.dimensions_le large
  have few : Fintype.card {m // Fresh P key pools j m} * (seedLength R D u ^ 2 * 2) ≤ 4 ^ u :=
    (Nat.mul_le_mul (Fintype.card_le_of_injective _ (Sum.inl_injective.comp Subtype.val_injective))
      ((Nat.mul_le_mul (Nat.pow_le_pow_left le 2) (by omega : 2 ≤ repeats R D u j)).trans
        (Nat.pow_le_pow_right (i := 3) (repeats_pos ..) (by decide)))).trans (L.card_slot large j.2)
  generalize Fintype.card {m // Fresh P key pools j m} = n at *
  have two : (2 : ℝ) ≤ seedLength R D u ^ 2 := by
    exact_mod_cast le_trans (by omega : 2 ≤ seedLength R D u) (Nat.le_self_pow (n := 2) (by decide) _)
  have mean : (n * (2 / 4 ^ u) : ℝ) ≤ 1 / seedLength R D u ^ 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith), one_mul, mul_right_comm, mul_assoc]
    exact_mod_cast few
  have nonneg : (0 : ℝ) ≤ n * (2 / 4 ^ u) := by positivity
  calc (1 + 2 / 4 ^ u : ℝ) ^ n ≤ Real.exp (2 / 4 ^ u) ^ n :=
        pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) n
    _ ≤ 1 + 2 * (n * (2 / 4 ^ u)) := by
      rw [← Real.exp_nat_mul]
      exact exp_le_one_add_two_mul nonneg (mean.trans (one_div_le_one_div_of_le two_pos two))
    _ ≤ _ := by rw [one_div_pow]; linarith

end ManyRounds.Hiding
