import NoAdvice.Pads.BlindSums
import ThreeXors.Pads.Splitting.RandomPartitionsOfGroups

/-! # Random choices that can be checked

The construction of pads makes three kinds of random choices: tilings, hash tags, and maps that show every short
pattern. Each choice is good with probability 1/2, and its goodness is decided by enumeration. So an algorithm can draw
and check until it has a good one (`exists_checked`). The later files assume such choices as the hypothesis
`Chooses`. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Finset

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

section Choices
variable {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {Ω : ∀ a, ι a → Type} [∀ a i, Coded (Ω a i)]
  [∀ a i, Finite (Ω a i)] [∀ a i, Nonempty (Ω a i)] {good : ∀ a i, Ω a i → Prop}

/-- For every task i at which half of all choices are good, a good choice is computed. -/
def Chooses (e : α → Unif.Tree) (good : ∀ a i, Ω a i → Prop) : Prop :=
  ∃ f : ∀ a i, Ω a i, PTime e f ∧ ∀ a i, Rare 1 (fun ω => ¬good a i ω) → good a i (f a i)

theorem Chooses.pull (h : Chooses e good) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Chooses e' fun a => good (φ a) :=
  let ⟨f, hf, ok⟩ := h
  ⟨fun a => f (φ a), hf.pull φ hφ, fun _ => ok _⟩

/-- **Lemma 10.1.** Drawing and checking serves all the tasks, except with probability 2^-J. -/
theorem exists_checked (hι : Listed e ι) (hΩ : Coins (ext e ι) fun p => Ω p.1 p.2)
    (check : PDec (ext (ext e ι) fun p => Ω p.1 p.2) fun q => good q.1.1 q.1.2 q.2) {J : α → ℕ} (hJ : PTime e J) :
    ∃ (b : α → ℕ) (f : ∀ a, V (b a) → ∀ i, Ω a i), PTime e b ∧ PTime (ext e fun a => V (b a)) (fun p => f p.1 p.2) ∧
      ∀ a, Rare (J a) fun y => ¬∀ i, Rare 1 (fun ω => ¬good a i ω) → good a i (f a y i) := by
  have := fun a => Fintype.ofFinite (ι a)
  obtain ⟨b, pick, hb, hpick, rare⟩ :=
    hΩ.drawable.exists_pick (P := fun p => good p.1 p.2) check (J := fun p => J p.1 + Fintype.card (ι p.1)) (by ptime)
  have le (a i) : b ⟨a, i⟩ ≤ ∑ i, b ⟨a, i⟩ :=
    single_le_sum (f := fun i => b ⟨a, i⟩) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨fun a => ∑ i, b ⟨a, i⟩, fun a y i => pick ⟨a, i⟩ fun j => y (j.castLE (le a i)),
    by ptime, by ptime, fun a => ?_⟩
  refine (Rare.exists_mem (k := Fintype.card (ι a)) univ Nat.lt_two_pow_self.le (Q := fun i (y : V (∑ i, b ⟨a, i⟩)) =>
    Rare 1 (fun ω => ¬good a i ω) ∧ ¬good a i (pick ⟨a, i⟩ fun j => y (j.castLE (le a i)))) fun i _ => ?_).mono
    fun y bad => by simpa using bad
  by_cases half : Rare 1 fun ω => ¬good a i ω
  · have := rare ⟨a, i⟩ half
    rw [Rare, ← law_restrict (Fin.castLE_injective (le a i))] at this
    exact Rare.mono this fun _ => And.right
  · exact rare_of_forall_not _ fun _ h => half h.1

end Choices

/-- A random list serves each of 2^T tasks t times, if it is long enough. -/
theorem rare_unserved {ι Ω Task : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] [Fintype Task] {serves : Ω → Task → Prop}
    [∀ ω x, Decidable (serves ω x)] {Q T t : ℕ} (pos : 0 < Q)
    (often : ∀ x, 1 / (Q : ℝ) ≤ (unif Ω).pr fun ω => serves ω x) (tasks : Fintype.card Task ≤ 2 ^ T)
    (long : 2 * Q * (1 + T + t) ≤ Fintype.card ι) : Rare 1 fun f : ι → Ω => ¬∀ x, t ≤ #{i | serves (f i) x} :=
  (Rare.exists_mem univ tasks fun x _ => rare_card_le (T := 1 + T) pos (often x) long).mono fun _ bad =>
    let ⟨x, few⟩ := not_forall.1 bad
    ⟨x, mem_univ x, (not_le.1 few).le⟩

/-! ## Maps that show every pattern -/

/-- At any r distinct points, any r values are taken by t of the maps. -/
def ShowsPatterns {K w g : ℕ} (r t : ℕ) (f : Fin K → V w → Fin g) : Prop :=
  ∀ x : {d : Fin r → V w // ∀ i j, d i = d j → i = j} × (Fin r → Fin g), t ≤ #{k | (fun i => f k (x.1.1 i)) = x.2}

/-- Such maps are at hand for all K, w, t ≤ n and r ≤ 2g. -/
def HasPatterns (e : α → Unif.Tree) (n : α → ℕ) (g : ℕ) [NeZero g] : Prop :=
  Chooses e fun a (i : Fin (n a + 1) × Fin (n a + 1) × Fin (n a + 1) × Fin (2 * g + 1))
    (f : Fin i.1 → V i.2.1 → Fin g) => ShowsPatterns i.2.2.2 i.2.2.1 f

theorem pdec_showsPatterns {K w r t : α → ℕ} {g R : ℕ} {f : ∀ a, Fin (K a) → V (w a) → Fin g} (hw : LogSize e w)
    (hr : PTime e r) (le : ∀ a, r a ≤ R) (ht : PTime e t) (hf : PTime e f) :
    PDec e fun a => ShowsPatterns (r a) (t a) (f a) := by
  have := hf.listed
  have := (Listed.fin hr).fun_of_card_le hw.cube (k := R) (by simpa using le)
  have := (Listed.fin hr).fun_of_card_le (.const (Fin g)) (k := R) (by simpa using le)
  unfold ShowsPatterns
  ptime

variable {n w t K : α → ℕ} {g : ℕ} [NeZero g] {D : α → Type} [∀ a, Coded (D a)] [∀ a, Fintype (D a)]

/-- K maps on a domain D are computed, such that any values at |R| distinct points are taken by t of them. -/
theorem HasPatterns.exists_maps (h : HasPatterns e n g) (R : Type) [Fintype R] (few : Fintype.card R ≤ 2 * g)
    (hn : LogSize e n) (hD : Listed e D) (hw : PTime e w) (ht : PTime e t) (hK : PTime e K)
    (card : ∀ a, Fintype.card (D a) ≤ 2 ^ w a) (small : ∀ a, K a ≤ n a ∧ w a ≤ n a ∧ t a ≤ n a)
    (long : ∀ a, 2 * g ^ Fintype.card R * (1 + Fintype.card R * (w a + g) + t a) ≤ K a) :
    ∃ f : ∀ a, Fin (K a) → D a → Fin g, PTime e f ∧ ∀ a (d : R → D a), Function.Injective d →
      ∀ z : R → Fin g, ∃ T : Finset (Fin (K a)), #T = t a ∧ ∀ k ∈ T, ∀ ρ, f a k (d ρ) = z ρ := by
  obtain ⟨f, hf, ok⟩ := h
  obtain ⟨code, hcode⟩ := hD.exists_embedding (hn.of_le hw fun a => (small a).2.1).cube fun a => by simpa using card a
  let task (a) : Fin (n a + 1) × Fin (n a + 1) × Fin (n a + 1) × Fin (2 * g + 1) :=
    (⟨K a, by have := small a; omega⟩, ⟨w a, by have := small a; omega⟩, ⟨t a, by have := small a; omega⟩,
      ⟨Fintype.card R, by omega⟩)
  obtain ⟨F, hF, shows⟩ :
      ∃ F : ∀ a, Fin (K a) → V (w a) → Fin g, PTime e F ∧ ∀ a, ShowsPatterns (Fintype.card R) (t a) (F a) := by
    refine ⟨fun a => f a (task a), PTime.app _ _ hf (show PTime e task by unfold task; ptime),
      fun a => ok a (task a) ?_⟩
    refine rare_unserved (ι := Fin (K a)) (Q := g ^ Fintype.card R) (T := Fintype.card R * (w a + g))
      (serves := fun (f : V (w a) → Fin g) (x : {d : Fin (Fintype.card R) → V (w a) // ∀ i j, d i = d j → i = j} ×
        (Fin (Fintype.card R) → Fin g)) => (fun i => f (x.1.1 i)) = x.2)
      (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne g))) (fun x => ?_) ?_ (by simpa using long a)
    · rw [pr_eq_of_unif (law_restrict fun i j => x.1.2 i j)]
      simp
    · rw [Fintype.card_prod, mul_comm (Fintype.card R), pow_mul, pow_add, mul_pow]
      exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans (by simp))
        (by simpa using Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := g)).le _)
  refine ⟨fun a k x => F a k (code a x), by ptime, fun a d inj z => ?_⟩
  let σ := Fintype.equivFin R
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq (shows a
    (⟨fun i => code a (d (σ.symm i)), fun _ _ same => σ.symm.injective (inj ((code a).injective same))⟩,
      fun i => z (σ.symm i)))
  exact ⟨T, size, fun k mem ρ => by simpa using congrFun (mem_filter.1 (sub mem)).2 (σ ρ)⟩

/-- Each index gets a partition of the K columns, such that parts of different partitions share t columns. -/
theorem HasPatterns.exists_parts (h : HasPatterns e n g) (hn : LogSize e n) (hD : Listed e D) (hw : PTime e w)
    (ht : PTime e t) (hK : PTime e K) (card : ∀ a, Fintype.card (D a) ≤ 2 ^ w a) (small : ∀ a, K a ≤ n a)
    (long : ∀ a, 4 * g ^ 2 * (w a + g + t a + 1) ≤ K a) : ∃ C : ∀ a, D a → Fin (K a) → Fin g, PTime e C ∧
      ∀ a i i', i ≠ i' → ∀ u v, ∃ T : Finset (Fin (K a)), #T = t a ∧ ∀ k ∈ T, C a i k = u ∧ C a i' k = v := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne g)
  obtain ⟨f, hf, shows⟩ := h.exists_maps Bool (by rw [Fintype.card_bool]; omega) hn hD hw ht hK card (fun a => by
      have := (Nat.le_mul_of_pos_left _ (by positivity)).trans (long a)
      have := small a
      omega)
    fun a => le_trans (by
      rw [Fintype.card_bool, show 4 * g ^ 2 * (w a + g + t a + 1) = 2 * g ^ 2 * (2 * (w a + g + t a + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)) (long a)
  refine ⟨fun a i k => f a k i, by ptime, fun a i i' ne u v => ?_⟩
  obtain ⟨T, size, values⟩ := shows a (cond · i i') (Bool.injective_iff.2 ne.symm) (cond · u v)
  exact ⟨T, size, fun k mem => ⟨values k mem true, values k mem false⟩⟩

end NoAdvice
