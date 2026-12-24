import MerklePuzzles.Cost.Growth
import MerklePuzzles.Definitions.Problems
import MerklePuzzles.Models.Writing
import Shared.Probability.Basic

/-!
# The models cannot cheat

The assumptions of the theorems say that 3SUM has no cheap algorithm. Nobody can prove this for an exponent above 1, but
below 1 it is true in both of our models, for the usual reason: an algorithm has to look at most of its input.
-/

noncomputable section
namespace MerklePuzzles
open Complexity Finset Filter

/-! ## A needle in a haystack -/

/-- On every input, the value of `f` is settled by at most `k` bits. -/
def ReadsAtMost {X α : Type} [Written X] (k : ℕ) (f : X → α) : Prop :=
  ∀ x, ∃ R : Finset ℕ, #R ≤ k ∧ ∀ x', (∀ p ∈ R, bitAt (wires x') p = bitAt (wires x) p) → f x' = f x

/-- The first list consists of ones, with a zero at the place `i` if `i < N`. The other lists are zero. -/
def needle (c N i : ℕ) : Fin 3 → Fin N → Bounded (N ^ c) := fun t j =>
  if t = 0 ∧ j.val ≠ i then ⟨1, by exact_mod_cast Nat.one_le_pow c N j.pos⟩ else ⟨0, Int.natCast_nonneg _⟩

theorem needle_correct {c N i : ℕ} {b : Bool} (h : (threeSum c N).correct (needle c N i) b) : b = decide (i < N) := by
  refine Bool.eq_iff_iff.2 (Iff.trans h ⟨fun ⟨j, _, _, zero⟩ => ?_, fun lt => ?_⟩)
  · by_cases same : j.val = i
    · exact decide_eq_true (same ▸ j.2)
    · simp [needle, same] at zero
  · have lt := of_decide_eq_true lt
    exact ⟨⟨i, lt⟩, ⟨i, lt⟩, ⟨i, lt⟩, by simp [needle]⟩

/-- Each bit of the input belongs to one place. So `k` bits notice the needle at no more than `k` places. -/
theorem ReadsAtMost.card_noticed {c N k : ℕ} {α : Type} [DecidableEq α] {f : (Fin 3 → Fin N → Bounded (N ^ c)) → α}
    (reads : ReadsAtMost k f) : #{i ∈ range N | f (needle c N i) ≠ f (needle c N N)} ≤ k := by
  obtain ⟨R, small, settled⟩ := reads (needle c N N)
  let place (p : ℕ) : ℕ := p % Written.length (Fin N → Bounded (N ^ c)) / Written.length (Bounded (N ^ c))
  refine (card_le_card (t := R.image place) fun i hi => ?_).trans (card_image_le.trans small)
  refine by_contra fun unread => (mem_filter.1 hi).2 (settled _ fun p hp => ?_)
  have other : place p ≠ i := fun e => unread (mem_image.2 ⟨p, hp, e⟩)
  simp only [bitAt_array]
  refine dite_congr rfl (fun _ => dite_congr rfl (fun lt => ?_) fun _ => rfl) fun _ => rfl
  exact congrArg (fun z => bitAt (wires z) _) (if_congr (and_congr_right' (iff_of_true other lt.ne)) rfl rfl)

/-- A randomized algorithm for 3SUM reads at least `N / 3` bits, since at every place it has to notice the needle with
probability 1/3. Here `run ρ` is the algorithm with the coins `ρ`, and `code` is how it writes its answer. -/
theorem threeSum_must_read {c N k : ℕ} {Ω α : Type} {μ : Law Ω} {code : Bool → α} (distinct : code false ≠ code true)
    {A : (Fin 3 → Fin N → Bounded (N ^ c)) → Law Bool} (solves : (threeSum c N).SolvedBy A)
    {run : Ω → (Fin 3 → Fin N → Bounded (N ^ c)) → α} (same : ∀ x, μ.map (run · x) = (A x).map code)
    (reads : ∀ ρ, ReadsAtMost k (run ρ)) : N ≤ 3 * k := by
  classical
  have likely (i : ℕ) : 2 / 3 ≤ μ.pr fun ρ => run ρ (needle c N i) = code (decide (i < N)) :=
    ((solves _ trivial).trans ((A _).pr_mono fun b h => congrArg code (needle_correct h))).trans
      (congrArg (Law.pr · (· = code (decide (i < N)))) (same _)).ge
  have notices (i : ℕ) (hi : i ∈ range N) : 1 / 3 ≤ μ.pr fun ρ => run ρ (needle c N i) ≠ run ρ (needle c N N) := by
    have yes := likely i
    have no := likely N
    simp only [mem_range.1 hi, lt_irrefl, decide_true, decide_false] at yes no
    have := μ.pr_le_add (E := fun ρ => run ρ (needle c N i) = code true)
      (F := fun ρ => run ρ (needle c N i) ≠ run ρ (needle c N N)) (G := fun ρ => ¬ run ρ (needle c N N) = code false)
      fun ρ h => not_and_or.1 fun ⟨e, no⟩ => distinct (no.symm.trans (e.symm.trans h))
    linarith [μ.pr_not fun ρ => run ρ (needle c N N) = code false]
  have lower := sum_le_sum notices
  rw [← μ.ex_card_filter, sum_const, card_range, nsmul_eq_mul] at lower
  have upper := lower.trans (μ.ex_le_const (c := k) fun ρ => Nat.cast_le.2 (reads ρ).card_noticed)
  exact_mod_cast (by linarith : (N : ℝ) ≤ 3 * k)

/-! ## Cheap algorithms read little -/

/-- A circuit with `s` gates and one output reads at most `2 s + 1` bits. -/
theorem readsAtMost_of_hasCirc {X : Type} [Written X] {r s : ℕ}
    {g : BitString (Written.length X) × Cryptography.Str r → BitString 1} (h : HasCirc g s) (ρ : Cryptography.Str r) :
    ReadsAtMost (2 * s + 1) fun x : X => g (wires x, ρ) := by
  intro x
  -- The bits in `R` settle the value of the wire `w`.
  let Settled (R : Finset ℕ) (w : _ → F2) :=
    ∀ x' : X, (∀ p ∈ R, bitAt (wires x') p = bitAt (wires x) p) → w (wires x', ρ) = w (wires x, ρ)
  have mono {R R' w} (h : Settled R w) (le : R ⊆ R') : Settled R' w := fun x' agree => h x' fun p hp => agree p (le hp)
  have read {R w} (h : w ∈ inputs _ ∨ Settled R w) : ∃ p, Settled (insert p R) w := by
    rcases h with (⟨⟨i, u⟩ | i, rfl⟩ | ⟨c, rfl⟩) | h
    · exact ⟨i, fun x' agree => congrArg (bit u) (by simpa using agree i (mem_insert_self ..))⟩
    exacts [⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩, ⟨0, mono h (subset_insert ..)⟩]
  -- Each gate reads at most two new bits,
  obtain ⟨n, le, S, gates, output⟩ := h
  obtain ⟨R, small, all⟩ : ∃ R : Finset ℕ, #R ≤ 2 * n ∧ ∀ w ∈ S, w ∈ inputs _ ∨ Settled R w := by
    clear le output
    induction gates with
    | start => exact ⟨∅, le_rfl, fun _ => .inl⟩
    | gate op _ ha hb ih =>
      obtain ⟨R, small, all⟩ := ih
      obtain ⟨p, left⟩ := read (all _ ha)
      obtain ⟨q, right⟩ := read ((all _ hb).imp_right (mono · (subset_insert p R)))
      refine ⟨insert q (insert p R), by have := card_insert_le p R; have := card_insert_le q (insert p R); omega, ?_⟩
      rintro w (rfl | hw)
      · exact .inr fun x' agree => congrArg₂ op (mono left (subset_insert ..) x' agree) (right x' agree)
      · exact (all w hw).imp_right (mono · ((subset_insert ..).trans (subset_insert ..)))
  -- and the output may be a bit that no gate has read.
  obtain ⟨p, settled⟩ := read (all _ (output ⟨0, ()⟩))
  refine ⟨insert p R, by have := card_insert_le p R; omega, fun x' agree => funext fun j => ?_⟩
  have injective : ∀ a b : Bool, (if a then 1 else 0 : F2) = (if b then 1 else 0) → a = b := by decide
  exact Subsingleton.elim 0 j ▸ injective _ _ (settled x' agree)

theorem getD_cells {X : Type} [Written X] (x : X) (p : ℕ) : (cells x).getD p 0 = (bitAt (wires x) p).toNat := by
  rw [bitAt_wires, cells, List.getD_eq_getElem?_getD, List.getElem?_map, Vector.getElem?_toList]
  cases (write x)[p]? <;> rfl

/-- One instruction reads at most one bit. -/
theorem exec_reads_one {X : Type} [Written X] {w : ℕ} (a b : ℕ) (x : X) (c : WordRAM.Config w) (i : WordRAM.Instr) :
    ∃ q, ∀ x' : X, bitAt (wires x') q = bitAt (wires x) q →
      i.exec (a :: b :: cells x') c = i.exec (a :: b :: cells x) c := by
  cases i
  case input d v =>
    refine ⟨(c.reg v).toNat - 2, fun x' same => congrArg (fun z => c.assign d (.ofNat w z)) ?_⟩
    generalize (c.reg v).toNat = k at same
    rcases k with _ | _ | k
    exacts [rfl, rfl, (getD_cells x' k).trans ((congrArg _ same).trans (getD_cells x k).symm)]
  case length d => exact ⟨0, fun _ _ => by simp [WordRAM.Instr.exec, cells]⟩
  all_goals exact ⟨0, fun _ _ => rfl⟩

/-- In `t` steps a program reads at most `t` bits. -/
theorem readsAtMost_run {X : Type} [Written X] (p : WordRAM.Program) (w a b : ℕ) (r : List ℕ) (t : ℕ) :
    ReadsAtMost t fun x : X => p.run w (a :: b :: cells x) r t := by
  intro x
  induction t with
  | zero => exact ⟨∅, le_rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨R, small, settled⟩ := ih
    dsimp only at settled
    rcases next : p[(p.run w (a :: b :: cells x) r t).pc]? with _ | i
    · exact ⟨R, by omega, fun x' agree => by simp only [WordRAM.Program.run, settled x' agree, next]⟩
    · obtain ⟨q, same⟩ := exec_reads_one a b x (p.run w (a :: b :: cells x) r t) i
      refine ⟨insert q R, (card_insert_le ..).trans (by omega), fun x' agree => ?_⟩
      simp only [WordRAM.Program.run, settled x' fun p hp => agree p (mem_insert_of_mem hp), next]
      exact same x' (agree q (mem_insert_self ..))

/-- The length of a word reveals nothing about the input. -/
theorem wordLength_cells {X : Type} [Written X] (machine : WordRAM.Machine) (a b : ℕ) (x y : X) :
    machine.wordLength (a :: b :: cells x) = machine.wordLength (a :: b :: cells y) := by
  have bits (l : List Bool) (k : ℕ) : (l.map Bool.toNat).foldr max (k + 1) = k + 1 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have := b.toNat_le
      rw [List.map_cons, List.foldr_cons, ih]
      omega
  simp only [WordRAM.Machine.wordLength, WordRAM.scale, cells, List.foldr_cons, List.length_cons, bits, List.length_map,
    Vector.length_toList]

/-! ## The lower bounds -/

/-- A circuit for 3SUM has at least about `N / 6` gates. -/
theorem threeSum_needs_size {c N : ℕ} {S : ℝ} {A} (solves : (threeSum c N).SolvedBy A) (h : InSize A S) :
    N ≤ 6 * ⌊S⌋₊ + 3 := by
  obtain ⟨C, ⟨r, -, g, circuit, hg⟩, hC⟩ := h
  have := threeSum_must_read (code := wires) (fun e => Bool.false_ne_true (congrArg (bitAt · 0) e)) solves
    (run := fun ρ x => g (wires x, ρ)) (fun x => (hg _).symm.trans (hC x)) (readsAtMost_of_hasCirc circuit)
  omega

/-- A program for 3SUM takes at least `N / 3` steps. -/
theorem threeSum_needs_time {c : ℕ} {T : ℕ → ℝ} {A : ∀ N, (threeSum c N).Input → Law (threeSum c N).Output}
    (h : InTime id A T) : ∀ᶠ N in atTop, (threeSum c N).SolvedBy (A N) → N ≤ 3 * ⌊T N⌋₊ := by
  obtain ⟨machine, h⟩ := h
  filter_upwards [h] with N h solves
  obtain ⟨w, word⟩ : ∃ w, ∀ x : Fin 3 → Fin N → Bounded (N ^ c), w = machine.wordLength (N :: N :: cells x) :=
    ⟨_, wordLength_cells machine N N (needle c N 0)⟩
  refine threeSum_must_read (code := cells) (by decide) solves (μ := unif (Fin ⌊T N⌋₊ → Fin (2 ^ w)))
    (run := fun r x => (machine.program.run w (N :: N :: cells x) (List.ofFn fun i => (r i).val) ⌊T N⌋₊).output)
    (fun x => ?_) fun r x => ?_
  · exact (congrArg (machine.program.outputLaw · _ _) (word x)).trans (h x).2
  · obtain ⟨R, small, settled⟩ := readsAtMost_run machine.program w N N (List.ofFn fun i => (r i).val) ⌊T N⌋₊ x
    exact ⟨R, small, fun x' agree => congrArg _ (settled x' agree)⟩

/-- **Below the exponent 1 the assumption holds,** in both models, in the form that `SecureUnder` uses. -/
theorem threeSum_hard_below_one (c : ℕ) {τ : ℝ} (lt : τ < 1) :
    (∀ᶠ N : ℕ in atTop, ¬ ∃ A, InSize A ((N : ℝ) ^ τ) ∧ (threeSum c N).SolvedBy A) ∧
    ∀ A : ∀ N, (threeSum c N).Input → Law (threeSum c N).Output,
      InTime id A (fun N => (N : ℝ) ^ τ) → ∀ᶠ N in atTop, ¬ (threeSum c N).SolvedBy (A N) := by
  have sublinear : ∀ᶠ N : ℕ in atTop, 6 * ⌊(N : ℝ) ^ τ⌋₊ + 3 < N := by
    filter_upwards [@eventually_mul_rpow_le .polynomial _ _ 12 lt, eventually_ge_atTop 7]
    intro N (small : 12 * (N : ℝ) ^ τ ≤ (N : ℝ) ^ (1 : ℝ)) large
    rw [Real.rpow_one] at small
    have floor := Nat.floor_le (show 0 ≤ (N : ℝ) ^ τ by positivity)
    have : 12 * ⌊(N : ℝ) ^ τ⌋₊ ≤ N := by exact_mod_cast (by linarith : 12 * (⌊(N : ℝ) ^ τ⌋₊ : ℝ) ≤ N)
    omega
  refine ⟨sublinear.mono fun N lt ⟨A, size, solves⟩ => not_le.2 lt (threeSum_needs_size solves size), fun A time => ?_⟩
  filter_upwards [sublinear, threeSum_needs_time time] with N lt needs solves
  have := needs solves
  omega

end MerklePuzzles
