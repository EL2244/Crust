import MaxCutOneWay.Background.Spelling
import MaxCutOneWay.Sanity.Coins
import MerklePuzzles.Graphs.Cuts.Splitting
import MerklePuzzles.Sanity.MustRead

/-!
# The models cannot cheat

Nobody can prove the assumptions of the theorems. But with the bound `N / 7` in their place they are true, for the usual
reason: an algorithm has to look at its input. So nothing in the definitions lets a solver off for free.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Complexity Finset Filter

/-! ## A problem with many needles is not easy -/

def firstBit {Y : Type} [Written Y] (y : Y) : Bool := bitAt (wires y) 0

/-- Each bit of the input belongs to one place. For each place `0 < i < s`, changing its bits in the input `haystack`
can flip the first bit of the answer. -/
structure Needles (P : Problem) (s : ℕ) where
  valid : ∀ x, P.valid x
  place : ℕ → ℕ
  haystack : P.Input
  needle : ℕ → P.Input
  elsewhere : ∀ i p, place p ≠ i → bitAt (wires (needle i)) p = bitAt (wires haystack) p
  bit : Bool
  without : ∀ y, P.correct haystack y → firstBit y = bit
  flips : ∀ i ∈ Ico 1 s, ∀ y, P.correct (needle i) y → firstBit y ≠ bit

theorem readsAtMost_comp {X α β : Type} [Written X] {k : ℕ} {f : X → α} (h : ReadsAtMost k f) (g : α → β) :
    ReadsAtMost k fun x => g (f x) := fun x => (h x).imp fun _ h => ⟨h.1, fun x' agree => congrArg g (h.2 x' agree)⟩

namespace Needles
variable {P : Problem} {s k : ℕ} (h : Needles P s)

/-- `k` bits notice the needle at no more than `k` places. -/
theorem few_noticed {run : P.Input → Bool} (reads : ReadsAtMost k run) :
    #{i ∈ Ico 1 s | run (h.needle i) ≠ run h.haystack} ≤ k := by
  obtain ⟨read, small, settled⟩ := reads h.haystack
  refine (card_le_card (t := read.image h.place) fun i mem => ?_).trans (card_image_le.trans small)
  by_contra unread
  exact (mem_filter.1 mem).2 (settled _ fun p hp => h.elsewhere i p fun e => unread (mem_image.2 ⟨p, hp, e⟩))

variable {A : P.Input → Law P.Output} (solves : P.SolvedBy A)
include h solves

/-- A solver has to notice each needle with probability 1/3. Here `run ρ` is its first bit when its coins are `ρ`. -/
theorem must_read {Ω : Type} (μ : Law Ω) (run : Ω → P.Input → Bool) (reads : ∀ ρ, ReadsAtMost k (run ρ))
    (same : ∀ x, μ.map (run · x) = (A x).map firstBit) : s ≤ 3 * k + 1 := by
  have likely (x : P.Input) (E : Bool → Prop) (holds : ∀ y, P.correct x y → E (firstBit y)) :
      2 / 3 ≤ μ.pr fun ρ => E (run ρ x) :=
    ((solves x (h.valid x)).trans ((A x).pr_mono holds)).trans (congrArg (Law.pr · E) (same x)).ge
  have noticed (i : ℕ) (mem : i ∈ Ico 1 s) : 1 / 3 ≤ μ.pr fun ρ => run ρ (h.needle i) ≠ run ρ h.haystack :=
    calc 1 / 3 ≤ μ.pr fun ρ => run ρ h.haystack = h.bit ∧ run ρ (h.needle i) ≠ h.bit := by
          linarith [likely _ (· = h.bit) h.without, likely _ (· ≠ h.bit) (h.flips i mem),
            μ.le_pr_and (run · h.haystack = h.bit) (run · (h.needle i) ≠ h.bit)]
      _ ≤ _ := μ.pr_mono fun ρ ⟨without, flipped⟩ => without ▸ flipped
  have lower := sum_le_sum noticed
  rw [← μ.ex_card_filter, sum_const, Nat.card_Ico, nsmul_eq_mul] at lower
  have upper := lower.trans (μ.ex_le_const (c := k) fun ρ => Nat.cast_le.2 (h.few_noticed (reads ρ)))
  have : s - 1 ≤ 3 * k := Nat.cast_le (α := ℝ).1 (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  omega

/-- A gate reads at most two bits. -/
theorem needs_size {S : ℝ} (small : InSize A S) : s ≤ 6 * ⌊S⌋₊ + 4 := by
  obtain ⟨C, ⟨r, -, g, circuit, coins⟩, same⟩ := small
  have first : IsProj fun (y : BitString (Written.length P.Output)) (_ : Fin 1) => bitAt y 0 := .pi fun _ => by
    by_cases pos : 0 < Written.length P.Output
    · simpa only [bitAt, dite_eq_left pos] using IsProj.apply (⟨0, pos⟩ : Fin _)
    · simpa only [bitAt, dite_eq_right pos] using IsProj.const false
  have := h.must_read solves (unif _) (fun ρ x => bitAt (g (wires x, ρ)) 0)
    (fun ρ => readsAtMost_comp (readsAtMost_of_hasCirc (first.comp_circ circuit) ρ) (· 0))
    fun x => congrArg (Law.map · (bitAt · 0)) ((coins _).symm.trans (same x))
  omega

/-- A step reads at most one bit. -/
theorem needs_time {M : WordRAM.Machine} {N n t : ℕ}
    (runs : ∀ x, M.OutputsLaw (N :: n :: cells x) ((A x).map cells) t) : s ≤ 3 * t + 1 := by
  obtain ⟨w, word⟩ : ∃ w, ∀ x : P.Input, M.wordLength (N :: n :: cells x) = w :=
    ⟨_, (wordLength_cells M N n · h.haystack)⟩
  let first (output : List ℕ) : Bool := output.getD 0 0 = 1
  have spec (y : P.Output) : first (cells y) = firstBit y := by simp only [first, getD_cells]; simp [firstBit]
  refine h.must_read solves (unif (Fin t → Fin (2 ^ w)))
    (fun r x => first (M.program.run w (N :: n :: cells x) (List.ofFn fun i => (r i).val) t).output)
    (fun r => readsAtMost_comp (readsAtMost_run M.program w N n _ t) (first ·.output)) fun x => ?_
  have same := congrArg (Law.map · first) (runs x).2
  simp only [word, Law.map_map, spec] at same
  exact same

end Needles

/-- At all large lengths `N`, the problem needs more than `N / 7` gates, with or without coins, and as many steps. -/
def NeedsLinearCost (n : ℕ → ℕ) (P : ℕ → Problem) : Prop :=
  HardForCircuits P (· / 7) ∧ HardForRandomCircuits P (· / 7) ∧ HardForPrograms n P (· / 7)

theorem needsLinearCost_of_needles {P : ℕ → Problem} (h : ∀ N, Needles (P N) N) (n : ℕ → ℕ) : NeedsLinearCost n P := by
  have few : ∀ᶠ N : ℕ in atTop, 6 * ⌊(N / 7 : ℝ)⌋₊ + 4 < N := (eventually_gt_atTop 28).mono fun N large => by
    have : ⌊(N / 7 : ℝ)⌋₊ * 7 ≤ N := by
      exact_mod_cast (le_div_iff₀ (by norm_num)).1 (Nat.floor_le (show (0 : ℝ) ≤ N / 7 by positivity))
    omega
  have circuits : HardForRandomCircuits P (· / 7) :=
    few.mono fun N few A small solves => not_le.2 few ((h N).needs_size solves small)
  refine ⟨circuits.hardForCircuits fun N => (h N).valid, circuits, fun A ⟨M, runs⟩ => ?_⟩
  filter_upwards [runs, few] with N runs few solves
  have := (h N).needs_time (t := ⌊(N / 7 : ℝ)⌋₊) solves runs
  omega

/-! ## Cuts and cliques have many needles -/

/-- A bit of an array depends only on the entry to which it belongs. -/
theorem bitAt_array_congr {X : Type} [Written X] {m p : ℕ} {x x' : Fin m → X}
    (same : ∀ i : Fin m, p / Written.length X = i →
      bitAt (wires (x i)) (p % Written.length X) = bitAt (wires (x' i)) (p % Written.length X)) :
    bitAt (wires x) p = bitAt (wires x') p := by
  simp only [bitAt_array]
  exact dite_congr rfl (fun _ => same _ rfl) fun _ => rfl

/-- The graph whose only edge has weight 1 and joins the vertices 0 and `i`, if there is such a vertex. -/
def oneEdge (c₀ N i : ℕ) (u v : Fin N) : Long c₀ N :=
  ⟨if u.val = 0 ∧ v.val = i then 1 else 0, by have := Nat.two_pow_pos (N ^ c₀); rw [abs_le]; split_ifs <;> omega⟩

theorem maxCut_oneEdge {c₀ N i : ℕ} {m : ℤ} (mem : i ∈ Ico 1 N)
    (h : IsGreatest (Set.range (cutWeight c₀ N (oneEdge c₀ N i))) m) : m = 1 := by
  obtain ⟨pos, lt⟩ := mem_Ico.1 mem
  obtain ⟨⟨x, rfl⟩, greatest⟩ := h
  have cut (x : Fin N → Fin 2) : cutWeight c₀ N (oneEdge c₀ N i) x = if x ⟨0, by omega⟩ ≠ x ⟨i, lt⟩ then 1 else 0 :=
    .trans (congrArg pairSum (by funext u v; simp only [oneEdge]; split_ifs <;> rfl))
      (Cuts.pairSum_single pos lt fun u v => if x u ≠ x v then 1 else 0)
  exact le_antisymm (by rw [cut]; split_ifs <;> norm_num)
    (greatest ⟨fun u => if u.val = 0 then 0 else 1, by simp [cut, show i ≠ 0 by omega]⟩)

/-- One edge changes the largest weight of a cut from 0 to 1. -/
def maxCutNeedles (c₀ N : ℕ) : Needles (maxCut c₀ N) N where
  valid _ := trivial
  place p := p % Written.length (Fin N → Long c₀ N) / Written.length (Long c₀ N)
  haystack := oneEdge c₀ N N
  needle := oneEdge c₀ N
  elsewhere i p other := bitAt_array_congr (X := Fin N → Long c₀ N) fun u _ => bitAt_array_congr fun v place =>
    congrArg (fun z => bitAt (wires z) _) (Subtype.ext (if_congr (by omega) rfl rfl))
  bit := N * N * 2 ^ N ^ c₀ % 2 = 1
  without := fun (y : Bounded _) ⟨⟨x, empty⟩, _⟩ => by
    have zero : y.val = 0 := empty.symm.trans (by simp [cutWeight, pairSum, oneEdge, (Fin.is_lt _).ne])
    exact (bitAt_bounded y 0).trans (decide_eq_decide.2 (by omega))
  flips := fun i mem (y : Bounded _) correct same => by
    have one : y.val = 1 := maxCut_oneEdge mem correct
    have := decide_eq_decide.1 ((bitAt_bounded y 0).symm.trans same)
    omega

theorem maxCut_must_read (c₀ : ℕ) : NeedsLinearCost (2 ^ ·) (maxCut c₀) :=
  needsLinearCost_of_needles (maxCutNeedles c₀) _

/-- The edges between the first two parts have weight 1, unless they end in the vertex `i`. All others have weight 0. -/
def oneVertex (k c₀ n i : ℕ) : Weights k n (n ^ c₀) := fun p p' _ v =>
  ⟨if p.val = 0 ∧ p'.val = 1 then if v.val = i then 0 else 1 else 0, by
    have := Nat.pow_pos (n := c₀) v.pos; rw [abs_le]; split_ifs <;> omega⟩

theorem exists_clique_oneVertex {k c₀ n i : ℕ} (two : 2 ≤ k) :
    (∃ v, cliqueWeight (oneVertex k c₀ n i) v = 0) ↔ i < n := by
  have weight (v : Fin k → Fin n) : cliqueWeight (oneVertex k c₀ n i) v = if (v ⟨1, two⟩).val = i then 0 else 1 :=
    Cuts.pairSum_single one_pos two fun _ p' => if (v p').val = i then 0 else 1
  simp only [weight, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  exact ⟨fun ⟨v, eq⟩ => eq ▸ Fin.is_lt _, fun lt => ⟨fun _ => ⟨i, lt⟩, rfl⟩⟩

/-- The edges at one vertex decide whether there is a clique of weight zero. -/
def cliqueNeedles {k : ℕ} (two : 2 ≤ k) (c₀ n : ℕ) : Needles (zeroWeightClique k c₀ n) n where
  valid _ := trivial
  place p := p % Written.length (Fin k → Fin n → Fin n → Bounded (n ^ c₀)) %
    Written.length (Fin n → Fin n → Bounded (n ^ c₀)) % Written.length (Fin n → Bounded (n ^ c₀)) /
    Written.length (Bounded (n ^ c₀))
  haystack := oneVertex k c₀ n n
  needle := oneVertex k c₀ n
  elsewhere i p other := bitAt_array_congr (X := Fin k → Fin n → Fin n → Bounded (n ^ c₀)) fun _ _ =>
    bitAt_array_congr fun _ _ => bitAt_array_congr fun _ _ => bitAt_array_congr fun v place =>
      congrArg (fun z => bitAt (wires z) _) (Subtype.ext (if_congr .rfl (if_congr (by omega) rfl rfl) rfl))
  bit := false
  without (y : Bool) correct := (Bool.eq_false_iff (b := y)).2 fun yes =>
    lt_irrefl n ((exists_clique_oneVertex two).1 (Iff.mp correct yes))
  flips _ mem (y : Bool) correct (no : y = false) :=
    Bool.false_ne_true (no.symm.trans (Iff.mpr correct ((exists_clique_oneVertex two).2 (mem_Ico.1 mem).2)))

theorem zeroWeightClique_must_read {k : ℕ} (two : 2 ≤ k) (c₀ : ℕ) : NeedsLinearCost id (zeroWeightClique k c₀) :=
  needsLinearCost_of_needles (cliqueNeedles two c₀) _

end MaxCutOneWay
