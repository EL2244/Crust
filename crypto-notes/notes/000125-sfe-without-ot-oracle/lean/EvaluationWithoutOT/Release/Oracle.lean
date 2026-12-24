import EvaluationWithoutOT.Sessions.Oracle
import EvaluationWithoutOT.Background.Numbers
import Shared.LinearAlgebra.Growth

/-!
# The oracle that releases a tile gradually (Sections 2.2 and 7.1)

A session is a random function `x` from words to numbers of `B` bits. The roles take turns, and the one whose turn it is
may read `x w`, its tag for the word `w` so far. The first two entries of a word are the two inputs, each masked by such
a value. After them come `n` tags of each role. Given a complete word, `eval` reports whose tags are right, and if all
are, it unmasks the inputs and returns their tile.

In the paper, masks and tags belong to one key and take the header as an argument. Here they belong to the pair of keys.
-/

noncomputable section
namespace EvaluationWithoutOT
open Shared

/-- The oracle at one security parameter. -/
structure Release (Z : Type) where
  /-- The table. -/
  tile : ℕ → ℕ → Z
  /-- The number of bits in a tag. -/
  B : ℕ
  /-- The number of tags of each role. -/
  n : ℕ

namespace Release
variable {Z : Type} (E : Release Z) {j : Role} {w w' u : Word} {x y : Word → ℕ} {d : ℕ}

/-! ## Words -/

/-- The role that extends a word of length `k`. -/
def turn (k : ℕ) : Role := k % 2 = 0

/-- The position of the `i`-th entry of the role `j`. -/
def place (j : Role) (i : ℕ) : ℕ := 2 * i + (!j).toNat

@[simp] theorem turn_place (j : Role) (i : ℕ) : turn (place j i) = j := by cases j <;> simp [turn, place]

theorem place_bounds (j : Role) (i : ℕ) : 2 * i ≤ place j i ∧ place j i ≤ 2 * i + 1 := by cases j <;> simp [place]

/-- The words with at most `k` entries, all below `A`. -/
def wordsUpTo (A : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | k + 1 => insert [] ((Finset.range A ×ˢ wordsUpTo A k).image fun p => p.1 :: p.2)

theorem mem_wordsUpTo {A k : ℕ} (short : w.length ≤ k) (small : ∀ m ∈ w, m < A) : w ∈ wordsUpTo A k := by
  induction k generalizing w with
  | zero => simpa [wordsUpTo] using short
  | succ k ih =>
    cases w with
    | nil => exact Finset.mem_insert_self ..
    | cons m w =>
      exact Finset.mem_insert_of_mem <| Finset.mem_image.2 ⟨(m, w), Finset.mem_product.2
        ⟨Finset.mem_range.2 (small m (by simp)),
          ih (by simpa using short) fun a ha => small a (List.mem_cons_of_mem _ ha)⟩, rfl⟩

theorem card_wordsUpTo (A k : ℕ) : (wordsUpTo A k).card ≤ (A + 1) ^ k := by
  induction k with
  | zero => simp [wordsUpTo]
  | succ k ih =>
    refine (Finset.card_insert_le ..).trans ?_
    rw [pow_succ', Nat.succ_mul]
    refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Nat.pow_pos A.succ_pos)
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ ih

/-- The word has both masked inputs and all the tags. -/
def Complete (w : Word) : Prop := w.length = 2 * E.n + 2 ∧ ∀ m ∈ w, m < 2 ^ E.B

/-- The word without the last `d` tags of each role. -/
def stem (d : ℕ) (w : Word) : Word := w.take (2 * (E.n - d) + 2)

variable {E} in
theorem Complete.stem_eq (h : E.Complete w) (pre : E.stem d w <+: w') : E.stem d w' = E.stem d w := by
  obtain ⟨rest, rfl⟩ := pre
  exact List.take_left' (List.length_take_of_le (by have := h.1; omega))

/-! ## The service -/

/-- The `i`-th entry of the role `j` is its tag for the word before it. -/
def IsTag (j : Role) (w : Word) (x : Word → ℕ) (i : ℕ) : Prop := x (w.take (place j i)) = w.getD (place j i) 0

/-- All the tags of the role `j` are right. -/
def Authentic (j : Role) (w : Word) (x : Word → ℕ) : Prop := E.Complete w ∧ ∀ i, 0 < i → i ≤ E.n → IsTag j w x i

open Classical in
/-- The unmasked input of the role `j`, if all its tags are right. -/
def report (j : Role) (w : Word) (x : Word → ℕ) : Option ℕ :=
  if E.Authentic j w x then some (x (w.take (place j 0)) ^^^ w.getD (place j 0) 0) else none

inductive Request
  | tag (w : Word)
  | eval (w : Word)

def Request.word : Request → Word
  | .tag w | .eval w => w

inductive Reply (Z : Type)
  | refused
  | number (v : ℕ)
  | verdict (first second : Bool) (tile : Option Z)

/-- Equation (7.1). -/
def verdict (r : Role → Option ℕ) : Reply Z :=
  .verdict (r false).isSome (r true).isSome (Option.map₂ E.tile (r false) (r true))

open Classical in
/-- The reply to somebody who shows the secret keys of the roles `J`. -/
def serve (J : Set Role) : Request → (Word → ℕ) → Reply Z
  | .tag w, x => if w.length < 2 * E.n + 2 ∧ turn w.length ∈ J then .number (x w) else .refused
  | .eval w, x => E.verdict (E.report · w x)

def service : Service Word Request (Reply Z) where
  keys := 2 ^ (E.B * E.n)
  cells := wordsUpTo (2 ^ E.B) (2 * E.n + 2)
  cellLaw _ := uniformBelow (2 ^ E.B)
  serve := E.serve
  price _ := 0

/-- A report depends only on the cells of its own role along the word. -/
theorem report_congr (h : ∀ u, u <+: w → u.length < 2 * E.n + 2 → turn u.length = j → x u = y u) :
    E.report j w x = E.report j w y := by
  by_cases complete : E.Complete w
  · have same (i : ℕ) (hi : i ≤ E.n) : x (w.take (place j i)) = y (w.take (place j i)) := by
      have := place_bounds j i
      have len : (w.take (place j i)).length = place j i := List.length_take_of_le (by have := complete.1; omega)
      exact h _ (List.take_prefix ..) (by omega) (by rw [len, turn_place])
    have : E.Authentic j w x ↔ E.Authentic j w y :=
      and_congr_right fun _ => forall₂_congr fun i _ => forall_congr' fun hi => by rw [IsTag, IsTag, same i hi]
    rw [report, report, propext this, same 0 (Nat.zero_le _)]
  · rw [report, report, ite_eq_right fun h => complete h.1, ite_eq_right fun h => complete h.1]

theorem lt_of_mem_support (h : x ∈ E.service.sessionLaw.support) (u : Word) : x u < 2 ^ E.B := by
  have : x u ∈ (E.service.sessionLaw.map (· u)).support := Law.mem_support_map.2 ⟨x, h, rfl⟩
  by_cases hu : u ∈ E.service.cells
  · rw [Service.sessionLaw, randomCells_map_of_mem _ hu] at this
    exact (mem_support_uniformBelow (Nat.two_pow_pos _)).1 this
  · rw [Service.sessionLaw, randomCells_map_of_notMem _ hu, Law.support_pure, Finset.mem_singleton] at this
    exact this ▸ Nat.two_pow_pos _

/-- **Each missing tag multiplies the work by `2 ^ B`.** Whoever knows nothing about the last `d` tags of a role has to
guess them all. -/
theorem pr_authentic_le (hd : d ≤ E.n) {P : (Word → ℕ) → Prop}
    (ignores : E.Complete w → ∀ x y, (∀ u, ¬(turn u.length = j ∧ E.stem d w <+: u) → x u = y u) → P x → P y) :
    (E.service.sessionLaw.pr fun x => P x ∧ E.Authentic j w x) ≤ E.service.sessionLaw.pr P / 2 ^ (E.B * d) := by
  by_cases complete : E.Complete w
  swap
  · rw [Law.pr_eq_zero _ fun x h => complete h.2.1]
    positivity
  have indep : IndepCells E.service.sessionLaw := indepCells_randomCells _ _
  have len (i : ℕ) : (w.take (place j (E.n - i))).length = place j (E.n - i) :=
    List.length_take_of_le (by have := complete.1; have := place_bounds j (E.n - i); omega)
  -- Each of these tags is a uniform cell of its own, and `P` looks at none of them.
  have one (i : ℕ) : E.service.sessionLaw.pr (IsTag j w · (E.n - i)) ≤ 1 / 2 ^ E.B := by
    have cell : w.take (place j (E.n - i)) ∈ E.service.cells :=
      mem_wordsUpTo ((List.length_take_le' ..).trans complete.1.le) fun m hm => complete.2 m (List.mem_of_mem_take hm)
    refine (congrArg (Law.pr · (· = w.getD (place j (E.n - i)) 0))
      (randomCells_map_of_mem E.service.cellLaw cell)).trans_le ?_
    exact_mod_cast pr_uniformBelow_eq_le (Nat.two_pow_pos E.B) (w.getD (place j (E.n - i)) 0)
  calc _ ≤ E.service.sessionLaw.pr fun x => (∀ i ∈ Finset.range d, IsTag j w x (E.n - i)) ∧ P x :=
        Law.pr_mono _ fun x h => ⟨fun i hi => h.2.2 _ (by have := Finset.mem_range.1 hi; omega) (Nat.sub_le ..), h.1⟩
    _ = (E.service.sessionLaw.pr fun x => ∀ i ∈ Finset.range d, IsTag j w x (E.n - i)) * E.service.sessionLaw.pr P := by
      refine indep.pr_and (T := {u : Word | turn u.length = j ∧ E.stem d w <+: u})
        (fun x y e => propext (forall₂_congr fun i hi => ?_))
        fun x y e => propext ⟨ignores complete x y e, ignores complete y x fun u hu => (e u hu).symm⟩
      have := And.intro (Finset.mem_range.1 hi) (place_bounds j (E.n - i))
      rw [IsTag, IsTag, e _ ⟨by rw [len, turn_place], List.take_prefix_take_left (by omega)⟩]
    _ = (∏ i ∈ Finset.range d, E.service.sessionLaw.pr (IsTag j w · (E.n - i))) * E.service.sessionLaw.pr P := by
      refine congrArg (· * _) (indep.pr_forall _ (T := fun i => {w.take (place j (E.n - i))})
        (fun i _ x y e => congrArg (· = _) (e _ rfl)) fun i hi k hk u ei ek => ?_)
      have := congrArg List.length (Eq.trans (Eq.symm ei) ek)
      rw [len, len, place, place] at this
      rw [Finset.mem_range] at hi hk
      omega
    _ ≤ (∏ _i ∈ Finset.range d, (1 / 2 ^ E.B : ℝ)) * E.service.sessionLaw.pr P := by gcongr; exact one _
    _ = _ := by simp [pow_mul, inv_mul_eq_div]

theorem polySize {E : ℕ → Release Z} (hB : PolyBounded fun κ => (E κ).B) (hn : PolyBounded fun κ => (E κ).n) :
    PolySize fun κ => (E κ).service := by
  refine ⟨fun κ => ((E κ).B + 1) * (2 * (E κ).n + 2), by fun_prop, fun κ => ?_⟩
  dsimp only
  generalize E κ = E
  refine ⟨Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul (by omega) (by omega)), (card_wordsUpTo ..).trans ?_,
    fun a _ v hv => ?_, fun r => ⟨(Finset.range (2 * E.n + 2)).image (r.word.take ·), ?_, fun J x y e => ?_⟩⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_lt_pow_succ Nat.one_lt_two) _
  · exact ((mem_support_uniformBelow (Nat.two_pow_pos E.B)).1 hv).le.trans
      (Nat.pow_le_pow_right Nat.two_pos ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))
  · exact Finset.card_image_le.trans ((Finset.card_range _).le.trans (Nat.le_mul_of_pos_left _ E.B.succ_pos))
  · have same (u : Word) (pre : u <+: r.word) (short : u.length < 2 * E.n + 2) : x u = y u :=
      e u (Finset.mem_image.2 ⟨u.length, Finset.mem_range.2 short, (List.prefix_iff_eq_take.1 pre).symm⟩)
    cases r with
    | tag w =>
      simp only [service, serve]
      split_ifs with h
      exacts [congrArg _ (same w (List.prefix_refl w) h.1), rfl]
    | eval w =>
      simp only [service, serve]
      exact congrArg E.verdict (funext fun j => E.report_congr fun u pre short _ => same u pre short)

end Release
end EvaluationWithoutOT
