import NikeParties.Basic.Reads
import NikeParties.Basic.RandomTable

/-!
# Nobody names a public key by luck (Section 6.1)

Once the short private keys have been tried, the public key of an unread private key is too long to be guessed, or to
coincide with another. This is all that the attack needs to know about the oracle, apart from the independence of its
values.
-/

noncomputable section

namespace NikeParties

open Cryptography (QueryAlg Agrees Possible given)
open Cryptography.QueryAlg

variable {α : Type} {k n : ℕ} {μ : Law Table} {fixed : View} {ε : ℝ} {T : Table}

/-- The points to which a partial oracle assigns values. -/
def dom (v : View) : Set Point := {p | ∃ w, (p, w) ∈ v}

/-- The sets that can have a secret. The empty string is not a public key. -/
def Valid (k : ℕ) (Y : Finset Word) : Prop := Y.card ≤ k ∧ [] ∉ Y

/-- What the attack uses about the distribution of the oracle. -/
structure IsIdeal (k : ℕ) (μ : Law Table) (fixed : View) (ε : ℝ) : Prop where
  product : IsProduct μ
  agrees : ∀ T ∈ μ.support, Agrees T fixed
  blank : ∀ T ∈ μ.support, ∀ Y, ¬Valid k Y → T (.f Y) = []
  /-- A given string is unlikely to be the public key of any private key outside `fixed`. -/
  sparse : ∀ y ≠ [], (μ.pr fun T => ∃ x, .g x ∉ dom fixed ∧ T (.g x) = y) ≤ ε

theorem IsIdeal.nonneg (h : IsIdeal k μ fixed ε) : 0 ≤ ε := (μ.pr_nonneg _).trans (h.sparse [true] nofun)

/-- The ideal key exchange is of this kind, given any partial oracle that contains the short private keys. -/
theorem isIdeal_given {L : ℕ} (h : Possible (randomTable k L) fixed)
    (short : ∀ x : Word, x.length < n → .g x ∈ dom fixed) :
    IsIdeal k (given (randomTable k L) fixed) fixed (1 / 2 ^ n) where
  product := (isProduct_randomTable k L).given h
  agrees _ hT := (h.mem_support.1 hT).2
  blank T hT Y invalid := by
    obtain ⟨outside, inside⟩ := mem_support_randomTable.1 (h.mem_support.1 hT).1
    by_cases mem : .f Y ∈ points k L
    · obtain ⟨-, -, -, few⟩ := f_mem_points.1 mem
      exact List.eq_nil_of_length_eq_zero
        ((inside _ mem).trans (width_f (w := []) mem (not_not.1 fun h => invalid ⟨few, h⟩)))
    · exact outside _ mem
  sparse y hy := by
    refine ((isProduct_randomTable k L).pr_given h fun T T' same => ?_).trans_le ?_
    · exact exists_congr fun x => and_congr_right fun free => by rw [same _ (by simpa [dom] using free)]
    let l := y.length / 3
    let keys := (words l).filter fun _ => n ≤ l ∧ l ≤ L
    calc _ ≤ (randomTable k L).pr fun T => ∃ x ∈ keys, T (.g x) = y := by
          refine Law.pr_mono_support _ fun T hT ⟨x, free, hx⟩ => ?_
          obtain ⟨outside, inside⟩ := mem_support_randomTable.1 hT
          have mem : .g x ∈ points k L := not_not.1 fun h => hy (hx ▸ outside _ h)
          have : y.length = 3 * x.length := hx ▸ inside _ mem
          have := g_mem_points.1 mem
          have := mt (short x) free
          exact ⟨x, Finset.mem_filter.2 ⟨mem_words.2 (by omega), by omega⟩, hx⟩
      _ ≤ keys.card * (1 / 2 ^ (l + n)) := Law.pr_exists_mem_le_card_mul _ _ fun x hx => by
          obtain ⟨length, long, within⟩ := Finset.mem_filter.1 hx
          rw [mem_words] at length
          rw [← Law.mass_map, randomTable_map_apply (g_mem_points.2 (by omega)), mass_randomWord, Point.width]
          split_ifs
          · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
          · positivity
      _ ≤ 2 ^ l * (1 / 2 ^ (l + n)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le ..).trans_eq (card_words l))
            (by positivity)
      _ = 1 / 2 ^ n := by rw [pow_add]; field_simp

open Classical in
/-- The public keys that are named when the point `p` is read and has the value `w`. -/
def names (k : ℕ) (p : Point) (w : Word) : Finset Word :=
  let Y := match p with
    | .g _ => {w}
    | .f Y => Y
  if Valid k Y then Y else ∅

theorem valid_names (k : ℕ) (p : Point) (w : Word) : Valid k (names k p w) := by
  unfold names
  dsimp only
  split_ifs with h
  exacts [h, by simp [Valid]]

/-- Someone who knows the points `S`, and then reads the points of the list, names the public key of a private key that
is still unread. -/
def Guesses (k : ℕ) (T : Table) : Set Point → List Point → Prop
  | _, [] => False
  | S, p :: rest => (∃ x, .g x ∉ insert p S ∧ T (.g x) ∈ names k p (T p)) ∨ Guesses k T (insert p S) rest

/-- If two new private keys have the same public key, then reading the first was a guess of the second. -/
theorem guesses_of_collision (hk : k ≠ 0) {S : Set Point} {l : List Point} {x x' : Word} (ne : x ≠ x')
    (hx : .g x ∈ l ∧ .g x ∉ S) (hx' : .g x' ∈ l ∧ .g x' ∉ S) (same : T (.g x) = T (.g x')) (proper : T (.g x) ≠ []) :
    Guesses k T S l := by
  have valid : Valid k {T (.g x)} := ⟨Nat.pos_of_ne_zero hk, by simpa using proper⟩
  induction l generalizing S with
  | nil => exact absurd hx.1 List.not_mem_nil
  | cons p l ih =>
    by_cases first : .g x = p
    · exact .inl ⟨x', by simp [← first, ne.symm, hx'.2], by simp [← first, names, ← same, valid]⟩
    by_cases second : .g x' = p
    · exact .inl ⟨x, by simp [← second, ne, hx.2], by simp [← second, names, ← same, valid]⟩
    exact .inr (ih (by simpa [first] using hx) (by simpa [second] using hx'))

/-- **Lemma 6.3, for Guess and Collide.** An algorithm that reads `n` points is unlikely to guess. It may depend on
anything that has been read before. -/
theorem IsIdeal.pr_guesses_le (hμ : IsIdeal k μ fixed ε) {S : Table → Set Point} {B : Table → QueryAlg Point Word α}
    (hS : IsStoppingSet S) (known : ∀ T, dom fixed ⊆ S T) (hB : Determines S B) (few : ∀ T, (B T).AtMost n) :
    (μ.pr fun T => Guesses k T (S T) ((B T).asked T)) ≤ n * (k * ε) := by
  induction n generalizing S B with
  | zero => simp [fun T => List.eq_nil_of_length_eq_zero (Nat.le_zero.1 ((few T).length_le T)), Guesses]
  | succ n ih =>
    -- We may assume that the algorithm does read a first point.
    have split (A : QueryAlg Point Word α) : ∃ p, ∃ next : Word → QueryAlg Point Word α,
        (A.AtMost (n + 1) → ∀ w, (next w).AtMost n) ∧
        ∀ T S, Guesses k T S (A.asked T) → Guesses k T S (p :: (next (T p)).asked T) := by
      cases A with
      | ret a => exact ⟨.g [], fun _ => ret a, by simp, fun _ _ => False.elim⟩
      | ask p next => exact ⟨p, next, id, fun _ _ => id⟩
    choose first next fewer split using split
    let S' (T) := insert (first (B T)) (S T)
    have hB' : Determines S' B := hB.mono fun _ => Set.subset_insert ..
    have hS' : IsStoppingSet S' := fun T T' same => by simp only [S', hB' same, hS fun p hp => same p (.inr hp)]
    have value : Determines S' fun T => T (first (B T)) := fun T T' same => by
      simpa only [hB' same] using same _ (.inl rfl)
    have later := ih hS' (fun T => (known T).trans (Set.subset_insert ..)) ((hB'.pair value).comp fun a => next a.1 a.2)
      fun T => fewer _ (few T) _
    have now : (μ.pr fun T => ∃ x, .g x ∉ S' T ∧ T (.g x) ∈ names k (first (B T)) (T (first (B T)))) ≤ k * ε := by
      refine (hμ.product.pr_resample hS' (hS'.pair ((hB'.pair value).comp fun a => names k (first a.1) a.2))
        fun a T => ∃ x, .g x ∉ a.1 ∧ T (.g x) ∈ a.2).trans_le (μ.ex_le_const fun T => ?_)
      obtain ⟨card, proper⟩ := valid_names k (first (B T)) (T (first (B T)))
      refine le_trans ?_ ((μ.pr_exists_mem_le_card_mul _ fun y hy => hμ.sparse y (ne_of_mem_of_not_mem hy proper)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) hμ.nonneg))
      exact μ.pr_mono fun T' ⟨x, unread, named⟩ =>
        ⟨_, named, x, fun h => unread (.inr (known T h)), (splice_of_notMem unread).symm⟩
    exact ((μ.pr_le_add fun T => split (B T) T (S T)).trans (add_le_add now later)).trans_eq (by push_cast; ring)

end NikeParties
