import SemiHonest.NoOracle.Prefixes
import SemiHonest.Background.Security

/-!
# What a perfectly private protocol can say

Suppose that the messages so far have the same distribution on all the cells of a rectangle. If the next one is Alice's, then its
distribution depends only on the row, and privacy makes it the same for any two rows that hold adjacent cells. So even a random
message tells two rows apart only if a safe cut does. This is the argument of Kushilevitz and Beaver.
-/

noncomputable section
namespace SemiHonest
open Classical

variable {X Y M O α : Type} {f : X → Y → O} {I I' : Set X} {J J' : Set Y}

/-- No safe cut of the rectangle `I × J` separates two of its rows in `I'`. The rows on one side of the cut are `S`. -/
structure Linked (f : X → Y → O) (I : Set X) (J : Set Y) (I' : Set X) : Prop where
  subset : I' ⊆ I
  together : ∀ S : X → Prop, (∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, f x y = f x' y → S x → S x') → ∀ x ∈ I', ∀ x' ∈ I', S x → S x'

def ConstantOn (g : X → Y → α) (I : Set X) (J : Set Y) : Prop := ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ y' ∈ J, g x y = g x' y'

theorem ConstantOn.flip {g : X → Y → α} (h : ConstantOn g I J) : ConstantOn (flip g) J I :=
  fun y hy y' hy' x hx x' hx' => h x hx x' hx' y hy y' hy'

/-- Whatever is the same for adjacent cells, and depends only on the row, is the same for linked rows. -/
theorem Linked.constantOn (h : Linked f I J I') (sub : J' ⊆ J) {g : X → Y → α}
    (adjacent : ∀ x x' y, f x y = f x' y → g x y = g x' y) (row : ∀ x ∈ I, ∀ y ∈ J, ∀ y' ∈ J, g x y = g x y') :
    ConstantOn g I' J' := by
  intro x hx x' hx' y hy y' hy'
  rw [row x' (h.subset hx') y' (sub hy') y (sub hy)]
  refine h.together (fun a => g x y = g a y) (fun a ha a' ha' b hb equal same => ?_) x hx x' hx' rfl
  rw [same, row a ha y (sub hy) b hb, adjacent a a' b equal, row a' ha' b hb y (sub hy)]

namespace Transcripts
variable (T : Transcripts X Y M)

/-- The probability that the transcript starts with `w`. -/
def starts (w : List M) (x : X) (y : Y) : ℝ := (T.law x y).pr (w <+: ·)

/-- A message says nothing new about the input of its receiver. -/
theorem starts_snoc {w : List M} (m : M) (le : (w ++ [m]).length ≤ T.length) :
    (∀ x x' y, T.starts w x y = T.starts w x' y → T.starts (w ++ [m]) x y = T.starts (w ++ [m]) x' y) ∨
      ∀ x y y', T.starts w x y = T.starts w x y' → T.starts (w ++ [m]) x y = T.starts (w ++ [m]) x y' := by
  have never (x y) (h : T.starts w x y = 0) : T.starts (w ++ [m]) x y = 0 :=
    le_antisymm ((Law.pr_mono _ fun t => (List.prefix_append w [m]).trans).trans_eq h) (Law.pr_nonneg _ _)
  simp only [starts, T.pr_prefix _ _ _ le, T.pr_prefix _ _ w ((List.prefix_append w [m]).length_le.trans le)] at never ⊢
  refine (T.one_sender w m).imp (fun kept x x' y same => ?_) fun kept x y y' same => ?_
  · obtain equal | zero := mul_eq_mul_right_iff.1 same
    · rw [kept, kept, equal]
    · rw [never x y (by simp [zero]), never x' y (by simp [zero])]
  · obtain equal | zero := mul_eq_mul_left_iff.1 same
    · rw [kept, kept, equal]
    · rw [never x y (by simp [zero]), never x y' (by simp [zero])]

theorem law_eq_of_starts {x x' : X} {y y' : Y} (h : ∀ t, t.length = T.length → T.starts t x y = T.starts t x' y') :
    T.law x y = T.law x' y' := Law.ext_mass fun t => by
  by_cases whole : t.length = T.length
  · have mass (x y) : (T.law x y).mass t = T.starts t x y := Law.pr_congr_support _ fun t' h =>
      ⟨fun e => e ▸ List.prefix_rfl, fun p => (p.eq_of_length (whole.trans (T.length_eq x y t' h).symm)).symm⟩
    rw [mass, mass, h t whole]
  · rw [Law.mass_eq_zero (mt (T.length_eq x y t) whole), Law.mass_eq_zero (mt (T.length_eq x' y' t) whole)]

end Transcripts

namespace Protocol.Perfect
variable {P : Protocol X Y O O} (h : P.Perfect f) {I : ℕ → Set X} {J : ℕ → Set Y}
  (rows : ∀ n, Linked f (I n) (J n) (I (n + 1))) (columns : ∀ n, Linked (flip f) (J n) (I n) (J (n + 1)))
include rows columns

/-- Take a sequence of rectangles, in which no safe cut of one passes through the next. Then the first `n` messages say nothing
about a cell of rectangle number `n`. -/
theorem says_nothing (n : ℕ) (le : n ≤ P.messages) (w : List P.Message) (length : w.length = n) :
    ConstantOn (h.1.transcripts.starts w) (I n) (J n) := by
  have privacy : P.Private .univ f f 0 0 := by simpa using h.2.toPrivate
  induction n generalizing w with
  | zero => simp [ConstantOn, Transcripts.starts, List.length_eq_zero_iff.1 length]
  | succ n ih =>
    obtain rfl | ⟨w, m, rfl⟩ := w.eq_nil_or_concat'
    · cases length
    have before := ih (by omega) w (by simpa using length)
    obtain fromBob | fromAlice := h.1.transcripts.starts_snoc m (length.trans_le le)
    · refine ConstantOn.flip ((columns n).constantOn (rows n).subset (fun y y' x equal => ?_)
        fun y hy x hx x' hx' => fromBob x x' y (before x hx x' hx' y hy y hy))
      exact congrArg (Law.pr · _) (close_zero_iff.1 ((privacy.1 x y y' trivial trivial equal).close_snd.map (·.transcript)))
    · refine (rows n).constantOn (columns n).subset (fun x x' y equal => ?_)
        fun x hx y hy y' hy' => fromAlice x y y' (before x hx x hx y hy y' hy')
      exact congrArg (Law.pr · _) (close_zero_iff.1 ((privacy.2 x x' y trivial trivial equal).close_snd.map (·.transcript)))

include h in
/-- So on the rectangle where the messages run out, Alice must know the result without being told. -/
theorem eq_of_linked : ∀ x ∈ I P.messages, ∀ y ∈ J P.messages, ∀ y' ∈ J P.messages, f x y = f x y' := by
  intro x hx y hy y' hy'
  have same := h.1.transcripts.law_eq_of_starts fun t whole => h.says_nothing rows columns _ le_rfl t whole x hx x hx y hy y' hy'
  obtain ⟨out, hout⟩ := h.1.exists_output_rule x
  have right (y) : (h.1.transcripts.law x y).bind out = .pure (f x y) :=
    (hout y).symm.trans (close_zero_iff.1 ((h.2.close_outputs x y).map Prod.fst))
  have possible : f x y ∈ (Law.pure (f x y)).support := by simp
  rwa [← right, same, right, Law.support_pure, Finset.mem_singleton] at possible

end Protocol.Perfect
end SemiHonest
