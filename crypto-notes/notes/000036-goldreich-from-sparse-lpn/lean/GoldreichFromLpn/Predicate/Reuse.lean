import GoldreichFromLpn.Predicate.Balanced
import GoldreichFromLpn.Predicate.Lines

/-!
# An error that undoes its own damage (Section 4.2)

Fix an input `c` of a vote among `T` copies of a voter `g`, and let `y` be the winning value. A lopsided vote needs no
reuse. In a close vote, every dangerous sample of the majority is reused in a line of `2 r` minority copies. If that
sample is wrong, the majority gains at least `r` copies and loses at most `r`.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset

variable {b r s t T : ℕ}

/-! ## Reuse maps and their patterns -/

/-- Since equal patterns cancel, it is enough to tolerate sets of distinct patterns. -/
theorem ReuseMap.tolerates_of_distinct {φ : ReuseMap t s} {g : Str t → F2} {c : Str t}
    (h : ∀ E : Finset (Str t), #E ≤ r → (∀ w ∈ E, φ.IsPattern w) → g (c + ∑ w ∈ E, w) = g c) : φ.Tolerates r g c := by
  have distinct (l : List (Str t)) : ∃ E ⊆ l.toFinset, ∑ w ∈ E, w = l.sum := by
    induction l with
    | nil => exact ⟨∅, by simp⟩
    | cons w l ih =>
      obtain ⟨E, sub, sum⟩ := ih
      rw [List.toFinset_cons, List.sum_cons, ← sum]
      by_cases mem : w ∈ E
      · exact ⟨E.erase w, (erase_subset w E).trans (sub.trans (subset_insert ..)), by
          rw [← add_sum_erase E _ mem, add_add_cancel_left]⟩
      · exact ⟨insert w E, insert_subset_insert w sub, sum_insert mem⟩
  intro l few patterns
  obtain ⟨E, sub, sum⟩ := distinct l
  rw [← sum]
  exact h E ((card_le_card sub).trans (l.toFinset_card_le.trans few)) fun w mem =>
    patterns w (List.mem_toFinset.1 (sub mem))

/-- Let the coordinates in `R d` reuse the sample `d`, which belongs to a coordinate in `H`. The error patterns are of
two kinds. -/
theorem exists_reuseMap (H : Finset (Fin t)) (R : H × Fin s → Finset (Fin t)) (outside : ∀ d, ∀ v ∈ R d, v ∉ H)
    (disjoint : ∀ d d' v, v ∈ R d → v ∈ R d' → d = d') :
    ∃ φ : ReuseMap t s, ∀ w, φ.IsPattern w →
      (∃ d, w = Pi.single d.1.1 1 + indicator (R d)) ∨ ∃ u ∉ H, w = Pi.single u 1 := by
  have choice (v : Fin t) : ∃ o : Option (Fin t × Fin s), ∀ u j, o = some (u, j) ↔ ∃ h : u ∈ H, v ∈ R (⟨u, h⟩, j) := by
    by_cases used : ∃ d, v ∈ R d
    · obtain ⟨⟨u, j⟩, mem⟩ := used
      refine ⟨some (u, j), fun u' j' => ⟨fun eq => ?_, fun ⟨_, mem'⟩ => ?_⟩⟩
      · cases eq
        exact ⟨u.2, mem⟩
      · cases disjoint _ _ v mem mem'
        rfl
    · exact ⟨none, fun u j => iff_of_false (by simp) fun ⟨_, mem⟩ => used ⟨_, mem⟩⟩
  choose reuses spec using choice
  have fresh {u : Fin t} (mem : u ∈ H) : reuses u = none :=
    Option.eq_none_iff_forall_ne_some.2 fun p eq => ((spec u p.1 p.2).1 eq).elim fun _ h => outside _ u h mem
  refine ⟨⟨reuses, fun eq => fresh ((spec ..).1 eq).1⟩, ?_⟩
  rintro w (⟨u, j, -⟩ | ⟨v, used⟩)
  · by_cases mem : u ∈ H
    · exact .inl ⟨(⟨u, mem⟩, j), congrArg _ (funext fun v => by simp [spec, indicator_apply, mem])⟩
    · exact .inr ⟨u, mem, funext fun v => by simp [spec, mem]⟩
  · exact .inr ⟨v, fun mem => used (fresh mem), rfl⟩

/-! ## Counting votes -/

/-- If every summand is nonzero at no more than one place of `A`, then the sum is nonzero at few places of `A`. -/
theorem card_sum_ne_zero_le {ι κ M : Type} [DecidableEq ι] [AddCommMonoid M] [DecidableEq M] (A : Finset ι)
    (E : Finset κ) (f : κ → ι → M) (one : ∀ w ∈ E, ∀ i ∈ A, ∀ j ∈ A, f w i ≠ 0 → f w j ≠ 0 → i = j) :
    #{i ∈ A | ∑ w ∈ E, f w i ≠ 0} ≤ #E :=
  calc _ ≤ #(E.biUnion fun w => {i ∈ A | f w i ≠ 0}) := card_le_card fun i mem =>
        let ⟨w, hw, ne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 mem).2
        mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨(mem_filter.1 mem).1, ne⟩⟩
    _ ≤ #E * 1 := card_biUnion_le_card_mul _ _ _ fun w hw => card_le_one.2 fun i hi j hj =>
        one w hw i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
    _ = #E := mul_one _

theorem part_sum (E : Finset (Str (T * b))) (i : Fin T) : part (∑ w ∈ E, w) i = ∑ w ∈ E, part w i :=
  funext fun j => by simp [part]

/-- The copy in which a coordinate lies. -/
def copyOf (u : Fin (T * b)) : Fin T := (finProdFinEquiv.symm u).1

@[simp] theorem copyOf_mk (i : Fin T) (j : Fin b) : copyOf (finProdFinEquiv (i, j)) = i := by
  rw [copyOf, Equiv.symm_apply_apply]

theorem eq_of_part_single_apply {u : Fin (T * b)} {i : Fin T} {j : Fin b} (h : part (Pi.single u 1) i j ≠ 0) :
    finProdFinEquiv (i, j) = u := by_contra fun ne => h (Pi.single_eq_of_ne ne 1)

theorem eq_of_part_single {u : Fin (T * b)} {i : Fin T} (h : part (Pi.single u 1) i ≠ 0) : i = copyOf u := by
  obtain ⟨j, ne⟩ := Function.ne_iff.1 h
  rw [← eq_of_part_single_apply ne, copyOf_mk]

/-- The copies that vote for `y` on the input `c`. -/
def supporters (g : Str b → F2) (c : Str (T * b)) (y : F2) : Finset (Fin T) := {i | g (part c i) = y}

variable {g : Str b → F2} {c : Str (T * b)} {y : F2} {E : Finset (Str (T * b))}

theorem mem_supporters {i : Fin T} : i ∈ supporters g c y ↔ g (part c i) = y := by simp [supporters]

/-- Errors that touch one supporter each cost at most one vote each. -/
theorem card_lost_le (one : ∀ w ∈ E, ∃ i₀, ∀ i ∈ supporters g c y, part w i ≠ 0 → i = i₀) :
    #(supporters g c y \ supporters g (c + ∑ w ∈ E, w) y) ≤ #E := by
  refine le_trans (card_le_card fun i mem => ?_)
    (card_sum_ne_zero_le (supporters g c y) E part fun w hw i hi j hj wi wj =>
    (one w hw).elim fun _ h => (h i hi wi).trans (h j hj wj).symm)
  obtain ⟨before, after⟩ := mem_sdiff.1 mem
  refine mem_filter.2 ⟨before, fun zero => after ?_⟩
  rwa [mem_supporters, part_add, part_sum, zero, add_zero, ← mem_supporters]

/-- **A lopsided vote** is safe from `r` errors without any reuse. -/
theorem tolerates_of_lopsided (odd : Odd T) (lopsided : T + 2 * r < 2 * #(supporters g c (compose (maj T) g c))) :
    ∃ φ : ReuseMap (T * b) s, φ.Tolerates r (compose (maj T) g) c := by
  refine ⟨⟨fun _ => none, nofun⟩, ReuseMap.tolerates_of_distinct fun E few patterns => (maj_eq_iff odd).2 ?_⟩
  generalize compose (maj T) g c = y at lopsided
  have lost := card_lost_le (g := g) (c := c) (y := y) (E := E) fun w mem => by
    rcases patterns w mem with ⟨u, j, -⟩ | ⟨v, used⟩
    · exact ⟨copyOf u, fun i _ ne => eq_of_part_single (by simpa [← Pi.zero_def] using ne)⟩
    · exact (used rfl).elim
  have := le_card_sdiff (supporters g (c + ∑ w ∈ E, w) y) (supporters g c y)
  change T < 2 * #(supporters g (c + ∑ w ∈ E, w) y)
  omega

/-! ## A close vote -/

/-- A plan for reusing the dangerous samples, which are those of the fragile coordinates. -/
structure Layout (g : Str b → F2) (c : Str (T * b)) (y : F2) (s r : ℕ) where
  /-- The paper's set `H`. -/
  fragile : Finset (Fin (T * b))
  /-- The copies in which a sample is reused. -/
  line : fragile × Fin s → Finset (Fin T)
  /-- The coordinates that reuse the sample in one of these copies. -/
  block : fragile × Fin s → Fin T → Finset (Fin b)
  fragile_in_majority : ∀ u ∈ fragile, copyOf u ∈ supporters g c y
  fragile_hits : ∀ i ∈ supporters g c y, ∀ B, IsSensitive g (part c i) B → Disjoint B (slice fragile i) → r < #B
  line_in_minority : ∀ d, ∀ i ∈ line d, i ∉ supporters g c y
  card_line : ∀ d, #(line d) = 2 * r
  lines_meet_once : ∀ d d', d ≠ d' → ∀ i ∈ line d, i ∈ line d' → ∀ j ∈ line d, j ∈ line d' → j = i
  block_sensitive : ∀ d i, IsSensitive g (part c i) (block d i)
  blocks_disjoint : ∀ d d', ∀ i ∈ line d, i ∈ line d' → ∀ j ∈ block d i, j ∈ block d' i → d = d'

namespace Layout
variable (L : Layout g c y s r)

/-- The coordinates that reuse the sample `d`. -/
def reusers (d : L.fragile × Fin s) : Finset (Fin (T * b)) := join fun i => if i ∈ L.line d then L.block d i else ∅

/-- The pattern of an error in the dangerous sample `d`. -/
def pattern (d : L.fragile × Fin s) : Str (T * b) := Pi.single d.1.1 1 + indicator (L.reusers d)

/-- An error is in a dangerous sample, or it flips one coordinate that is not fragile. -/
def IsError (w : Str (T * b)) : Prop := (∃ d, w = L.pattern d) ∨ ∃ u ∉ L.fragile, w = Pi.single u 1

theorem mem_reusers {d : L.fragile × Fin s} {i : Fin T} {j : Fin b} :
    finProdFinEquiv (i, j) ∈ L.reusers d ↔ i ∈ L.line d ∧ j ∈ L.block d i := by
  by_cases mem : i ∈ L.line d <;> simp [reusers, mem]

theorem exists_reuseMap : ∃ φ : ReuseMap (T * b) s, ∀ w, φ.IsPattern w → L.IsError w := by
  refine GoldreichFromLpn.exists_reuseMap L.fragile L.reusers (fun d v mem fragile => ?_) fun d d' v mem mem' => ?_ <;>
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective v <;> rw [mem_reusers] at mem
  · exact L.line_in_minority d i mem.1 (by simpa using L.fragile_in_majority _ fragile)
  · exact L.blocks_disjoint d d' i mem.1 (L.mem_reusers.1 mem').1 j mem.2 (L.mem_reusers.1 mem').2

/-- On its line, an error flips a sensitive block of each copy. -/
theorem part_pattern_of_mem {d : L.fragile × Fin s} {i : Fin T} (mem : i ∈ L.line d) :
    part (L.pattern d) i = indicator (L.block d i) := by
  have elsewhere : part (Pi.single d.1.1 1) i = 0 := by_contra fun ne =>
    L.line_in_minority d i mem (eq_of_part_single ne ▸ L.fragile_in_majority _ d.1.2)
  simp [pattern, part_add, part_indicator, reusers, mem, elsewhere]

/-- Off its line, it touches only the copy of its own coordinate. -/
theorem eq_of_part_pattern {d : L.fragile × Fin s} {i : Fin T} (off : i ∉ L.line d) (ne : part (L.pattern d) i ≠ 0) :
    i = copyOf d.1.1 :=
  eq_of_part_single (by simpa [pattern, part_add, part_indicator, reusers, off] using ne)

/-- If no dangerous sample is wrong, then the majority loses no copy. -/
theorem supporters_subset (few : #E ≤ r) (harmless : ∀ w ∈ E, ∃ u ∉ L.fragile, w = Pi.single u 1) :
    supporters g c y ⊆ supporters g (c + ∑ w ∈ E, w) y := fun i mem => by
  let B : Finset (Fin b) := {j | ∑ w ∈ E, part w i j ≠ 0}
  have small : #B ≤ #E := card_sum_ne_zero_le univ E (part · i) fun w hw j _ j' _ ne ne' => by
    obtain ⟨u, -, rfl⟩ := harmless w hw
    exact (Prod.mk.inj
      (finProdFinEquiv.injective ((eq_of_part_single_apply ne).trans (eq_of_part_single_apply ne').symm))).2
  have misses : Disjoint B (slice L.fragile i) := disjoint_left.2 fun j inB fragile => by
    obtain ⟨w, hw, ne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 inB).2
    obtain ⟨u, safe, rfl⟩ := harmless w hw
    exact safe (eq_of_part_single_apply ne ▸ (mem_filter.1 fragile).2)
  have flipped : part (∑ w ∈ E, w) i = indicator B := by rw [indicator_support, part_sum, sum_fn]
  rw [mem_supporters, part_add, flipped, ← mem_supporters.1 mem]
  exact by_contra fun sensitive => (L.fragile_hits i mem B sensitive misses).not_ge (small.trans few)

/-- The majority never loses more than one copy for each error. -/
theorem card_lost_le (errors : ∀ w ∈ E, L.IsError w) : #(supporters g c y \ supporters g (c + ∑ w ∈ E, w) y) ≤ #E :=
  GoldreichFromLpn.card_lost_le fun w mem => by
    rcases errors w mem with ⟨d, rfl⟩ | ⟨u, -, rfl⟩
    · exact ⟨_, fun i supports => L.eq_of_part_pattern fun on => L.line_in_minority d i on supports⟩
    · exact ⟨_, fun i _ => eq_of_part_single⟩

/-- If a dangerous sample is wrong, then the majority gains its whole line, except for one copy for each other error. -/
theorem le_card_gained (errors : ∀ w ∈ E, L.IsError w) {d : L.fragile × Fin s} (wrong : L.pattern d ∈ E) :
    2 * r ≤ #(supporters g (c + ∑ w ∈ E, w) y \ supporters g c y) + #E := by
  let others := E.erase (L.pattern d)
  have spoiled : #{i ∈ L.line d | ∑ w ∈ others, part w i ≠ 0} ≤ #E := by
    refine (card_sum_ne_zero_le _ others part fun w hw i hi j hj wi wj => ?_).trans card_erase_le
    rcases errors w (mem_of_mem_erase hw) with ⟨d', rfl⟩ | ⟨u, -, rfl⟩
    · have on {i} (hi : i ∈ L.line d) (ne : part (L.pattern d') i ≠ 0) : i ∈ L.line d' := by_contra fun off =>
        L.line_in_minority d i hi (L.eq_of_part_pattern off ne ▸ L.fragile_in_majority _ d'.1.2)
      exact L.lines_meet_once d d' (fun same => ne_of_mem_erase hw (same ▸ rfl)) j hj (on hj wj) i hi (on hi wi)
    · rw [eq_of_part_single wi, eq_of_part_single wj]
  have turned : {i ∈ L.line d | ¬∑ w ∈ others, part w i ≠ 0} ⊆ supporters g (c + ∑ w ∈ E, w) y \ supporters g c y := by
    intro i mem
    obtain ⟨on, untouched⟩ := mem_filter.1 mem
    have minority := L.line_in_minority d i on
    refine mem_sdiff.2 ⟨?_, minority⟩
    rw [mem_supporters] at minority ⊢
    rw [part_add, part_sum, ← add_sum_erase E _ wrong, not_not.1 untouched, add_zero, L.part_pattern_of_mem on]
    exact (by decide : ∀ a b y : F2, a ≠ b → b ≠ y → a = y) _ _ _ (L.block_sensitive d i) minority
  have split := card_filter_add_card_filter_not (s := L.line d) fun i => ∑ w ∈ others, part w i ≠ 0
  have := card_le_card turned
  have := L.card_line d
  omega

/-- In both cases, `r` errors leave the majority at least as large as it was. -/
theorem card_supporters_le (few : #E ≤ r) (errors : ∀ w ∈ E, L.IsError w) :
    #(supporters g c y) ≤ #(supporters g (c + ∑ w ∈ E, w) y) := by
  by_cases danger : ∃ d, L.pattern d ∈ E
  · obtain ⟨d, wrong⟩ := danger
    have gained := L.le_card_gained errors wrong
    have lost := L.card_lost_le errors
    exact card_sdiff_le_card_sdiff_iff.1 (by omega)
  · exact card_le_card (L.supporters_subset few fun w mem => (errors w mem).resolve_left fun ⟨d, eq⟩ =>
      danger ⟨d, eq ▸ mem⟩)

theorem tolerates (L : Layout g c (compose (maj T) g c) s r) (odd : Odd T) :
    ∃ φ : ReuseMap (T * b) s, φ.Tolerates r (compose (maj T) g) c :=
  L.exists_reuseMap.imp fun _ kinds => ReuseMap.tolerates_of_distinct fun _ few patterns => (maj_eq_iff odd).2 <|
    ((maj_eq_iff odd).1 rfl).trans_le
      (Nat.mul_le_mul_left 2 (L.card_supporters_le few fun w mem => kinds w (patterns w mem)))

end Layout

/-- If the minority is large, and the voter has many more blocks than fragile coordinates, then every dangerous sample
can be given a line of its own. In each copy on the line it takes the block whose number is the slope. -/
theorem nonempty_layout {N F p : ℕ} (blocks : HasBlocks g N) (hitting : HasHittingSet g (r + 1) F) (prime : p.Prime)
    (hr : 2 * r ≤ p) (hN : N ≤ p) (enough : T * F * s ≤ N * p) (close : 2 * r * p ≤ #(supporters g c y)ᶜ) :
    Nonempty (Layout g c y s r) := by
  have : NeZero p := ⟨prime.ne_zero⟩
  choose B sensitive disjoint using fun i => blocks (part c i)
  choose H small hits using fun i => hitting (part c i)
  obtain ⟨line, inside, meet⟩ := exists_lines prime hr hN close
  obtain ⟨fragile, eq⟩ : ∃ fragile, fragile = join fun i => if i ∈ supporters g c y then H i else ∅ := ⟨_, rfl⟩
  have few : #fragile ≤ T * F :=
    calc #fragile ≤ ∑ _i : Fin T, F := (card_eq_sum_slice _).trans_le <| sum_le_sum fun i _ => by
          rw [eq, slice_join]
          split_ifs
          exacts [small i, Nat.zero_le _]
      _ = T * F := by simp
  obtain ⟨assign⟩ : Nonempty (fragile × Fin s ↪ Fin N × ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_right s few).trans enough)
  exact ⟨{
    fragile
    line d := line (assign d)
    block d i := B i (assign d).1
    fragile_in_majority u mem := by
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective u
      by_contra minority
      rw [copyOf_mk] at minority
      simp [eq, minority] at mem
    fragile_hits i mem B sensitive misses := hits i B sensitive (by simpa [eq, mem] using misses)
    line_in_minority d i on := mem_compl.1 ((inside _).1 on)
    card_line d := (inside _).2
    lines_meet_once d d' ne i on on' := (meet _ _ (assign.injective.ne ne) i on on').2
    block_sensitive d i := sensitive i _
    blocks_disjoint d d' i on on' j mem mem' := by_contra fun ne =>
      disjoint_left.1 (disjoint i (meet _ _ (assign.injective.ne ne) i on on').1) mem mem' }⟩

end GoldreichFromLpn
