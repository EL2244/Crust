import ShamirLeakage.Affine.Counting
import ShamirLeakage.Affine.Dilates

/-!
# Rounding errors would make too many relations

This is the induction on `ω` of Section 4.2, the most important step of the paper (Lemma 15.3, Steps 2 to 4).

Each party `i` has a function, whose graph `Γ i` has few differences. The functions are tied together: for many words of
a code with independent entries, their values at the entries form a word of a second code, which is list recoverable.
Suppose that almost all the parties have spread at most `L` at `ω`.

* Then at `ω + 1` the sums of two such words have almost all their entries in short lists, so by list recovery there are
  few sums, however large the constant `L` is (`few_sums`).
* But the spreads of independent parties multiply, so if many had spread above `L` at `ω + 1`, there would be many sums
  (`spreads_multiply`).

So the same bound holds at `ω + 1`, and the induction runs through the whole prime field with no loss
(`few_spread_out`). Nothing here is special to Reed–Solomon codes. Quadruples are counted in the code itself, where the
paper first projects it.
-/

namespace ShamirLeakage.Affine

open Finset Pointwise

variable {p : ℕ} [Fact p.Prime] {ι H : Type*}

/-- If all but `s` of the lists `S i` have at most `ℓ` elements, at most `N` words of `V` take their entries from
them. -/
def ListRecoverable (V : Submodule (ZMod p) (ι → ZMod p)) (J : Finset ι) (s ℓ N : ℕ) : Prop :=
  ∀ S : ι → Finset (ZMod p), #{i ∈ J | ℓ < #(S i)} ≤ s →
    ∀ 𝓕 : Finset (ι → ZMod p), (∀ v ∈ 𝓕, v ∈ V ∧ ∀ i ∈ J, v i ∈ S i) → #𝓕 ≤ N

/-- The graph of all the parties' functions together. -/
def jointGraph (G : Finset H) (top : H → ι → ZMod p) : Finset (H × (ι → ZMod p)) :=
  G.map ⟨fun h => (h, top h), fun _ _ same => congrArg Prod.fst same⟩

omit [Fact p.Prime] in
theorem mem_jointGraph {G : Finset H} {top : H → ι → ZMod p} {x : H × (ι → ZMod p)} :
    x ∈ jointGraph G top ↔ x.1 ∈ G ∧ top x.1 = x.2 :=
  mem_map.trans ⟨by rintro ⟨h, hh, rfl⟩; exact ⟨hh, rfl⟩, fun h => ⟨x.1, h.1, Prod.ext rfl h.2⟩⟩

variable [AddCommGroup H] [Module (ZMod p) H]

/-- For `h` in `G`, the parties' functions take the entries of `word h` to those of `top h`, which is a word of `V`. -/
structure Tied (word : H →ₗ[ZMod p] ι → ZMod p) (V : Submodule (ZMod p) (ι → ZMod p)) (J : Finset ι) (K : ℕ)
    (Γ : ι → Finset (ZMod p × ZMod p)) (G : Finset H) (top : H → ι → ZMod p) : Prop where
  piece : ∀ i ∈ J, IsPiece K (Γ i)
  entry : ∀ i ∈ J, ∀ h ∈ G, (word h i, top h i) ∈ Γ i
  relation : ∀ h ∈ G, top h ∈ V

namespace Tied

variable {word : H →ₗ[ZMod p] ι → ZMod p} {V : Submodule (ZMod p) (ι → ZMod p)} {J : Finset ι} {K L M N s : ℕ}
  {Γ : ι → Finset (ZMod p × ZMod p)} {G : Finset H} {top : H → ι → ZMod p} {ω : ZMod p}
  (tied : Tied word V J K Γ G top)
include tied

theorem entry_mem {x : H × (ι → ZMod p)} (hx : x ∈ jointGraph G top) {i : ι} (hi : i ∈ J) : (word x.1 i, x.2 i) ∈ Γ i :=
  (mem_jointGraph.1 hx).2 ▸ tied.entry i hi _ (mem_jointGraph.1 hx).1

theorem relation_mem {x : H × (ι → ZMod p)} (hx : x ∈ jointGraph G top) : x.2 ∈ V :=
  (mem_jointGraph.1 hx).2 ▸ tied.relation _ (mem_jointGraph.1 hx).1

variable [Fintype H] [DecidableEq H] [Fintype ι]

/-- If almost all parties have bounded spread at `ω`, then `top h + (ω + 1) top h'` takes at most `N` values when
`h + (ω + 1) h'` is held fixed. -/
theorem few_sums (recover : ListRecoverable V J s (K ^ 7 * L) N) (few : #{i ∈ J | ¬SpreadAtMost L ω (Γ i)} ≤ s) :
    #(jointGraph G top + (ω + 1) • jointGraph G top) ≤ N * Fintype.card H := by
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _) N fun g _ => ?_
  rw [← card_image_of_injOn (f := Prod.snd) fun x hx y hy same =>
    Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) same]
  refine recover (fun i => {y | (word g i, y) ∈ Γ i + (ω + 1) • Γ i}) ?short _ ?listed
  case short =>
    refine (card_le_card fun i hi => ?_).trans few
    obtain ⟨hi, long⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨hi, fun spread => long.not_ge ((tied.piece i hi).card_list_le spread _)⟩
  case listed =>
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨sum, rfl⟩ := mem_filter.1 hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add_smul.1 sum
    exact ⟨V.add_mem (tied.relation_mem ha) (V.smul_mem _ (tied.relation_mem hb)), fun i hi =>
      mem_filter.2 ⟨mem_univ _, mem_add_smul.2 ⟨_, tied.entry_mem ha hi, _, tied.entry_mem hb hi, by simp⟩⟩⟩

/-- If more than `s` parties have spread above `L`, all of them together have spread at least `L ^ (s + 1)`. -/
theorem spreads_multiply (independent : IndependentEntries word J (s + 1))
    (many : s < #{i ∈ J | ¬SpreadAtMost L ω (Γ i)}) :
    L ^ (s + 1) * #(quadruples ω (jointGraph G top)) ≤ Fintype.card H ^ 3 := by
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq (Nat.add_one_le_of_lt many)
  -- A quadruple is determined by three words, whose entries at each party come from a quadruple of that party's graph.
  have determined : #(quadruples ω (jointGraph G top)) ≤
      #((quadruples ω (jointGraph G top)).image fun t => ((t.1.1.1, t.1.2.1), t.2.1)) :=
    card_le_card_of_surjOn (fun t => (((t.1.1, top t.1.1), (t.1.2, top t.1.2)), (t.2, top t.2))) fun t ht => by
      refine ⟨_, mem_image_of_mem _ ht, ?_⟩
      simp only [mem_coe, mem_quadruples, mem_jointGraph] at ht
      simp only [ht.1.2, ht.2.1.2, ht.2.2.1.2]
  rw [← size, show Fintype.card H ^ 3 = Fintype.card ((H × H) × H) by simp [pow_succ]]
  refine (Nat.mul_le_mul_left _ determined).trans <|
    pow_mul_card_le_of_confined (word := fun (t : (H × H) × H) i => ((word t.1.1 i, word t.1.2 i), word t.2 i))
      (by simp) ?onto (fun i => (quadruples ω (Γ i)).image fun t => ((t.1.1.1, t.1.2.1), t.2.1)) ?sparse ?confined
  case onto =>
    choose lift same using independent T (sub.trans (filter_subset _ _)) size
    exact fun y => ⟨((lift fun i => (y i).1.1, lift fun i => (y i).1.2), lift fun i => (y i).2), fun i hi => by
      simp only [same _ i hi]⟩
  case sparse =>
    exact fun i hi => (Nat.mul_le_mul_left L card_image_le).trans <|
      (not_le.1 (mem_filter.1 (sub hi)).2).le.trans_eq (by simp [pow_succ])
  case confined =>
    intro x hx i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨ha, hb, hc, fourth⟩ := mem_quadruples.1 ht
    have entry {x} (hx : x ∈ jointGraph G top) := tied.entry_mem hx (mem_filter.1 (sub hi)).1
    exact mem_image.2 ⟨((_, _), _), mem_quadruples.2 ⟨entry ha, entry hb, entry hc, by simpa using entry fourth⟩, rfl⟩

variable (independent : IndependentEntries word J (s + 1)) (recover : ListRecoverable V J s (K ^ 7 * L) N)
  (dense : Fintype.card H ≤ M * #G) (start : K ^ 3 ≤ L) (gap : M ^ 4 * N < L ^ (s + 1))
include independent recover dense start gap

/-- **The induction on `ω`.** At every `ω`, at most `s` parties have spread above `L`. -/
theorem few_spread_out (ω : ZMod p) : #{i ∈ J | ¬SpreadAtMost L ω (Γ i)} ≤ s := by
  -- The field is prime, so `ω = 1 + ⋯ + 1`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod p) = ω := ⟨ω.val, ZMod.natCast_zmod_val ω⟩
  induction n with
  | zero =>
    rw [Nat.cast_zero, filter_false_of_mem fun i hi => not_not.2 ((tied.piece i hi).spreadAtMost_zero start)]
    exact s.zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    refine le_of_not_gt fun many => gap.not_ge <|
      Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 4) (Fintype.card_pos (α := H)))
    set Δ := jointGraph G top
    calc L ^ (s + 1) * Fintype.card H ^ 4
      _ ≤ L ^ (s + 1) * (M ^ 4 * #Δ ^ 4) := by rw [← mul_pow, show #Δ = #G from card_map _]; gcongr
      _ ≤ L ^ (s + 1) * (M ^ 4 * (#(Δ + (n + 1 : ZMod p) • Δ) * #(quadruples (n + 1 : ZMod p) Δ))) := by
        grw [card_pow_le_sums_mul_quadruples (n + 1 : ZMod p) Δ]
      _ = M ^ 4 * (#(Δ + (n + 1 : ZMod p) • Δ) * (L ^ (s + 1) * #(quadruples (n + 1 : ZMod p) Δ))) := by ring
      _ ≤ M ^ 4 * (N * Fintype.card H * Fintype.card H ^ 3) := by
        grw [tied.few_sums recover ih, tied.spreads_multiply independent many]
      _ = M ^ 4 * N * Fintype.card H ^ 4 := by ring

/-- So all but `2 s` parties have bounded spread at half of all `ω`. -/
theorem few_often_spread_out : #{i ∈ J | 2 * #{ω | SpreadAtMost L ω (Γ i)} < p} ≤ 2 * s := by
  set T := {i ∈ J | 2 * #{ω | SpreadAtMost L ω (Γ i)} < p}
  -- Count in two ways the pairs of a party in `T` and an `ω` at which its spread is above `L`.
  have count : #T * ((p + 1) / 2) ≤ #(univ : Finset (ZMod p)) * s := by
    refine card_mul_le_card_mul (fun i ω => ¬SpreadAtMost L ω (Γ i)) (fun i hi => ?_) fun ω _ => ?_
    · have := (mem_filter.1 hi).2
      rw [bipartiteAbove, ← compl_filter, card_compl, ZMod.card]
      omega
    · exact (card_le_card (filter_subset_filter _ (filter_subset _ J))).trans
        (tied.few_spread_out independent recover dense start gap ω)
  rw [card_univ, ZMod.card] at count
  refine Nat.le_of_mul_le_mul_right ?_ (Fact.out : p.Prime).pos
  linarith [Nat.mul_le_mul_left #T (show p ≤ 2 * ((p + 1) / 2) by omega)]

/-- The graphs of those parties lie on a few lines each, and on a large subset of `G` each party keeps to one line. -/
theorem exists_affine [DecidableEq ι] (large : 4 * L ≤ p) :
    ∃ G' ⊆ G, ∃ T : Finset ι, #T ≤ 2 * s ∧ #G ≤ (4 * K * L) ^ #(J \ T) * #G' ∧
      ∀ i ∈ J \ T, ∃ c c', ∀ h ∈ G', top h i = c * word h i + c' := by
  have few := tied.few_often_spread_out independent recover dense start gap
  set T := {i ∈ J | 2 * #{ω | SpreadAtMost L ω (Γ i)} < p}
  choose! slope lines using fun i (hi : i ∈ J \ T) => (tied.piece i (mem_sdiff.1 hi).1).exists_slope large <|
    le_of_not_gt fun rarely => (mem_sdiff.1 hi).2 (mem_filter.2 ⟨(mem_sdiff.1 hi).1, rarely⟩)
  obtain ⟨G', sub, size, constant⟩ := exists_constant_labels G (fun h i => top h i - slope i * word h i) (J := J \ T)
    fun i hi => le_trans (card_le_card <| image_subset_iff.2 fun h hh =>
      mem_image.2 ⟨_, tied.entry i (mem_sdiff.1 hi).1 h hh, rfl⟩) (lines i hi)
  exact ⟨G', sub, T, few, size, fun i hi => ⟨slope i, (constant i hi).imp fun c' all h hh => by rw [← all h hh]; ring⟩⟩

end Tied

end ShamirLeakage.Affine
