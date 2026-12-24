import CircuitBounds.Algebraic.Bias
import CircuitBounds.Algebraic.DecoyCircuit
import CircuitBounds.Algebraic.Degree
import CircuitBounds.Algebraic.Events
/-!
# From size to degree

This lemma plays the part of the switching lemma. A monomial vanishes as soon as one of its factors does. For each true
value that it touches there is an event on four bits of the generator that sets a factor to 0. So either the monomial
touches few true values, or it is almost sure to vanish when the key is fixed.
-/
noncomputable section
namespace CircuitBounds.Algebraic
open Finset
variable {Key V ι : Type} {n N w : ℕ} {U : SeededCircuit n} {B : Finset (Fin U.size)} {μ : Law Key}
  {bit : Key → U.Var × Bool → Bool}

/-- Distinct outputs of a small-bias generator are nearly uniform. -/
theorem nearlyUniform_of_smallBias [Fintype Key] [Nonempty Key] {G : Key → Input n → Fin N → ZMod 2} (bias : HasSmallBias G)
    {I : Set ι} {place : ι → Input n × Fin N} (distinct : I.InjOn place) {k : ℕ} (le : k ≤ N) :
    NearlyUniform (unif Key) (fun key i => G key (place i).1 (place i).2 = 1) I k := by
  intro S inside small t
  have input (i : S) : (place i).1 ∈ S.image fun i => (place i).1 := mem_image.2 ⟨i, i.2, rfl⟩
  have bound := pr_equations_le (J := S) bias (by simpa using small.trans le) (S := S.image fun i => (place i).1)
    (card_image_le.trans (small.trans le)) (fun i α j => if place i = (α, j) then 1 else 0)
    (fun i => ⟨_, input i, (place i).2, by simp, fun i' ne =>
      ite_eq_right fun e => ne (Subtype.ext (distinct (inside i'.2) (inside i.2) e))⟩)
    fun i => if t i then 1 else 0
  rw [Fintype.card_coe] at bound
  refine (Law.pr_mono _ fun key agrees i => ?_).trans (bound.trans (by simp))
  have binary : ∀ c : ZMod 2, c = if decide (c = 1) then 1 else 0 := by decide
  rw [← agrees i i.2, sum_eq_single_of_mem _ (input i) fun α _ ne => by simp [dotProduct, Prod.ext_iff, ne.symm]]
  refine Eq.trans ?_ (binary _)
  simp [dotProduct, Prod.ext_iff]

/-- An event that can be arranged at many variables is very likely. A pair of bits serves at most three variables: its own,
and those of its two arguments. -/
theorem pr_not_arranged_le (uniform : NearlyUniform μ bit {i | i.1.2 ∈ B} (4 * w)) (closed : ContainsReaders U B)
    {event : Key → Prop} {S : Finset U.Var} (inside : ∀ v ∈ S, v.2 ∈ B) (arrange : ∀ v ∈ S, CanArrange bit v event)
    (many : 12 * w ≤ S.card) : (μ.pr fun key => ¬event key) ≤ 3 * (15 / 16) ^ w := by
  choose reader r near suffice using fun v : S => arrange v v.2
  let bits (v : S) : Finset (U.Var × Bool) := {v.val, reader v} ×ˢ univ
  have mem_bits (v i) : i ∈ bits v ↔ i.1 = v.val ∨ i.1 = reader v := by simp [bits]
  refine (μ.pr_mono ?_).trans (uniform.pr_all_fail_le bits (fun v i => cond i.2 (r v i.1).1 (r v i.1).2) univ
    (fun v _ => ⟨⟨(v, true), by simp [mem_bits]⟩, ?small⟩) (fun v _ i hi => ?inside) (fun i => ?sparse)
    (by simpa using many))
  case small => exact (card_product _ _).trans_le (Nat.mul_le_mul card_le_two (by simp : (univ : Finset Bool).card ≤ 2))
  case inside =>
    have inB := inside v v.2
    change i.1.2 ∈ B
    obtain e | e := (mem_bits v i).1 hi <;> rw [e]
    · exact inB
    obtain e | ⟨j, e⟩ := near v <;> rw [e] at inB
    · exact inB
    unfold argVar at inB
    split at inB
    exacts [closed _ j _ ‹_› inB, inB]
  case sparse =>
    refine (card_le_card_of_injOn (t := {i.1, argVar i.1 0, argVar i.1 1}) Subtype.val (fun v hv => ?_)
      Subtype.val_injective.injOn).trans card_le_three
    obtain e | e := (mem_bits v i).1 (mem_filter.1 hv).2
    · simp [e]
    · simpa [e, Fin.exists_fin_two] using near v
  refine fun key fails v _ agrees => fails (suffice v key ?_ ?_) <;>
    exact Prod.ext (agrees (_, true) (by simp [mem_bits])) (agrees (_, false) (by simp [mem_bits]))

/-- A monomial in the wires of the decoy circuit is very likely to get a low degree. -/
theorem pr_high_degree_le (uniform : NearlyUniform μ bit {i | i.1.2 ∈ B} (4 * w)) (closed : ContainsReaders U B)
    {ρ : Key → Projection V U.Var} {f : Input n → Bool}
    (decoyed : ∀ z, ∃ wire α, IsDecoyed bit wire ∧ ∀ key y, (ρ key).values y z = wire ⟨key, f, y⟩ α) (m : Term V) :
    (μ.pr fun key => ¬DegreeBelow U B (12 * w + 1) fun y => m.Holds ((ρ key).values y)) ≤ 3 * (15 / 16) ^ w := by
  classical
  let Vanishes (key : Key) := ∀ y, ¬m.Holds ((ρ key).values y)
  let touched := univ.filter fun v : U.Var => v.2 ∈ B ∧ CanArrange bit v Vanishes
  obtain many | few := le_or_gt (12 * w) touched.card
  · refine (μ.pr_mono fun key high vanishes => high ⟨∅, by simp, fun y y' _ => ?_⟩).trans
      (pr_not_arranged_le uniform closed (fun _ h => (mem_filter.1 h).2.1) (fun _ h => (mem_filter.1 h).2.2) many)
    exact propext (iff_of_false (vanishes y) (vanishes y'))
  -- Otherwise the degree is low for every key, since each factor depends on one touched variable at most.
  refine (μ.pr_eq_zero fun key => not_not.2 ?_).trans_le (by positivity)
  refine ⟨touched, by omega, fun y y' same => propext (forall₂_congr fun a factor => ?_)⟩
  rcases a with _ | ⟨z, b⟩
  · rfl
  obtain ⟨wire, α, isDecoyed, value⟩ := decoyed z
  simp only [Atom.eval, value]
  obtain constant | ⟨v, depends, settable⟩ := isDecoyed f α
  · rw [constant key y y']
  · obtain ⟨u, r, near, sets⟩ := settable !b
    have arrange : CanArrange bit v Vanishes := ⟨u, r, near, fun key hv hu y holds => by
      simpa [value, sets key hv hu y] using holds _ factor⟩
    rw [depends key y y' (same v ((em (v.2 ∈ B)).imp_left fun inB => mem_filter.2 ⟨mem_univ v, inB, arrange⟩))]

/-- **Lemma 13.2.** Decoys for the nodes in `B` cost one generator with `N` outputs. Fixing its key at random reduces the
new formula to τ_f(U), and very likely leaves a given monomial with degree `O(w)` in `B`. The paper copies only the nodes in
`B`. Here every node is copied, which multiplies the size of `U` by a constant. -/
theorem decoy_lemma : ∃ C : ℝ, 0 < C ∧ ∀ {n N w : ℕ} (U : SeededCircuit n) (B : Finset (Fin U.size)), ContainsReaders U B →
    4 ≤ N → n ≤ N → B.card * 2 ≤ N → 4 * w ≤ N →
    ∃ U' : SeededCircuit n, U'.size ≤ C * (U.size + N * Λ N) ∧ ∀ f, ∃ μ : Law (Projection U'.Var U.Var),
      (∀ ρ ∈ μ.support, Projection.Reduces ρ (U'.tau f) (U.tau f)) ∧ ∀ m : Term U'.Var,
        (μ.pr fun ρ => ¬DegreeBelow U B (12 * w + 1) fun y => m.Holds (ρ.values y)) ≤ 3 * (15 / 16) ^ w := by
  obtain ⟨C, pos, generator⟩ := exists_small_bias 2
  refine ⟨C + 1300, by positivity, fun {n N w} U B closed large inputs room long => ?_⟩
  obtain ⟨Key, _, _, G, size, bias, small, circuit⟩ := generator n N inputs large
  -- Each node in `B` gets two outputs of its own.
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(B ×ˢ (univ : Finset Bool))) (β := Fin N) (by
    rwa [Fintype.card_coe, card_product, card_univ, Fintype.card_bool, Fintype.card_fin])
  obtain ⟨slot, own⟩ : ∃ slot : Fin U.size × Bool → Fin N, Set.InjOn slot {o | o ∈ B ×ˢ (univ : Finset Bool)} :=
    Set.exists_injOn_iff_injective.2 ⟨fun o => e ⟨o.1, o.2⟩, e.injective⟩
  let bit (key : Key) (i : U.Var × Bool) : Bool := G key i.1.1 (slot (i.1.2, i.2)) = 1
  have uniform : NearlyUniform (unif Key) bit {i | i.1.2 ∈ B} (4 * w) := by
    refine nearlyUniform_of_smallBias bias (place := fun i : U.Var × Bool => (i.1.1, slot (i.1.2, i.2))) ?_ long
    rintro ⟨⟨α, a⟩, i⟩ (ha : a ∈ B) ⟨⟨β, b⟩, j⟩ (hb : b ∈ B) samePlace
    obtain ⟨rfl, same⟩ : α = β ∧ slot (a, i) = slot (b, j) := Prod.ext_iff.1 samePlace
    cases @own (a, i) (by simpa using ha) (b, j) (by simpa using hb) same
    rfl
  obtain ⟨U', size', projections⟩ := (build_decoy_circuit (bit := bit)
    (Builds.subset circuit (Set.range_subset_iff.2 fun o => ⟨(slot o, 1), rfl⟩))).toDisguise
  refine ⟨U', ?_, fun f => ?_⟩
  · have := U.size_pos
    have total : (U'.size : ℝ) ≤ size + 1300 * U.size := by exact_mod_cast (by omega : U'.size ≤ size + 1300 * U.size)
    have : 0 ≤ N * Λ N := nonneg_of_mul_nonneg_right (by linarith [size.cast_nonneg (α := ℝ)]) pos
    nlinarith [mul_nonneg pos.le (U.size.cast_nonneg (α := ℝ))]
  · obtain ⟨ρ, reduces, wires⟩ := projections f
    refine ⟨law ρ, by simpa using reduces, fun m => ?_⟩
    rw [pr_law]
    exact pr_high_degree_le uniform closed (fun z => (wires z).imp fun _ h => ⟨z.1, h⟩) m

end CircuitBounds.Algebraic
