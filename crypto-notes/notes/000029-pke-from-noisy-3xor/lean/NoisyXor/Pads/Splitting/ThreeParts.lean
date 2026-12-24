import NoisyXor.Pads.Splitting.FewOnes
import NoisyXor.Pads.Splitting.Forms
import NoisyXor.Pads.Splitting.Tree
import ThreeXors.GeneralTheorem.ExplicitTree.EquivalenceOfPads
import ThreeXors.GeneralTheorem.ExplicitTree.FittingTheTree
import ThreeXors.GeneralTheorem.ExplicitTree.SufficientConditionsForPads

/-! # Three kinds of summands give pads (Proposition 8.6)

The small, middle and large sets are the sets 0, 3 and 5 of a node. Each of the three summands splits by itself. -/

noncomputable section
namespace NoisyXor.Pads.Splitting
open Finset Pke Pke.Keys Pke.BiasedNoise.Node Pke.GeneralProof ThreeXors.Split

variable {n ω z T τ g : ℕ}

/-- Every node has a layout for which all arrays with three parts split. -/
theorem InnerNode.exists_layout (ν : InnerNode (Fin n) ω z) (hz : 0 < z) (hT : 0 < T)
    (factors : 32 * (T.log2 + 2) ^ 3 ≤ g) (room : g ^ (8 * g) * (τ + 1) ≤ ω) (terms : 256 * (T + 1) ^ 3 ≤ ω * z)
    {A : Type} [Fintype A] (few : Fintype.card A * Fintype.card A ≤ 2 ^ (8 * (ω * (ω * z)))) (S : Fin ω → Finset (Fin n)) :
    ∃ X : Layout n T, ∀ F : A → A → Table (Fin n), (∀ α β, X.ThreeParts τ (ω * z) (F α β)) →
      Splits ν.below ν.remainders S F := by
  have hg : 32 ≤ g := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans factors
  have small {e : ℕ} (h : e ≤ 8 * g) : 2 ^ e ≤ ω := (Nat.pow_le_pow_right two_pos h).trans
    ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_mul_of_pos_right _ τ.succ_pos).trans room))
  -- Share out the cuts among the three summands.
  obtain ⟨cut⟩ : Nonempty ((Unit ⊕ Keys.Node.Index g 1) ⊕ Keys.Node.Index g 1 ↪ Fin ω) := by
    have := Keys.Node.card_index_le g 1
    have four := small (e := g + 2) (by omega)
    have := Nat.two_pow_pos g
    rw [pow_add] at four
    exact Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
  obtain ⟨Few, _, _, hFew, reduce⟩ := players (Fin T) (T.log2 + 1) (by rw [Fintype.card_fin]; exact Nat.lt_log2_self)
    (by rw [Fintype.card_fin]; exact (Nat.log2_lt hT.ne').2 Nat.lt_two_pow_self)
  have cube : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by decide) _
  obtain ⟨D, ruleD, middle⟩ := ν.split_many_factors (by omega) hz room few reduce (hFew.trans factors)
    (small (by show 256 * (T.log2 + 2) ^ 3 ≤ _; omega)) (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)
    fun j => S (cut (.inl (.inr j)))
  obtain ⟨Z, ruleZ, large⟩ := ν.split_few_factors (by omega) hz room few (i₀ := 3) (i := 4) (i' := 5) (by decide) (by decide)
    (Fin 2) (by rw [Fintype.card_fin]; omega) fun j => S (cut (.inr j))
  have outside (i : Fin 6) (ne : i ≠ 3 ∧ i ≠ 5) (c) (h : c ∈ ν.set i) : c ∉ ν.set 3 ∧ c ∉ ν.set 5 :=
    ⟨disjoint_left.1 (ν.disjoint ne.1) h, disjoint_left.1 (ν.disjoint ne.2) h⟩
  have widen {m R G} {D : Fin m → V n → Finset (Fin n)} (rule : IsRule R G D) (h : ∀ c ∈ R, c ∉ ν.set 3 ∧ c ∉ ν.set 5) :
      IsRule (ν.set 3 ∪ ν.set 5)ᶜ G D :=
    { rule with reads l x x' same := rule.reads l x x' fun c hc => same c (by simpa using h c hc) }
  refine ⟨⟨ν.set 0, ν.set 3, ν.set 5, D, Z, outside 0 (by decide), ν.disjoint (by decide),
    widen ruleD (forall_mem_union.2 ⟨outside 1 (by decide), outside 2 (by decide)⟩),
    widen ruleZ (outside 4 (by decide))⟩, fun F parts => ?_⟩
  choose errors simple lowRank sparse formD formZ sum using parts
  have errors_split : Splits (X := Fin n) ν.below ν.remainders (fun j => S (cut (.inl (.inl j)))) errors := by
    refine (splits_of_fewOnes (Λ := ω * z) (t := z) (ν.col 0) _ (ν.disjoint_below 0) few ?_ sparse).mono
      (Pke.LocalGenerators.Nd.thin_le ∅ ν.set ν.col z fun _ : Unit => 0)
    have hω : 256 ≤ ω := small (e := 8) (by omega)
    have := Nat.le_mul_of_pos_left z (show 0 < ω by omega)
    have := Nat.mul_le_mul_right (ω * z) hω
    have := ν.below_le 0
    exact le_trans (by omega) ((Nat.mul_le_mul_right _ hω).trans (ν.wide 0))
  have lowRank_splits : Splits (X := Fin n) ν.below ν.remainders (fun j => S (cut (.inr j))) lowRank := by
    choose ψ blind eq using formZ
    have splits := large _ (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)) ψ blind
    exact (congrArg (Splits (X := Fin n) _ _ _) (funext₂ eq)).mpr splits
  have all := Splits.of_embedding (S := S) cut
    (.add (.add errors_split (middle simple formD)) lowRank_splits)
  exact (congrArg (Splits _ _ _) (funext₂ sum)).mpr all

/-- The number `ω = 2 ^ j` is large enough for the tree, for `T` factors and for the overhead `τ`. -/
structure Room (κ j z T τ : ℕ) : Prop where
  κ_pos : 0 < κ
  z_pos : 0 < z
  T_pos : 0 < T
  tree : Generic.segments κ * (Generic.segments κ + Generic.E κ * j + 2) ≤ 2 ^ j
  columns : ∃ g, 32 * (T.log2 + 2) ^ 3 ≤ g ∧ g ^ (8 * g) * (τ + 1) ≤ 2 ^ j
  terms : 256 * (T + 1) ^ 3 ≤ 2 ^ j * z

/-- **Proposition 8.6,** against ordinary circuits. -/
theorem three_parts_give_pads (κ j z T τ s : ℕ) (ε : ℚ) (room : Room κ j z T τ)
    (arrays : ∀ X : Layout (Generic.U κ j * z) T,
      ∃ (r : ℕ) (F : Fin (r + 1) → Generic.Tables (4 * (2 ^ j * (2 ^ j * z))) (Generic.U κ j * z)),
        Generic.Pseudorandom (fun k => (F k).flat) s ε ∧ ∀ k α β, X.ThreeParts τ (2 ^ j * z) (F k α β)) (nonneg : 0 ≤ ε) :
    Generic.Pads κ (2 ^ j) z (Generic.U κ j * z) s (((2 ^ (2 ^ j * z) : ℕ) : ℚ) * ε) := by
  obtain ⟨g, factors, columns⟩ := room.columns
  refine (padsIff _ _ _ _ _ _ (Nat.two_pow_pos j) room.z_pos).2 ?_
  rw [loss_cast]
  refine pads_of_splitting (fun _ hz => fitSt κ j z _ hz room.κ_pos room.tree le_rfl) (by exact_mod_cast nonneg)
    fun ν S => ?_
  obtain ⟨X, splits⟩ := ν.exists_layout room.z_pos room.T_pos factors columns room.terms (A := V (4 * (2 ^ j * (2 ^ j * z))))
    (by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)) S
  obtain ⟨r, F, pseudorandom, parts⟩ := arrays X
  exact ⟨r, _, Pseudorandom.curry (α := F2) (Pseudorandom.restrict (α := F2)
    ((pseudorandom_iff (ι := V _ × V _ × V _) _ s ε).1 pseudorandom) (Equiv.prodAssoc ..).injective),
    fun k => splits (F k) (parts k)⟩

end NoisyXor.Pads.Splitting
