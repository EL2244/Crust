import ThreeXors.Background.Library
import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.IndependentFactors.Rows.DistributionOfForms
import ThreeXors.IndependentFactors.Rows.ExtendingAndRestrictingRows
import ThreeXors.IndependentFactors.Rows.GluingCopiesOfRows
import ThreeXors.IndependentFactors.Rows.HidingByRandomCombinations
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.IndependentFactors.ShallowCircuit.FamiliesOfAffineForms
import ThreeXors.IndependentFactors.ShallowCircuit.MonotonicityOfCarrying
import ThreeXors.ThreeObjects.HintProblem.PlantedLabelsAndChains

/-! # Rows are pseudorandom

Theorem 20.11 (`rowStatement'`): pads, the selection of tables by hidden bits and a hard hint problem make the scheme
`rows` secure, with a polynomial loss. The steps are these.

1. The forms of the reduction satisfy the hypothesis of Proposition 16.22 (`comb_columns`).
2. So the scheme of one gate system is strongly pseudorandom (`wireRows_strongly_pseudorandom`, Proposition 20.15).
3. Gluing along Σ and adding the unused products gives the scheme `rows` (`plain_rows`).
4. Lemma 20.12 allows for the additional sets. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Pke.Keys Pke.IndependentFactors

section OneGateSystem
variable {X V R P I : Type} [Fintype X] [DecidableEq X] [Fintype V] [Bits R] [Bits P] [Finite P]
  [Nonempty P] [Fintype I] {T : PadTree X} {φ : R × (V → F2) → V → P} {v₀ : V} {w : Wiring (Item T V)}
  {D : Finset X} {S : w.Wire V → T.Node → Finset X} {idx Z Z' s s' : ℕ} {ε : ℝ}

variable (I D S v₀) in
/-- The spaces for Proposition 16.22. A column is a tuple of tables blind to the base, its multiplier is blind to the
window of its wire, and the main column is at the wire (v₀, v₀), which carries the hidden bit. -/
def columns : Columns (Table X) (I → Table X) (w.Wire V) where
  space := .pi Set.univ fun _ => Bl D
  coeff u := Bl ((wireRows T w D S).common (.inr u))
  range _ := .pi Set.univ fun _ => Bl D
  main := .inl (v₀, v₀)
  smul_mem _ _ ha _ hv i _ := Bl.mul (Bl.mono ha (subset_itemWin _)) (hv i trivial)
  range_main := rfl

/-- Proposition 16.22 applied to the forms Θ: the rows without their terms at the columns are hidden by a random
combination of uniform columns. The size `Z'` of the circuits for the pads does not enter the bound. -/
theorem comb_columns (p : Pads T (fun _ : w.Wire V => D) S Unit I Z' s ε)
    (carries : Carries φ (itemWin T D fun p => S (.inl p)) (·.1) w Z s ε) (hard : ¬Solved φ v₀ s ε)
    (two : 2 ≤ Z) (points : 2 ^ Fintype.card X ≤ Z) (rows : Fintype.card I ≤ Z)
    (wires : Fintype.card (w.Wire V) + 1 ≤ Z) (items : Fintype.card (Item T V) ≤ Z) (hs : s' + Z ^ 72 ≤ s) :
    (columns I v₀ D S).Comb (law (Print.sample p)) (Seed.none X).ind s'
      (2 * ε + 2 * (ε + Fintype.card (w.Wire V) * ε)) := by
  -- All strings of the reduction have lengths polynomial in `Z`.
  have table : len (Table X) ≤ Z := by simpa [len_fun] using points
  have wires' : Fintype.card (Option (w.Wire V)) ≤ Z := by rwa [Fintype.card_option]
  have wires'' : Fintype.card (w.Wire V) ≤ Z := by omega
  have gates : Fintype.card w.Gate ≤ Z := by rw [Fintype.card_sum] at wires''; omega
  have row : len (I → Table X) ≤ Z ^ 2 := by
    rw [len_fun]
    monomial_bound two
  have cols : len (w.Wire V → I → Table X) ≤ Z ^ 3 := by
    rw [len_fun]
    monomial_bound two
  have form : len (Form X (w.Wire V)) ≤ Z ^ 2 := by
    rw [len_fun]
    monomial_bound two
  have data : len ((w.Wire V → Table X) × w.Coef X V × (Item T V → F2 × F2 → Table X)) + 1 ≤ Z ^ 10 := by
    simp only [len_prod, len_fun (ι := w.Wire V), len_fun (ι := w.Gate), len_fun (ι := Item T V),
      len_fun (ι := Fin 2), len_fun (ι := F2 × F2), Fintype.card_fin, Fintype.card_prod F2, ZMod.card]
    monomial_bound two
  have forms : len (I → Form X (w.Wire V)) ≤ Z ^ 10 := by
    rw [len_fun]
    monomial_bound two
  have width : Width (Table X) (I → Table X) (w.Wire V) (Z ^ 5) :=
    (Nat.mul_le_mul_right _ wires).trans (by monomial_bound two)
  have room : 4 * Z ^ 5 + Z ^ 3 * (Z ^ 3 + 1) + (Z ^ 10) ^ 7 ≤ Z ^ 72 :=
    (Nat.add_le_add_right (by monomial_bound two : _ ≤ Z ^ 10) _).trans (by monomial_bound two)
  -- By (20.3), the forms embed the hint problem into the columns.
  obtain ⟨Θ, _, _, ⟨E⟩⟩ := Carries.embedding (n := Z ^ 10) (s' := s' + 4 * Z ^ 5) (A := (Seed.none X).ind)
    (carries.mono (Nat.le_self_pow (by omega) Z) le_rfl le_rfl) v₀ (columns I v₀ D S) (Print.coinForms p)
    (fun _ => Print.degLE_forms p _ _ _ _ _) (·.1)
    (degLE_pi.2 fun u => (IsAffine.degLE_pi (by fun_prop)).mono (by omega))
    (fun κ c val out runs => ⟨runs.val_mem,
      (runs.input _).trans (funext fun _ => by rcases F2.eq_zero_or_one (c v₀) with h | h <;> simp [h])⟩)
    (fun κ c val out runs => indist_onSet (Print.ideal p runs cols (by omega)) _)
    data forms (le_trans (by norm_num) (Nat.pow_le_pow_left two 10)) (by omega)
  -- The hint problem is hard, so a random combination hides the sample.
  refine E.comb (Z := s) width (IsProj.const _).hasCirc ?_ (fun ⟨Ω, _, _, A, circ, h⟩ =>
    hard ⟨Ω, ‹_›, ‹_›, A, circ, fun ρ c => h (ρ, c)⟩) le_rfl (by omega)
  have mem (x) : Print.sample p x ∈ (columns I v₀ D S).space := fun i _ => Print.sample_mem p x i
  rw [pr_law]
  simp [mem, Law.pr]

/-- **Proposition 20.15.** The scheme of a gate system is strongly pseudorandom. The entries of the columns are the
revealed own factors, and their multipliers are the uniform common factors. -/
theorem wireRows_strongly_pseudorandom (pads : T.Holds idx Z' s ε)
    (carries : Carries φ (itemWin T D fun p => S (.inl p)) (·.1) w Z s ε) (hard : ¬Solved φ v₀ s ε)
    (rows : Fintype.card I ≤ 2 ^ idx) (two : 2 ≤ Z) (points : 2 ^ Fintype.card X ≤ Z) (width : 2 ^ idx ≤ Z)
    (wires : Fintype.card (w.Wire V) + 1 ≤ Z) (items : Fintype.card (Item T V) ≤ Z) (hs : s' + Z ^ 72 ≤ s) :
    (wireRows T w D S).Shown I s' (Z ^ 3 * ε) := by
  -- Take a pad for each wire, and apply Proposition 16.22 with all points as the public set.
  obtain ⟨p⟩ := pads.pads (A := Unit) (fun _ : w.Wire V => D) S (Fintype.card_unit_le Nat.one_le_two_pow) rows
  have seeded := (comb_columns p carries hard two points (rows.trans width) wires items hs).map_proj
    (f := Prod.snd) (by fun_prop)
  simp only [onSet, Seed.none, Law.bind_map, Law.map_map, Law.bind_const, one_smul, Law.map_id] at seeded
  have cols : (law fun (t : w.Wire V → I → Bl D) u i => (t u i : Table X)) = unifOn (columns I v₀ D S).ranges :=
    (law_pi_congr fun _ => unifOn_pi fun _ : I => Bl D).trans (unifOn_pi _)
  have loss : 4 + 2 * Fintype.card (w.Wire V) ≤ Z ^ 3 := by
    have : 3 * Z ≤ Z ^ 3 := by monomial_bound two
    omega
  -- The keyed common factors are left factors of pads at the input wires, and uniform at the gates.
  refine ⟨(V × V → T.Key) × Print.Common D S, inferInstance, inferInstance,
    fun ω => Print.common p ω.1 fun y => ω.2 y, fun ω => Print.common_mem p ω.1 ω.2, ?_⟩
  -- Up to the order of the coins, the two distributions are those of `Shown`.
  convert seeded.mono le_rfl (δ := Z ^ 3 * ε) ?_ using 1
  · rw [← cols, ← unifOn_pi, law_prod, law_bind]
    refine Law.bind_congr _ fun t => ?_
    rw [law_right_comm, law_prod, law_bind]
    refine Law.bind_congr _ fun x => law_congr fun γ => Prod.ext rfl (funext fun i => ?_)
    simp only [comb, Print.sample, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [← cols, columns, ← unifOn_pi, ← law_pair]
    rfl
  · have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 loss) (p.hides (.inl (v₀, v₀))).nonneg
    push_cast at this
    linarith

end OneGateSystem

/-- **Theorem 20.11.** Suppose that `T` has pads, that the tables of the items can be selected with at most as many
gates as `Jx` has elements, and that the hint problem of `φ` is hard. Then all row schemes of `T` are secure, with a
loss that is a fixed power of a bound `Z` on all sizes. -/
def RowsAreSecure : Prop :=
  ∃ k, ∀ {X V Jx R P : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Jx] [Bits R] [Bits P] [Finite P]
    [Nonempty P] (T : PadTree X) (φ : R × (V → F2) → V → P) (v₀ : V) {idx Z Z' s s' : ℕ} {ε : ℝ},
    T.Holds idx Z' s ε → CarriesAll φ X (Item T V) (·.1) (Fintype.card Jx) Z s ε → ¬Solved φ v₀ s ε →
    2 ^ Fintype.card X + 2 ^ idx + Fintype.card (RowName T V Jx) + Fintype.card (RowCol T V Jx) +
      Fintype.card (RowMask T V) + 2 ≤ Z → s' + Z ^ k ≤ s →
    ∀ (D Sg : Finset X) (S : RowName T V Jx → Finset X), Disjoint D Sg → (rows T V Jx D Sg S).Holds idx s' (Z ^ k * ε)

/-- Pseudorandom rows are pseudorandom with any larger advantage. -/
theorem plain_mono {X Name Col Mask I : Type} [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask]
    [Fintype I] {G : Rows X Name Col Mask} {s : ℕ} {ε δ : ℝ} (h : G.Plain I s ε) (le : 0 ≤ ε → ε ≤ δ) :
    G.Plain I s δ :=
  let ⟨Ω, fin, ne, A, mem, near⟩ := h
  ⟨Ω, fin, ne, A, mem, near.mono le_rfl (le near.nonneg)⟩

section Windows
variable {X V Jx : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {w : Wiring (Item T V)} {D Sg : Finset X}

/-- Every window of the scheme of a gate system contains the base. -/
theorem subset_wireRows (S : w.Wire V → T.Node → Finset X) :
    (∀ y, D ⊆ (wireRows T w D S).common y) ∧ (∀ y, D ⊆ (wireRows T w D S).own y) ∧
      ∀ m, D ⊆ (wireRows T w D S).mask m := by
  refine ⟨?_, ?_, fun m => Finset.subset_inter Finset.subset_union_left (subset_itemWin _)⟩ <;> rintro (y | u)
  exacts [Finset.subset_inter (subset_itemWin _) Finset.subset_union_left, subset_itemWin _, Finset.subset_union_left,
    le_rfl]

/-- The column of a wire in the scheme `rows`, when `item` gives the item of each gate and `e` numbers the gates. -/
def wireCol (item : w.Gate → Item T V) (e : w.Gate ↪ Jx) : w.Wire V ↪ RowCol T V Jx :=
  (Function.Embedding.refl _).sumMap ⟨fun γ => (item γ, e γ), fun _ _ h => e.injective (congrArg Prod.snd h)⟩

/-- The index in the scheme `rows` of a product in the pad of a wire. -/
def wireName (item : w.Gate → Item T V) (e : w.Gate ↪ Jx) : w.Wire V × T.Node ↪ RowName T V Jx :=
  ((wireCol item e).prodMap (.refl _)).trans (Equiv.sumProdDistrib ..).toEmbedding

variable [Fintype V] [Fintype Jx] {item : w.Gate → Item T V} {e : w.Gate ↪ Jx} {S : RowName T V Jx → Finset X}

/-- After gluing along `Sg`, the scheme of a gate system is a part of the scheme `rows`. So if the first is
pseudorandom, then so is the second. -/
theorem plain_rows {I : Type} [Fintype I] {s : ℕ} {ε : ℝ} (disj : Disjoint D Sg)
    (hitem : ∀ γ, w.item γ = some (item γ))
    (h : ((wireRows T w (D ∪ Sg) fun u y => S (wireName item e (u, y))).erase Sg).Plain I s ε) :
    (rows T V Jx D Sg S).Plain I s ε := by
  have off (x) : x ∈ D → x ∉ Sg := fun hx => Finset.disjoint_left.1 disj hx
  refine h.extend (wireName item e) (wireCol item e) ?_ (funext ?_) ?_ ?_ ?_
  · exact (Finset.union_sdiff_cancel_right disj).symm
  · rintro ⟨f, _ | i⟩ <;> ext x <;> have := off x <;>
      simp [rows, Rows.erase, wireRows, itemWin, PadTree.win, wireName, wireCol] <;> tauto
  · rintro (⟨p | γ, y⟩ | p | γ) <;> ext x <;> have := off x <;>
      simp [rows, Rows.erase, wireRows, itemWin, PadTree.win, wireName, wireCol, Wiring.wireItem, hitem] <;> tauto
  · rintro (⟨p | γ, y⟩ | u)
    all_goals ext x; have := off x
    all_goals simp [rows, Rows.erase, wireRows, PadTree.win, wireName, wireCol]
    all_goals tauto
  · rintro (p | g)
    exacts [⟨Finset.subset_compl_iff_disjoint_right.2 disj, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩]

end Windows

/-- The bound on the sum of the sizes in Theorem 20.11 bounds each of them. -/
theorem row_sizes_le {a b c d e Z : ℕ} (h : a + b + c + d + e + 2 ≤ Z) :
    2 ≤ Z ∧ a ≤ Z ∧ b ≤ Z ∧ c ≤ Z ∧ d + 1 ≤ Z := by omega

/-- Theorem 20.11. Take a gate system for the windows with base `D ∪ Sg`, whose scheme is strongly pseudorandom, and
glue along `Sg`. -/
theorem rowStatement' : RowsAreSecure := by
  refine ⟨73, fun {X V Jx R P} _ _ _ _ _ _ _ _ T φ v₀ idx Z Z' s s' ε pads carried hard size hs D Sg S disj =>
    Rows.holds_of_plain fun I _ few => ?_⟩
  -- Take a gate system for the windows with base `D ∪ Sg`, and number its gates.
  obtain ⟨w, some_item, gates, carries⟩ := carried (itemWin T (D ∪ Sg) fun p y => S (.inl (p, y)))
  choose item hitem using fun γ => Option.ne_none_iff_exists'.1 (some_item γ)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le gates
  obtain ⟨two, points, width, names, cols⟩ := row_sizes_le size
  have wires : Fintype.card (w.Wire V) + 1 ≤ Z :=
    (Nat.add_le_add_right (Fintype.card_le_of_embedding (wireCol item e)) 1).trans cols
  have items : Fintype.card (Item T V) ≤ Z := (Fintype.card_le_of_embedding .inl).trans names
  have room : Z ^ 4 + Z ^ 72 ≤ Z ^ 73 := by monomial_bound two
  -- Its scheme is strongly pseudorandom (Proposition 20.15).
  have shown := wireRows_strongly_pseudorandom (I := I) (S := fun u y => S (wireName item e (u, y)))
    (s' := s' + Z ^ 4) pads carries hard few two points width wires items (by omega)
  -- Glue along `Sg` (Lemma 20.13).
  obtain ⟨common, own, mask⟩ := subset_wireRows (D := D ∪ Sg) fun u y => S (wireName item e (u, y))
  have glued := shown.glue (Sg := Sg) (n := Z) Finset.subset_union_right
    (fun y => Finset.subset_union_right.trans (common y)) (fun y => Finset.subset_union_right.trans (own _))
    (fun m => Finset.subset_union_right.trans (mask m)) points (few.trans width) wires le_rfl
  -- Add the products of the unused gates, and bound the loss.
  refine plain_mono (plain_rows disj hitem glued) fun nonneg => ?_
  have one : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  rw [← mul_assoc, ← pow_succ'] at nonneg ⊢
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega))
    (nonneg_of_mul_nonneg_right nonneg (by positivity))

end Pke.WeakPrfs
