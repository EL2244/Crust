import NearLinearGoldreich.Players
import NearLinearGoldreich.Rounds.Placement
import NearLinearGoldreich.Rounds.SplittingProducts

/-! # A matrix with the hidden shape splits (Section 9.5)

The short blocks are placed by the rule for many players on G₁, …, G₄, each long block on a column of G₅, and the address by a
rule with two sets on G₆ and G₇. Then each of the three summands of the shape splits for its own reason. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Rounds
open Finset Function Pke Pke.Keys Pke.NormalForm Pke.BiasedNoise.Node
open Pke.LocalGenerators.Nd (sum_Iio_le)

theorem isRule_sum {X L L' : Type} [DecidableEq X] {R G R' G' : Finset X} {D : L → (X → F2) → Finset X} {D' : L' → (X → F2) → Finset X}
    (h : IsRule R G D) (h' : IsRule R' G' D') (apart : Disjoint G G') : IsRule (R ∪ R') (G ∪ G') (Sum.elim D D') where
  reads
    | .inl l => fun x x' same => h.reads l x x' fun c hc => same c (mem_union_left _ hc)
    | .inr l => fun x x' same => h'.reads l x x' fun c hc => same c (mem_union_right _ hc)
  subset
    | .inl l, x => (h.subset l x).trans subset_union_left
    | .inr l, x => (h'.subset l x).trans subset_union_right
  disjoint x
    | .inl l, .inl l', ne => h.disjoint x l l' fun e => ne (congrArg _ e)
    | .inl l, .inr l', _ => apart.mono (h.subset l x) (h'.subset l' x)
    | .inr l, .inl l', _ => apart.symm.mono (h'.subset l x) (h.subset l' x)
    | .inr l, .inr l', ne => h'.disjoint x l l' fun e => ne (congrArg _ e)

variable {L : Layout} {ι E : Type} [Fintype ι] [DecidableEq ι] {N Λ d₀ : ℕ}

/-- Under a placement, the three summands of the shape become: products of factors that are blind to the sets of the short blocks,
tables that are blind to the set of a long block, and products of two factors that are blind to Z₀ and Z₁. -/
theorem HasShape.three_sums {g : V N × FullRow L ι (E × V N × V N) → F2} (h : HasShape univ Λ d₀ g) (P : Placement L ι N) (a : E)
    {Θ : Submodule F2 (Table (Fin N))} (long : ∀ k f, Free (P.window (.inr (.inl k))) f → f ∈ Θ) :
    ∃ C R S : Table (Fin N), SumOf (IsBlindProduct fun k => P.window (.inl k)) (2 ^ Λ) C ∧ R ∈ Θ ∧
      SumOf (IsBlindProduct fun k => P.window (.inr (.inr k))) (2 ^ d₀) S ∧ (fun x => g (P.entry a x)) = C + R + S := by
  obtain ⟨C, R, ζ, seed, hC, hR, eq⟩ := h
  refine ⟨fun x => C (P.entry a x), fun x => R (P.entry a x), fun x => seed (ζ (P.entry a x).1 (P.blocks x)) (P.entry a x).2,
    SumOf.comp hC (P.entry a) ?_, ?_, ?_, funext fun x => eq _⟩
  · rintro _ ⟨φ, known, rfl⟩
    let all : ι × Fin L.T ≃ ↥(univ : Finset ι) × Fin L.T :=
      ⟨fun k => (⟨k.1, mem_univ _⟩, k.2), fun k => (k.1.1, k.2), fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun k x => φ (all k) (P.entry a x), fun k x x' near => known (all k) _ _ (Placement.free_shortPlayer k.1 k.2 x x' near),
      funext fun x => ?_⟩
    simp only [Finset.prod_apply]
    exact (Equiv.prod_comp all fun k => φ k (P.entry a x)).symm
  · exact (iSup_le fun k f hf => long (k.1.1, k.2) _ fun x x' near => hf _ _ (Placement.free_longPlayer k.1.1 k.2 x x' near) :
      (⨆ k : ↥(univ : Finset ι) × Fin L.T', Via (longPlayer k.1.1 k.2)) ≤ Θ.comap (LinearMap.funLeft F2 F2 (P.entry a))) hR
  · refine ⟨V d₀, inferInstance, fun γ x => (if ζ (P.entry a x).1 (P.blocks x) = γ then 1 else 0) * seed γ (P.entry a x).2, by simp,
      fun γ => ?_, funext fun x => by simp⟩
    exact ⟨fun k => if k = 0 then fun x => if ζ (P.entry a x).1 (P.blocks x) = γ then 1 else 0 else fun x => seed γ (P.entry a x).2,
      Fin.forall_fin_two.2 ⟨(Placement.free_address (a := a)).comp fun u => if ζ u.1 u.2 = γ then 1 else 0, Placement.free_row.comp (seed γ)⟩,
      by rw [Fin.prod_univ_two]; rfl⟩

/-- With enough columns in G₁, …, G₇ there is a placement under which every matrix with the hidden shape splits. -/
theorem exists_placement : ∃ c, ∀ {N : ℕ} (Y : Finset (Fin N)) (G : Fin 8 → Partitioned (Fin N)) (J T T' Λ d₀ a : ℕ),
    (∀ i, Disjoint Y (G i).set) → (Pairwise fun i j => Disjoint (G i).set (G j).set) →
    (∀ i, 1 ≤ i → (J * T + Λ + a + #Y + ∑ j ∈ Iio i, #(G j).set + 2) ^ c ≤ (G i).columns) → J * T' ≤ (G 5).columns →
    (∀ i, 6 ≤ i → 128 * (d₀ + a + #Y + 2 * ∑ j ∈ Iio i, #(G j).set + 4) ≤ (G i).columns) →
    ∃ P : Placement ⟨T, #(G 4).set, T', #(G 5).set⟩ (Fin J) N, Disjoint (G 0).set P.used ∧
      ∀ (A B : Type) [Fintype A] [Fintype B], Fintype.card A * Fintype.card B ≤ 2 ^ a → ∀ g, HasShape univ Λ d₀ g →
        Splits Y (⨆ i, Thin (G i)) ((J * T + 2) ^ c + 4) fun (α : A) (β : B) x => g (P.entry (α, β) x) := by
  obtain ⟨c, players⟩ := many_players
  refine ⟨c, fun {N} Y G J T T' Λ d₀ a hY hG forShort forLong forSeed => ?_⟩
  let first (i : Fin 4) : Fin 8 := ⟨i + 1, by omega⟩
  let last (i : Fin (1 + 1)) : Fin 8 := ⟨i + 6, by omega⟩
  have up₁ : StrictMono first := fun _ _ h => Nat.add_lt_add_right h 1
  have up₂ : StrictMono last := fun _ _ h => Nat.add_lt_add_right h 6
  obtain ⟨D, hD, short⟩ := players (Fin N) (J * T) Λ a Y (fun i => G (first i)) (fun _ => hY _) (fun _ _ ne => hG (up₁.injective.ne ne))
    fun i => le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left (sum_Iio_le first up₁ (fun j => #(G j).set) i) _) _) c)
      (forShort (first i) (Nat.le_add_left 1 i.1))
  obtain ⟨Z, hZ, seed⟩ := exists_splitting_rule (L := Fin 2) (g := 2) (Λ := d₀) (a := a) Y (G 6).set (fun i => G (last i)) two_pos (by simp)
    (fun _ => hY _) (fun _ _ ne => hG (up₂.injective.ne ne)) (fun d => by rw [Fin.exists_fin_one]; rfl)
    fun i => le_trans (by have := sum_Iio_le last up₂ (fun j => #(G j).set) i; omega) (forSeed (last i) (Nat.le_add_left 6 i.1))
  obtain ⟨column⟩ : Nonempty (Fin J × Fin T' ↪ Fin (G 5).columns) := Embedding.nonempty_of_card_le (by simpa using forLong)
  have rule₁ : IsRule ((G 1).set ∪ (G 2).set ∪ (G 3).set) (G 4).set fun k : Fin J × Fin T => D (finProdFinEquiv k) :=
    ⟨fun _ => hD.reads _, fun _ => hD.subset _, fun x _ _ ne => hD.disjoint x _ _ (finProdFinEquiv.injective.ne ne)⟩
  have rule₂ : IsRule ∅ (G 5).set fun k (_ : V N) => {c ∈ (G 5).set | (G 5).column c = column k} :=
    ⟨fun _ _ _ _ => rfl, fun _ _ => filter_subset _ _, fun _ _ _ ne => disjoint_filter.2 fun _ _ e e' => ne (column.injective (e.symm.trans e'))⟩
  have rule₃ : IsRule (G 6).set (G 7).set Z := hZ
  have apart (i j : Fin 8) (ne : i ≠ j) : Disjoint (G i).set (G j).set := hG ne
  have covers (S : Finset (Fin N)) {c : Fin N} (mem : c ∈ S) : ∃ j, (S.equivFin.symm j).1 = c := ⟨S.equivFin ⟨c, mem⟩, by simp⟩
  let P : Placement ⟨T, #(G 4).set, T', #(G 5).set⟩ (Fin J) N :=
    ⟨_, _, _, isRule_sum rule₁ (isRule_sum rule₂ rule₃ (by simp [apart])) (by simp [apart]), by simp [apart], _, _,
      fun k x _ mem => covers _ (rule₁.subset k x mem), fun k x _ mem => covers _ (rule₂.subset k x mem)⟩
  refine ⟨P, by simp [P, apart], fun A B _ _ entries g shape => ?_⟩
  choose C R S hC hR hS eq using fun (α : A) (β : B) => shape.three_sums P (α, β) (Θ := ⨆ i, Thin (G i))
    fun k f blind => Submodule.mem_iSup_of_mem 5 (Submodule.mem_iSup_of_mem (column k) blind)
  have sub {κ : Type} (e : κ → Fin 8) : (⨆ i, Thin (G (e i))) ≤ ⨆ i, Thin (G i) := iSup_le fun i => le_iSup (fun i => Thin (G i)) (e i)
  have cylinders := short A B C entries fun α β => (hC α β).imp fun _ ⟨φ, blind, prod⟩ =>
    ⟨fun l => φ (finProdFinEquiv.symm l), fun l => by simpa only [P, Sum.elim_inl, Equiv.apply_symm_apply] using blind (finProdFinEquiv.symm l),
      prod.trans (Equiv.prod_comp finProdFinEquiv.symm φ).symm⟩
  exact (((cylinders.mono (sub first) le_rfl).add (Splits.of_mem (n := 0) hR)).add ((seed A B S entries hS).mono (sub last) le_rfl)).congr eq

end NearLinearGoldreich.Rounds
