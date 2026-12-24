import ThreeXors.Compression.NoiseSystem.CoinsFromOneRow
import ThreeXors.Compression.RunningTime.ComputedNoiseIndices
import ThreeXors.ThinTables.RunningTime.SamplersFromWindowLists
import Foundations.PolyTime.Bits.SpannedCases

/-! # Computable coin maps

The coin maps of `CoinsFromOneRow` are computable in polynomial time, if the noise specification and the windows of its
spaces are. This is the part of Proposition 29.9(b) that concerns the coins. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif BiasedNoise

/-- The coin maps `Γ a` are computed from the input `e a` in polynomial time. This covers the rows, the products,
generators of the space of the seeds, the selected columns, and a circuit of size `σ` for each entry of each map. -/
structure UCoinMaps {α : Type} (e : α → Unif.Tree) {X J : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
    [∀ a, Coded (X a)] [∀ a, Finite (J a)] [∀ a, Coded (J a)] {word : ∀ a, Keys.Sub (X a)} {r : α → ℕ}
    (Γ : ∀ a, BiasedNoise.CoinMaps (word a) (J a → Table (X a)) (Fin (r a) → F2)) [∀ a, Coded (Γ a).Pr] (σ : α → ℕ) :
    Prop where
  /-- The indices of the tables in the second seed. -/
  tables : Listed e J
  /-- The length of the string of one row. -/
  length : PTime e r
  rows : PTime e fun a => (Γ a).rows
  products : Listed e fun a => (Γ a).Pr
  seeds : USpan e fun a => (Γ a).seeds
  sel : PTime (ext e fun a => J a → Table (X a)) fun q => (Γ q.1).sel q.2
  /-- For each point, a circuit for each coin map. -/
  part : UCirc (ext e fun a => Option ((Γ a).Pr × Fin 2) × (X a → F2))
    (fun q o => (Γ q.1).part q.2.1 o q.2.2) fun q => σ q.1

variable {α : Type} {e : α → Unif.Tree} {X ι : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (X a)] {H : ∀ a, Finset (X a)} {S word : ∀ a, Keys.Sub (X a)} {c d : α → ℕ}

/-- The windows of a space read on one row are listed by adding `H` to each window of the space. -/
theorem USpanned.map_overwrite (h : USpanned e S c fun a W => d a ≤ (W ∩ (H a)ᶜ).card) (hH : PTime e H)
    (z : ∀ a, X a → F2) :
    USpanned e (fun a => (S a).map (Keys.overwrite (H a) (z a))) c fun a W => (H a).card + d a ≤ W.card := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨fun a => (l a).map (H a ∪ ·), by ptime, fun a => ⟨by simpa using (h a).1,
    List.forall_mem_map.2 fun W hW => ?_, ?_⟩⟩
  · have := (h a).2.1 W hW
    have := Finset.card_sdiff_add_card W (H a)
    simp only [← Finset.sdiff_eq_inter_compl, Finset.union_comm (H a)] at *
    omega
  · simp only [(h a).2.2, Submodule.map_iSup, map_overwrite_Bl]
    exact le_antisymm (iSup₂_le fun W hW => le_iSup₂_of_le _ (List.mem_map_of_mem hW) le_rfl)
      (iSup₂_le (List.forall_mem_map.2 fun W hW => le_iSup₂_of_le W hW le_rfl))

variable [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {G : Type} [Coded G] [Fintype G] {g₀ : G}
  (V : ∀ a, ι a → Keys.Sub (X a)) (A B : ∀ a, BiasedNoise.Chart (X a) G) [∀ a, Coded (A a).Plane]

/-- `BiasedNoise.exists_coinMaps` for computed spaces: the coin maps are then computable in polynomial time. -/
theorem exists_uCoinMaps (hX : Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a)) (hι : Listed e ι)
    (chart : UChart e A) (hH : PTime e H) (hV : USpan (ext e ι) fun p => V p.1 p.2)
    (frames : ∀ g, USpan e fun a => (A a).M (B a) g)
    (bases : USpan (ext e fun a => (A a).Lane) fun p => (A p.1).B p.2) (hA : ∀ a, (A a).Pointed g₀)
    (hB : ∀ a, (B a).H g₀ = ⊥) (hP : ∀ a, Bl (H a) ≤ (A a).P) (rows : ∀ a, Bl (H a)ᶜ ≤ word a)
    (cols : ∀ a, Bl (H a) ≤ word a)
    (sinks : USpanned e (fun a => (A a).S) c fun a W => Bl (W ∩ (H a)ᶜ) ≤ word a ∧ d a ≤ (W ∩ (H a)ᶜ).card)
    (legs : USpanned (ext e fun a => (A a).Lane) (fun p => (A p.1).L p.2) (fun p => c p.1)
      fun p W => Bl (W ∩ (H p.1)ᶜ) ≤ word p.1 ∧ d p.1 ≤ (W ∩ (H p.1)ᶜ).card) :
    ∃ (r : α → ℕ) (Γ : ∀ a, BiasedNoise.CoinMaps (word a) (ι a ⊕ G ⊕ (A a).Lane → Table (X a)) (Fin (r a) → F2))
      (_ : ∀ a, Coded (Γ a).Pr), UCoinMaps e Γ (fun a => 2 ^ c a) ∧ ∀ a, (Γ a).rows = H a ∧
      Fintype.card (Γ a).Pr = Fintype.card (A a).Plane ∧
      r a * 2 ^ ((H a).card + d a) ≤ (2 * Fintype.card (A a).Plane + 1) * 2 ^ (c a + Fintype.card (X a)) ∧
      HasCirc (Γ a).sel (2 ^ Fintype.card (X a) * Fintype.card (ι a ⊕ G ⊕ (A a).Lane)) ∧
      (∀ x, 1 / 2 ^ Fintype.card (ι a ⊕ G ⊕ (A a).Lane) ≤ (unifOn (Γ a).seeds).pr fun k => (Γ a).sel k x = 1) ∧
      ∀ s s' ε, BiasedNoise.Chart.Shifts (V a) (A a) (B a) g₀ s ε →
        s' + 2 ^ Fintype.card (X a) * (Fintype.card (ι a ⊕ G ⊕ (A a).Lane) + 1) ≤ s → (Γ a).Secure s' ε := by
  classical
  have planes := chart.planes
  have frame := chart.frame
  have cube : Listed e fun a => X a → F2 := .tables hX points
  -- List the windows of the spaces of the first summand and of the factors.
  have parts : USpanned (ext e fun a => Option (A a).Lane) (fun p => rowParts (A p.1) g₀ p.2) (fun p => c p.1)
      fun p W => Bl (W ∩ (H p.1)ᶜ) ≤ word p.1 ∧ d p.1 ≤ (W ∩ (H p.1)ᶜ).card := by
    obtain ⟨l, hl, h⟩ := sinks
    obtain ⟨l', hl', h'⟩ := legs
    refine ⟨fun p => p.2.elim (l p.1) fun o => if (A p.1).frame o = g₀ then l' ⟨p.1, o⟩ else [], by ptime, ?_⟩
    rintro ⟨a, _ | o⟩
    · exact h a
    · simp only [rowParts, Option.elim]
      split_ifs
      exacts [h' ⟨a, o⟩, by simp]
  -- Read on row 0, they give samplers, whose inputs are joined into one string.
  obtain ⟨r, g, hr, circ, hg⟩ := ((parts.mono (fun _ => le_rfl) fun _ _ h => h.2).map_overwrite hH.weaken
    fun _ => 0).exists_sampler (hX.pull _ ptree_ext) (points.pull _ ptree_ext)
  have bits : Listed e fun a => Idx (∀ o, Pke.V (r ⟨a, o⟩)) := by ptime
  obtain ⟨φ, -, proj, hφ⟩ := bits.exists_isRenaming
  let Γ (a) := rowCoins (V a) (B a) (rows a) (cols a)
    (fun o => ((parts.spanned ⟨a, o⟩).map_overwrite 0).2) (fun o => g ⟨a, o⟩) (hφ a)
  let _ (a) : Coded (Γ a).Pr := ‹∀ a, Coded (A a).Plane› a
  refine ⟨_, Γ, inferInstance, ⟨by ptime, .len bits, hH, planes, ?_, ?_, ?_⟩, fun a => ⟨rfl, rfl,
    rowCoins_spec _ _ _ _ _ _ _ (hA a) (hB a) (hP a) (fun o => (hg ⟨a, o⟩).1) fun o => (hg ⟨a, o⟩).2⟩⟩
  -- Generators of the space of the second seed.
  · have each := USpan.of_forall frames
    let J (a) := ι a ⊕ G ⊕ (A a).Lane
    refine .pi (by ptime) (by ptime) (.sumCases (U := fun p : Σ a, J a => rowSeeds (V p.1) (A p.1) (B p.1) g₀) .var
      ?_ (.sumCases (U := fun (p : Σ q : Σ a, J a, G ⊕ (A q.1).Lane) j =>
        rowSeeds (V p.1.1) (A p.1.1) (B p.1.1) g₀ (.inr j)) .var ?_ ?_)) <;> simp only [rowSeeds]
    exacts [by ptime, .ite (by ptime) .bot (by ptime), by ptime]
  -- The selected columns.
  · change PTime _ fun q : Σ a, (ι a ⊕ G ⊕ (A a).Lane → Table (X a)) => fun x : X q.1 → F2 =>
      (∏ j, (1 + q.2 j)) fun i => if i ∈ H q.1 then 0 else x i
    ptime
  -- The circuits of the coin maps are those of the samplers.
  · let lane (q : Σ a, Option ((A a).Plane × Fin 2) × (X a → F2)) : Option (A q.1).Lane :=
      q.2.1.map fun y => (y.1, decide (y.2 = 1))
    have : PTime (ext e _) lane := by unfold lane; ptime
    exact (circ.pull (fun q : Σ a, Option ((A a).Plane × Fin 2) × (X a → F2) => ⟨⟨q.1, lane q⟩, q.2.2⟩)
      ((ptree_ext.node this).node PTime.var.snd)).comp_proj (.app _ _ (proj.pull _ ptree_ext) this)

end Pke.IndependentFactors
