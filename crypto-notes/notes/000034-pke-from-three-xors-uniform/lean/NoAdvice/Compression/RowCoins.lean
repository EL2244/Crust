import NoAdvice.Compression.Absorption
import ThreeXors.Compression.RunningTime.ComputedPseudorandomCoins

/-! # Pseudorandom coins on selected columns

Set the argument of the noise to 1, and read it on one row, at the points where the given tables vanish. What remains is
a table plus a sum of products, and by invariance under shifts it looks uniform. This is the condition (Coins) of
Proposition 20.1. The paper derives it from the quadratic generator; we follow the Lean proof of Three XORs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice
open Pke Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Chart Pke.IndependentFactors Unif
reuse Pke.BiasedNoise in ThreeXors.Compression.NoiseSystem.CoinsFromOneRow :
  seedsOf partsOf seedsOf_withFrame zeros_mul_N law_seedsOf_partsOf row_mem row_eq row_mul

/-! ## What one row of the noise holds -/

namespace Compression
variable {X G ι : Type} [Fintype X] [DecidableEq X] [Fintype G] [Fintype ι] {U : ι → Keys.Sub X}
  {A B : BiasedNoise.Chart X G} {g₀ : G} {H : Finset X}

variable (g₀ H) in
/-- What the reduction keeps of the view: the selecting tables, and row 0 of the noise on their common zeros. -/
def readRow (v : (ι → Table X) × Tables A B × (Option B.Lane → Table X)) : (ι ⊕ G ⊕ A.Lane → Table X) × Table X :=
  (seedsOf g₀ v.1 v.2.1, Keys.overwrite H 0 (zeros (seedsOf g₀ v.1 v.2.1) * v.2.2 none))

omit [DecidableEq X] in
theorem law_seeds : (law fun k : ∀ j, rowSeeds U A B g₀ j =>
    (⟨fun j => k j, fun j _ => (k j).2⟩ : Submodule.pi Set.univ (rowSeeds U A B g₀))) = unif _ :=
  law_bijective ⟨fun _ _ eq => funext fun j => Subtype.ext (congrFun (congrArg Subtype.val eq) j),
    fun k => ⟨fun j => ⟨k.1 j, k.2 j trivial⟩, rfl⟩⟩

variable (hA : A.Pointed g₀) (hB : B.H g₀ = ⊥)
include hA hB

/-- Without the shift, the row holds the pseudorandom coins. -/
theorem readRow_real {word : Keys.Sub X} (rows : Bl Hᶜ ≤ word) (cols : Bl H ≤ word) (mul) {r : Option A.Lane → ℕ}
    (g : ∀ a, V (r a) →ₗ[F2] (rowParts A g₀ a).map (Keys.overwrite H 0)) {φ} (hφ : IsRenaming φ)
    (onto : ∀ a, Function.Surjective (g a)) :
    (law fun p : (rowCoins U B rows cols mul g hφ).seeds × _ =>
        (p.1.1, (rowCoins U B rows cols mul g hφ).sel p.1 * (rowCoins U B rows cols mul g hφ).coin p.2)) =
      (law fun p : _ × _ => view U A B g₀ 1 p.1 p.2 0).map (readRow g₀ H) := by
  classical
  simp only [law_map, readRow, view, seedsOf_withFrame, zeros_mul_N hA]
  simp only [Pi.zero_apply, add_zero, row_mul]
  rw [law_seedsOf_partsOf hB fun k w => (k, Keys.overwrite H 0 (zeros k) * Keys.overwrite H 0 (fold w))]
  refine (law_comp_fst (fun _ => law_seeds) _).symm.trans (law_prod_congr fun k => ?_)
  have parts : (law fun (o : ∀ a, V (r a)) a => (g a (o a) : Table X)) =
      law fun (w : ∀ a, rowParts A g₀ a) a => Keys.overwrite H 0 (w a) := law_pi_congr fun a =>
    (law_comp (law_of_surjective (g a).toAddMonoidHom (onto a)) Subtype.val).trans
      (law_eq_unifOn ((Keys.overwrite H 0).domRestrict (rowParts A g₀ a)).toAddMonoidHom fun y => by simp).symm
  let F (w : Option A.Lane → Table X) :=
    (fun j => (k j : Table X), Keys.overwrite H 0 (zeros fun j => (k j : Table X)) * fold w)
  exact (law_equiv φ.symm fun o => F fun a => g a (o a)).trans
    ((law_comp_congr parts F).trans (law_congr fun w => by simp [F, fold, pairs, row_mul]))

/-- With the shift, the row is uniform. -/
theorem readRow_shifted (hP : Bl H ≤ A.P) :
    (law fun p : Submodule.pi Set.univ (rowSeeds U A B g₀) × Bl H =>
        (p.1.1, Keys.overwrite H 0 (zeros p.1.1) * (p.2 : Table X))) =
      (law fun p : (_ × _) × A.shifts B 1 => view U A B g₀ 1 p.1.1 p.1.2 p.2).map (readRow g₀ H) := by
  classical
  simp only [law_map, readRow, view, seedsOf_withFrame, zeros_mul_N hA]
  simp only [row_mul, map_add]
  let F (k : ι ⊕ G ⊕ A.Lane → Table X) (t : Table X) := (k, Keys.overwrite H 0 (zeros k) * t)
  refine (law_comp_fst (fun _ => law_seeds) _).symm.trans (Eq.symm ?_)
  -- The row of a uniform shift is uniform.
  have onto : law (fun z : A.shifts B 1 => (⟨_, row_mem (H := H) (z.1 none)⟩ : Bl H)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun z : A.shifts B 1 => (⟨_, row_mem (z.1 none)⟩ : Bl H)) fun _ _ => rfl)
      fun t => ⟨⟨fun o => o.elim t 0, fun o _ => by
        cases o
        exacts [⟨t, hP t.2, one_mul _⟩, zero_mem _]⟩, Subtype.ext (row_eq t.2)⟩
  rw [law_comp_snd (fun _ => onto) fun p : ((∀ i, U i) × Chart.Coins A B × Chart.Coins B A) × Bl H =>
      F (seedsOf g₀ (fun i => p.1.1 i) p.1.2.1.val) (Keys.overwrite H 0 (fold (partsOf g₀ p.1.2.2.val)) + p.2),
    law_prod', law_prod']
  -- So it hides the rest of the row.
  have move := law_comp_snd (fun p : (∀ j, rowSeeds U A B g₀ j) × ∀ a, rowParts A g₀ a =>
    law_add_left (⟨_, row_mem (fold fun a => (p.2 a : Table X))⟩ : Bl H)) fun p => F (fun j => p.1.1 j) p.2
  rw [law_prod', law_prod'] at move
  refine (Law.bind_congr _ fun t : Bl H => ?_).trans (move.trans (Law.bind_congr _ fun t => ?_))
  exacts [law_seedsOf_partsOf hB fun k w => F k (Keys.overwrite H 0 (fold w) + t),
    law_fst fun k : ∀ j, rowSeeds U A B g₀ j => F (fun j => k j) t]

end Compression

/-! ## The coins -/

variable {α : Type} {e : α → Unif.Tree} {X ι : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (X a)] {H : ∀ a, Finset (X a)} {word : ∀ a, Keys.Sub (X a)} {c d : α → ℕ}

/-- On the columns that a public seed selects, the coins of a row look uniform to algorithms. -/
def SecureCoins [HasInput α] (e : α → Unif.Tree) {M Ω : α → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)]
    [∀ a, Finite (M a)] [∀ a, Coded (M a)] [∀ a, Zero (Ω a)] [∀ a, Finite (Ω a)]
    (Γ : ∀ a, BiasedNoise.CoinMaps (word a) (M a) (Ω a)) : Prop :=
  Secure e (fun a => law fun p : (Γ a).seeds × Ω a => ((p.1 : M a), (Γ a).sel p.1 * (Γ a).coin p.2))
    fun a => law fun p : (Γ a).seeds × Bl (Γ a).rows => ((p.1 : M a), (Γ a).sel p.1 * (p.2 : Table (X a)))

namespace Compression
variable [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {G : Type} [Coded G] [Fintype G] {g₀ : G}
  (U : ∀ a, ι a → Keys.Sub (X a)) (A B : ∀ a, BiasedNoise.Chart (X a) G) [∀ a, Coded (A a).Plane]

/-- Invariance under shifts makes the coins secure. The reduction reads a row of the view at the argument 1. -/
theorem secure_rowCoins [HasInput α] [∀ a, Coded (B a).Plane] (h : SecureShifts e U A B g₀) (hX : Listed e X)
    (points : Listed e fun a => X a → F2) (hι : Listed e ι) (planes : Listed e fun a => (A a).Plane) (hH : PTime e H)
    (hA : ∀ a, (A a).Pointed g₀) (hB : ∀ a, (B a).H g₀ = ⊥) (hP : ∀ a, Bl (H a) ≤ (A a).P)
    (rows : ∀ a, Bl (H a)ᶜ ≤ word a) (cols : ∀ a, Bl (H a) ≤ word a)
    (mul : ∀ a o, Bl (H a)ᶜ * (rowParts (A a) g₀ o).map (Keys.overwrite (H a) 0) ≤ word a)
    {r : ∀ a, Option (A a).Lane → ℕ} (g : ∀ a o, V (r a o) →ₗ[F2] (rowParts (A a) g₀ o).map (Keys.overwrite (H a) 0))
    {φ : ∀ a, (∀ o, V (r a o)) ≃ V (len (∀ o, V (r a o)))} (hφ : ∀ a, IsRenaming (φ a))
    (onto : ∀ a o, Function.Surjective (g a o)) :
    SecureCoins e fun a => rowCoins (U a) (B a) (rows a) (cols a) (mul a) (g a) (hφ a) := by
  have : PTime (ext e fun a => (ι a → Table (X a)) × Tables (A a) (B a)) fun p => seedsOf g₀ p.2.1 p.2.2 := by
    unfold seedsOf Tables.m Tables.t
    ptime
  have row (a) (t : Table (X a)) : Keys.overwrite (H a) 0 t = fun x => t fun i => if i ∈ H a then 0 else x i := rfl
  have read := (Secure.pull h (e' := e) fun a => ⟨a, 1⟩).map (fun a => readRow g₀ (H a))
    (by simp only [readRow, row, zeros]; ptime)
  exact read.congr (fun a => readRow_real (U := U a) (hA a) (hB a) (rows a) (cols a) (mul a) (g a) (hφ a) (onto a))
    fun a => readRow_shifted (U := U a) (hA a) (hB a) (hP a)

/-- The spaces of the summand and of the factors are spanned by computed windows. -/
theorem spanned_rowParts {good : ∀ a, Finset (X a) → Prop} (chart : UChart e A)
    (sinks : USpanned e (fun a => (A a).S) c good)
    (legs : USpanned (ext e fun a => (A a).Lane) (fun p => (A p.1).L p.2) (fun p => c p.1) fun p => good p.1) :
    USpanned (ext e fun a => Option (A a).Lane) (fun p => rowParts (A p.1) g₀ p.2) (fun p => c p.1)
      fun p => good p.1 := by
  classical
  obtain ⟨_, _⟩ := And.intro chart.planes chart.frame
  obtain ⟨l, hl, h⟩ := sinks
  obtain ⟨l', hl', h'⟩ := legs
  refine ⟨fun p => p.2.elim (l p.1) fun o => if (A p.1).frame o = g₀ then l' ⟨p.1, o⟩ else [], by ptime, ?_⟩
  rintro ⟨a, _ | o⟩
  · exact h a
  · simp only [rowParts, Option.elim]
    split_ifs
    exacts [h' ⟨a, o⟩, by simp]

/-- Generators for the space of seeds are computed. -/
theorem span_rowSeeds (points : Listed e fun a => X a → F2) (hι : Listed e ι) (planes : Listed e fun a => (A a).Plane)
    (hU : USpan (ext e ι) fun p => U p.1 p.2) (frames : ∀ g, USpan e fun a => (A a).M (B a) g)
    (bases : USpan (ext e fun a => (A a).Lane) fun p => (A p.1).B p.2) :
    USpan e fun a => Submodule.pi Set.univ (rowSeeds (U a) (A a) (B a) g₀) := by
  classical
  have each := USpan.of_forall frames
  let J (a) := ι a ⊕ G ⊕ (A a).Lane
  refine .pi (by ptime) (by ptime) (.sumCases (U := fun p : Σ a, J a => rowSeeds (U p.1) (A p.1) (B p.1) g₀) .var
    ?_ (.sumCases (U := fun (p : Σ q : Σ a, J a, G ⊕ (A q.1).Lane) j =>
      rowSeeds (U p.1.1) (A p.1.1) (B p.1.1) g₀ (.inr j)) .var ?_ ?_)) <;> simp only [rowSeeds]
  exacts [by ptime, .ite (by ptime) .bot (by ptime), by ptime]

/-- **The coins.** They are computed, their seeds are short, and every column is selected with noticeable probability.
They are secure against algorithms wherever the noise is invariant under shifts. -/
theorem exists_coins (hX : Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a)) (hι : Listed e ι)
    (chart : UChart e A) (hH : PTime e H) (hU : USpan (ext e ι) fun p => U p.1 p.2)
    (frames : ∀ g, USpan e fun a => (A a).M (B a) g)
    (bases : USpan (ext e fun a => (A a).Lane) fun p => (A p.1).B p.2) (hA : ∀ a, (A a).Pointed g₀)
    (hB : ∀ a, (B a).H g₀ = ⊥) (hP : ∀ a, Bl (H a) ≤ (A a).P) (rows : ∀ a, Bl (H a)ᶜ ≤ word a)
    (cols : ∀ a, Bl (H a) ≤ word a)
    (sinks : USpanned e (fun a => (A a).S) c fun a W => Bl (W ∩ (H a)ᶜ) ≤ word a ∧ d a ≤ (W ∩ (H a)ᶜ).card)
    (legs : USpanned (ext e fun a => (A a).Lane) (fun p => (A p.1).L p.2) (fun p => c p.1)
      fun p W => Bl (W ∩ (H p.1)ᶜ) ≤ word p.1 ∧ d p.1 ≤ (W ∩ (H p.1)ᶜ).card) [∀ a, Coded (B a).Plane] :
    ∃ (r : α → ℕ) (Γ : ∀ a, BiasedNoise.CoinMaps (word a) (ι a ⊕ G ⊕ (A a).Lane → Table (X a)) (Fin (r a) → F2))
      (_ : ∀ a, Coded (Γ a).Pr), UCoinMaps e Γ (fun a => 2 ^ c a) ∧
      (∀ a, (Γ a).rows = H a ∧ Fintype.card (Γ a).Pr = Fintype.card (A a).Plane ∧
        r a * 2 ^ ((H a).card + d a) ≤ (2 * Fintype.card (A a).Plane + 1) * 2 ^ (c a + Fintype.card (X a)) ∧
        HasCirc (Γ a).sel (2 ^ Fintype.card (X a) * Fintype.card (ι a ⊕ G ⊕ (A a).Lane)) ∧
        ∀ x, 1 / 2 ^ Fintype.card (ι a ⊕ G ⊕ (A a).Lane) ≤ (unifOn (Γ a).seeds).pr fun k => (Γ a).sel k x = 1) ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        SecureShifts e' (fun x => U (ψ x)) (fun x => A (ψ x)) (fun x => B (ψ x)) g₀ →
        SecureCoins e' fun x => Γ (ψ x) := by
  classical
  have planes := chart.planes
  have cube : Listed e fun a => X a → F2 := .tables hX points
  -- Each part is drawn on row 0 by a linear map g, and φ lays the strings for all the parts end to end.
  have parts := spanned_rowParts (g₀ := g₀) A chart sinks legs
  obtain ⟨r, g, hr, circ, hg⟩ := ((parts.mono (fun _ => le_rfl) fun _ _ h => h.2).map_overwrite hH.weaken
    fun _ => 0).exists_sampler (hX.pull _ ptree_ext) (points.pull _ ptree_ext)
  have bits : Listed e fun a => Idx (∀ o, V (r ⟨a, o⟩)) := by ptime
  obtain ⟨φ, -, proj, hφ⟩ := bits.exists_isRenaming
  have mul (a o) := ((parts.spanned ⟨a, o⟩).map_overwrite 0).2
  let Γ (a) := rowCoins (U a) (B a) (rows a) (cols a) (mul a) (fun o => g ⟨a, o⟩) (hφ a)
  let _ (a) : Coded (Γ a).Pr := ‹∀ a, Coded (A a).Plane› a
  refine ⟨_, Γ, inferInstance,
    ⟨by ptime, .len bits, hH, planes, span_rowSeeds U A B cube hι planes hU frames bases, ?selection, ?circuits⟩,
    fun a => ?sizes, fun γ _ e' ψ hψ h => ?secure⟩
  case selection =>
    change PTime _ fun q : Σ a, (ι a ⊕ G ⊕ (A a).Lane → Table (X a)) => fun x : X q.1 → F2 =>
      (∏ j, (1 + q.2 j)) fun i => if i ∈ H q.1 then 0 else x i
    ptime
  case circuits =>
    let lane (q : Σ a, Option ((A a).Plane × Fin 2) × (X a → F2)) : Option (A q.1).Lane :=
      q.2.1.map fun y => (y.1, decide (y.2 = 1))
    have : PTime (ext e _) lane := by unfold lane; ptime
    exact (circ.pull (fun q : Σ a, Option ((A a).Plane × Fin 2) × (X a → F2) => ⟨⟨q.1, lane q⟩, q.2.2⟩)
      ((ptree_ext.node this).node PTime.var.snd)).comp_proj (.app _ _ (proj.pull _ ptree_ext) this)
  case sizes =>
    obtain ⟨short, sel, selected, -⟩ := rowCoins_spec (c := c a) (d := d a) (U a) (B a) (rows a) (cols a) (mul a)
      (fun o => g ⟨a, o⟩) (hφ a) (hA a) (hB a) (hP a) (fun o => (hg ⟨a, o⟩).1) fun o => (hg ⟨a, o⟩).2
    exact ⟨rfl, rfl, short, sel, selected⟩
  case secure =>
    exact (secure_rowCoins _ _ _ h (hX.pull ψ hψ) (cube.pull ψ hψ) (hι.pull ψ hψ) (planes.pull ψ hψ) (hH.pull ψ hψ)
      (fun x => hA (ψ x)) (fun x => hB (ψ x)) (fun x => hP (ψ x)) (fun x => rows (ψ x)) (fun x => cols (ψ x))
      (fun x => mul (ψ x)) (fun x o => g ⟨ψ x, o⟩) (fun x => hφ (ψ x)) fun x o => (hg ⟨ψ x, o⟩).2 :)

end Compression
end NoAdvice
