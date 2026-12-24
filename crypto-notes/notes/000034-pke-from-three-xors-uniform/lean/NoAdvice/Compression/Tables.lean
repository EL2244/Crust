import NoAdvice.Compression.NoiseSystem
import NoAdvice.PublicKeys.Compressing
import ThreeXors.Compression.RunningTime.ComputedEncodingTables

/-! # Noisy tables from a noise system

This is the second half of Proposition 20.2. The scheme publishes the coordinates of its seeds in a basis. The reduction
is given the seeds themselves, and finds their coordinates by Gaussian elimination. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice.Compression
open Pke Pke.Keys Pke.Keys.W Pke.Obf Pke.IndependentFactors Unif

/-! ## Equalities of laws

In each of them, `back` takes a seed to its coordinates. -/

section
variable {X : Type} [Fintype X] [DecidableEq X] {p d σ Z r r' c n₁ n₂ D : ℕ} {C : BiasedNoise.BlockSystem X p d σ Z}
  (χ : BlockChart C r r' c n₁ n₂ D)

/-- The selected columns of row 0 of a random table f, in terms of the seed and in terms of its coordinates. -/
theorem law_columns {back : C.M' → V r'} (inverse : ∀ k, back (χ.second.point k) = k) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (f : Ω → Table X) : (law fun q : V r' × Ω => (q.1, χ.tables.columns q.1 * fun i => f q.2 (χ.point (0, i)))) =
      law fun q : C.coins.seeds × Ω => (back q.1, fun i => (C.coins.sel q.1 * f q.2) (χ.point (0, i))) := by
  rw [law_prod, law_prod]
  refine Eq.trans ?_ (congrArg (·.bind fun k => law fun ω =>
    (back k, fun i => (C.coins.sel k * f ω) (χ.point (0, i)))) χ.second.law_point)
  simp only [law_bind, inverse]
  rfl

/-- The noisy table of a cell program is the encoding of its words, seen on the public set. -/
theorem law_noisyTable {back : C.M → V r} (inverse : ∀ k, back (χ.first.point k) = k) (P : Cellwise (V n₁) (V n₂) C.Ω) :
    (law fun q : V r × C.samplers.Raw (Wire C.coins.Pr) => (q.1, χ.tables.ind q.1 * χ.tables.table ((), P) q.2)) =
      (seenOn ⟨unifOn C.seeds, C.ind⟩ (law (C.blocks.text (cubicShape C.coins.Pr) (χ.words.words () P)))).map
        fun v => (back v.1, fun y => v.2.2 (χ.point y)) := by
  have table (ρ) : χ.tables.table ((), P) ρ = fun y =>
    C.blocks.text (cubicShape C.coins.Pr) (χ.words.words () P) (C.samplers.sample ρ) (χ.point y) := by exact rfl
  simp only [table]
  generalize C.blocks.text (cubicShape C.coins.Pr) (χ.words.words () P) = text
  rw [law_prod, ← law_comp C.samplers.law_sample text, ← χ.first.law_point]
  simp only [seenOn, law_bind, Law.bind_map, Law.map_map, inverse, mul_comm (χ.tables.ind _)]
  exact rfl

/-- Cell programs with the same table give inputs with the same output. -/
theorem sameOutput_words {k} {P P' : Cellwise (V n₁) (V n₂) C.Ω}
    (eq : P.table (χ.tables.coin k) = P'.table (χ.tables.coin k)) :
    SameOutput C.blocks (cubicShape C.coins.Pr) (χ.words.words () P, χ.words.words () P') := by
  obtain ⟨t, run, out⟩ := χ.words.exists_runs () P
  obtain ⟨t', run', out'⟩ := χ.words.exists_runs () P'
  exact ⟨χ.words.words_mem 0 P, χ.words.words_mem 0 P', t, t', run, run',
    out.trans (Eq.trans (funext fun _ => congrFun eq _) out'.symm)⟩

end

/-! ## What the reduction computes -/

variable {α : Type} {e : α → Unif.Tree}

/-- A bijection whose table is computed is inverted by looking through the table. -/
theorem ptime_inverse {A B : α → Type} [∀ a, Coded (A a)] [∀ a, Finite (A a)] [∀ a, Coded (B a)] (f : ∀ a, A a ≃ B a)
    (hf : PTime e fun a => ⇑(f a)) : PTime (ext e B) fun p => (f p.1).symm p.2 := by
  obtain ⟨o, ho, eq⟩ := hf.exists_preimage fun a => (f a).injective
  have found : PTime (ext e B) fun p => some ((f p.1).symm p.2) := ho.congr fun p => by
    have := eq p.1 (f p.1 ((f p.1).symm p.2)) some fun _ => none
    rw [(f p.1).injective.extend_apply, Equiv.apply_symm_apply] at this
    exact this.trans (by cases o p.1 p.2 <;> rfl)
  exact PTree.fst found

/-- Coordinates on a computed subspace, which are computed in both directions. -/
theorem exists_coordinates {M : α → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)] [∀ a, Finite (M a)]
    [∀ a, Bits (M a)] [∀ a, LinearBits (M a)] [∀ a, Coded (M a)] [∀ a, Coded (Idx (M a))] {U : ∀ a, Submodule F2 (M a)}
    (h : USpan e U) (hM : PSpace e M) {Z : α → ℕ} (hZ : ∀ a, len (M a) ≤ Z a) :
    ∃ (r : α → ℕ) (x : ∀ a, Coordinates (U a) (r a) (Z a * (Z a + 1))) (back : ∀ a, M a → V (r a)), PTime e r ∧
      (PTime (ext e fun a => V (r a)) fun q => (x q.1).point q.2) ∧ (PTime (ext e M) fun q => back q.1 q.2) ∧
      ∀ a c, back a ((x a).point c) = c := by
  obtain ⟨v, hv, basis⟩ := h.exists_basis hM
  let b (a) := (Module.Basis.span (basis a).1).map (.ofEq _ _ (basis a).2)
  choose x eq using fun a => exists_coordinates_of_equiv (hZ a) (b a).equivFun
  have point (a c) : (x a).point c = ∑ i, c i • v a i := by simp [eq, b]
  have dim := PTime.of_listed_fin hv.listed
  have := hM.pAdd
  obtain ⟨_, _, -⟩ := id hM
  -- The matrix S writes every vector of the subspace in terms of the basis v.
  obtain ⟨S, hS, solves⟩ := PTime.exists_solver (e := e) (v := fun a i => bits (v a i)) (by ptime) hM.idx
  refine ⟨_, x, fun a m i => ∑ k, bits m k * S a k i, dim, PTime.congr (by ptime) fun q => point q.1 q.2, by ptime,
    fun a c => Function.LeftInverse.injective (x a).coord_point (Faithful.inj ?_)⟩
  let L := (AddMonoidHom.mk' (bits : M a → _) fun _ _ => funext fun _ => LinearBits.bit_add ..).toZModLinearMap 2
  have linear (c) : bits ((x a).point c) = ∑ i, c i • bits (v a i) := by
    rw [point]
    exact (map_sum L ..).trans (Finset.sum_congr rfl fun _ _ => L.map_smul ..)
  exact (linear _).trans (solves a _ ((Submodule.mem_span_range_iff_exists_fun F2).2 ⟨c, (linear c).symm⟩)).symm

/-- The words of a cell program are computed if the rows, the columns and the parts of the coins are. -/
theorem ptime_seededWords {X Row Col K Ω : α → Type} [∀ a, Fintype (X a)] [∀ a, Coded (X a)] [∀ a, Finite (Row a)]
    [∀ a, Coded (Row a)] [∀ a, Finite (Col a)] [∀ a, Coded (Col a)] [∀ a, Bits (Ω a)] [∀ a, Zero (Ω a)]
    [∀ a, Coded (Ω a)] {word : ∀ a, Keys.Sub (X a)} {σ : α → ℕ}
    (Γ : ∀ a, SeededWords (word a) (Row a) (Col a) (K a) Unit (Ω a) (σ a)) [∀ a, Coded (Γ a).Pr]
    (points : Unif.Listed e fun a => X a → F2) (products : Unif.Listed e fun a => (Γ a).Pr)
    (cell : PTime (ext e fun a => X a → F2) fun q => (Γ q.1).e q.2)
    (part : PTime (ext e fun a => Option ((Γ a).Pr × Fin 2) × Ω a × Col a) fun q =>
      (Γ q.1).part q.2.1 () q.2.2.1 q.2.2.2) :
    PTime (ext e fun a => Cellwise (Row a) (Col a) (Ω a)) fun q => (Γ q.1).words () q.2 := by
  classical
  let entry (a) (P : Cellwise (Row a) (Col a) (Ω a)) (w : Wire (Γ a).Pr) (y : Row a × Col a) : F2 := w.elim
    (fun s => (Γ a).part s.2 () ((P.1 s.1).1 y.1) y.2 + if s.2 = none then (P.1 s.1).2.1 y.1 + (P.1 s.1).2.2 y.2 else 0)
    fun i => if i = 0 then P.2.1 y.2 else if i = 1 then P.2.2.1 y.1 else if i = 2 then P.2.2.2 y.2 else 0
  have eq (a P w x) : (Γ a).words () P w x = entry a P w ((Γ a).e x) := by
    rcases w with ⟨_, _ | _⟩ | i
    · simp [SeededWords.words, entry, add_assoc]
    · simp [SeededWords.words, entry]
    · fin_cases i <;> rfl
  have time : PTime (ext e fun a => Cellwise (Row a) (Col a) (Ω a) × Wire (Γ a).Pr × Row a × Col a) fun q =>
    entry q.1 q.2.1 q.2.2.1 q.2.2.2 := by unfold entry; ptime
  clear_value entry
  exact PTime.congr (f := fun q w x => entry q.1 q.2 w ((Γ q.1).e x)) (by ptime) fun q => funext₂ (eq q.1 q.2)

variable {X : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (X a)] {p d σ Z : α → ℕ}
  {C : ∀ a, BiasedNoise.BlockSystem (X a) (p a) (d a) (σ a) (Z a)} [∀ a, BlockCodes (C a)]

section Chart
variable {r r' c n₁ n₂ D : α → ℕ} (χ : ∀ a, BlockChart (C a) (r a) (r' a) (c a) (n₁ a) (n₂ a) (D a))
  (point : PTime (ext e fun a => V (n₁ a) × V (n₂ a)) fun q => (χ q.1).point q.2)
  (hn₁ : PTime e n₁) (rows : Unif.Listed e fun a => V (n₁ a)) (cols : Unif.Listed e fun a => V (n₂ a))
include point hn₁ rows cols

/-- The input of the noisy encoding is computed from a cell program. -/
theorem ptime_words (h : UBlockSystem e C) :
    PTime (ext e fun a => Cellwise (V (n₁ a)) (V (n₂ a)) (C a).Ω) fun q => (χ q.1).words.words () q.2 := by
  have cell : PTime (ext e fun a => X a → F2) fun q => (χ q.1).words.e q.2 :=
    ptime_inverse (fun a => (χ a).words.e.symm) (.lam (by ptime) point)
  have part : PTime (ext e fun a => (Option ((C a).coins.Pr × Fin 2) × (X a → F2)) × (C a).Ω) fun q =>
      (C q.1).coins.part q.2.1.1 q.2.2 q.2.1.2 :=
    (h.part.ptime (h.short.pull _ ptree_ext) (.const F2))⟪fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩⟫
  exact ptime_seededWords (fun a => (χ a).words) (h.coords.tables h.points) h.products cell
    part⟪fun q => ⟨q.1, (q.2.1, (χ q.1).point (0, q.2.2.2)), q.2.2.1⟩⟫

/-! ## The reductions -/

variable [HasInput α]

omit rows in
/-- The coins of the tables are those of the noise system, read on row 0. -/
theorem secure_coin (coins : SecureCoins e fun a => (C a).coins) (back : ∀ a, (C a).M' → V (r' a))
    (hback : PTime (ext e fun a => (C a).M') fun q => back q.1 q.2)
    (inverse : ∀ a c, back a ((χ a).second.point c) = c) :
    Secure e (fun a => law fun q : V (r' a) × (C a).Ω => (q.1, (χ a).tables.columns q.1 * (χ a).tables.coin q.1 q.2))
      fun a => law fun q : V (r' a) × (V (n₂ a) → F2) => (q.1, (χ a).tables.columns q.1 * q.2) := by
  refine (Secure.map coins fun a v => (back a v.1, fun i => v.2 ((χ a).point (0, i)))).congr
    (fun a => Eq.trans ?_ (law_columns (χ a) (inverse a) (C a).coins.coin))
    fun a => Eq.trans ?_ (law_columns (χ a) (inverse a) (Subtype.val : Bl (C a).coins.rows → _))
  · exact law_congr fun q => congrArg (fun t => (q.1, (χ a).tables.columns q.1 * t))
      ((C a).coins.words_coin (rowCol_fst (χ a).rows (χ a).cols) (rowCol_snd _ _) (C a).part_circ q.2)
  · exact (law_comp_snd (fun _ => law_row _ (rowCol_snd (χ a).rows (χ a).cols) 0)
      fun q : V (r' a) × (V (n₂ a) → F2) => (q.1, (χ a).tables.columns q.1 * q.2)).symm

omit hn₁ in
/-- Cell programs with the same table have noisy tables that look alike, because the encoding hides its input. -/
theorem secure_table (noise : SecureNoise e (fun a => (C a).blocks) fun a => ⟨unifOn (C a).seeds, (C a).ind⟩)
    (products : Unif.Listed e fun a => (C a).coins.Pr)
    (words : PTime (ext e fun a => Cellwise (V (n₁ a)) (V (n₂ a)) (C a).Ω) fun q => (χ q.1).words.words () q.2)
    (back : ∀ a, (C a).M → V (r a)) (hback : PTime (ext e fun a => (C a).M) fun q => back q.1 q.2)
    (inverse : ∀ a c, back a ((χ a).first.point c) = c) :
    Secure (sub (ext e fun a =>
          V (r' a) × Cellwise (V (n₁ a)) (V (n₂ a)) (C a).Ω × Cellwise (V (n₁ a)) (V (n₂ a)) (C a).Ω)
        fun k => k.2.2.1.table ((χ k.1).tables.coin k.2.1) = k.2.2.2.table ((χ k.1).tables.coin k.2.1))
      (fun k => law fun q : V (r k.1.1) × _ =>
        (q.1, (χ k.1.1).tables.ind q.1 * (χ k.1.1).tables.table ((), k.1.2.2.1) q.2))
      fun k => law fun q : V (r k.1.1) × _ =>
        (q.1, (χ k.1.1).tables.ind q.1 * (χ k.1.1).tables.table ((), k.1.2.2.2) q.2) := by
  have shape := uGateShape_cubicShape (ι := fun a => (C a).coins.Pr) products
  have wires : Unif.Listed e fun a => Wire (C a).coins.Pr := by ptime
  have hides := noise.hides_input (P := fun a => cubicShape (C a).coins.Pr) (fun a => (C a).spaces) wires shape.coef
    shape.out
  exact Secure.through hides
    (fun k => ⟨⟨k.1.1, (χ k.1.1).words.words () k.1.2.2.1, (χ k.1.1).words.words () k.1.2.2.2⟩,
      sameOutput_words (χ k.1.1) k.2⟩)
    (fun k v => (back k.1.1 v.1, fun y => v.2.2 ((χ k.1.1).point y)))
    (fun k => law_noisyTable (χ k.1.1) (inverse _) k.1.2.2.1) fun k => law_noisyTable (χ k.1.1) (inverse _) k.1.2.2.2

end Chart

/-- **Proposition 20.2, second part.** A computed noise system has computed coordinates for its seeds, rows and columns.
The resulting noisy tables are secure against algorithms wherever the system is. -/
theorem exists_tables (h : UBlockSystem e C) :
    ∃ (r r' c n₁ n₂ D : α → ℕ) (χ : ∀ a, BlockChart (C a) (r a) (r' a) (c a) (n₁ a) (n₂ a) (D a)),
      UBlockChart e χ ∧ (∀ a, D a ≤ d a) ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (SecureSystem e' fun x => C (ψ x)) → SecureTables e' fun x => (χ (ψ x)).tables := by
  -- We take the chart of Three XORs, with coordinates on the seeds that can be inverted.
  obtain ⟨r, x, back, hr, hx, hback, inverse⟩ := exists_coordinates h.seeds h.first
    (Z := fun a => len (C a).M + len (C a).M') fun _ => Nat.le_add_right ..
  obtain ⟨r', x', back', hr', hx', hback', inverse'⟩ := exists_coordinates h.seeds' h.second
    (Z := fun a => len (C a).M + len (C a).M') fun _ => Nat.le_add_left ..
  obtain ⟨_, _, _, n₁, n₂, D, χ₀, ⟨⟨-, -, hn₁, hn₂⟩, -, -, point, span⟩, -, small⟩ := h.exists_chart
  let χ (a) : BlockChart (C a) _ _ _ _ _ _ := ⟨x a, x' a, (χ₀ a).rows, (χ₀ a).cols, (χ₀ a).span, (χ₀ a).thin_le⟩
  have hχ : UBlockChart e χ := ⟨⟨hr, hr', hn₁, hn₂⟩, hx, hx', point, span⟩
  replace inverse : ∀ a c, back a ((χ a).first.point c) = c := inverse
  replace inverse' : ∀ a c, back' a ((χ a).second.point c) = c := inverse'
  clear_value χ
  have rows := (hχ.uTables h).listed_rows
  have cols := (hχ.uTables h).listed_cols
  refine ⟨r, r', _, n₁, n₂, D, χ, hχ, small, fun γ _ e' ψ hψ secure => ?_⟩
  have point := ptime_along hχ.point ψ hψ
  have words := ptime_along (ptime_words χ hχ.point hn₁ rows cols h) ψ hψ
  have coin := secure_coin (fun x => χ (ψ x)) point (hn₁.pull ψ hψ) (cols.pull ψ hψ) secure.coins
    (fun x => back' (ψ x)) (ptime_along hback' ψ hψ :) fun x => inverse' (ψ x)
  have table := secure_table (fun x => χ (ψ x)) point (rows.pull ψ hψ) (cols.pull ψ hψ) secure.noise
    (h.products.pull ψ hψ) words (fun x => back (ψ x)) (ptime_along hback ψ hψ :) fun x => inverse (ψ x)
  exact ⟨coin, table⟩

end NoAdvice.Compression
