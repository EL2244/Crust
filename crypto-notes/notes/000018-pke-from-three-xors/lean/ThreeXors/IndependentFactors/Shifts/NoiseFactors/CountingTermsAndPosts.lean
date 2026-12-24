import ThreeXors.IndependentFactors.CopyAndOpen.OpeningsFromPads
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ToolsFromCodes
import Foundations.Math.CardMaps

/-! # Counting names, unknown terms and posts

The counting of Lemma 25.20(d), for abstract index sets and with other exponents. `CardLe U α a` says that `α` has at
most `U ^ a` elements, in the paper's words that it has exponent `a`. With enough regions, everything gets a chunk
string of its own (`Geo.Few.exists_words`), and the loss of the hybrids is a power of the number of chunks
(`Coding.count_le`). -/

open scoped Classical

noncomputable section

namespace Pke

namespace CardLe
variable {α : Type} {U a : ℕ}

/-- `CardLe` from a bound on `Fintype.card`. -/
theorem of_card_le [Fintype α] (hU : 2 ≤ U) (h : Fintype.card α ≤ U ^ a) : CardLe U α a :=
  ⟨hU, inferInstance, Nat.card_eq_fintype_card.trans_le h⟩

theorem card_le [Fintype α] (h : CardLe U α a) : Fintype.card α ≤ U ^ a := Nat.card_eq_fintype_card.ge.trans h.le

/-- Change of base in a cardinality bound, from `U` to `H`. -/
theorem of_le_pow {H r : ℕ} (h : CardLe U α a) (hH : 2 ≤ H) (hU : U ≤ H ^ r) : CardLe H α (r * a) :=
  ⟨hH, h.finite, h.le.trans (pow_le_pow_mul hU a)⟩

end CardLe

namespace IndependentFactors

open Pke.Keys Classical

/-- There are at most `3 ^ m` bit strings of length at most `m`. -/
theorem card_word_le (m : ℕ) : Nat.card (Word m) ≤ 3 ^ m := by
  simpa using Nat.card_le_card_of_injective _ (Naming.entries Bool m).injective

/-- Up to `2 ^ m` objects get different bit strings of length at most `m`. -/
theorem exists_injective_word {α : Type} [Fintype α] {m : ℕ} (h : Fintype.card α ≤ 2 ^ m) :
    ∃ f : α → Word m, f.Injective :=
  let ⟨c⟩ := Naming.nonempty_of_card_le (H := Bool) (Fintype.card_bool.symm ▸ h)
  ⟨fun x => ⟨c.f x, (c.length x).le⟩, fun _ _ e => c.inj (congrArg Subtype.val e)⟩

/-- A length of bit strings that suffices to name `U ^ e` objects, and for which the number of strings is still a power
of `U`. -/
theorem exists_word_length {U : ℕ} (hU : 2 ≤ U) (e : ℕ) : ∃ m, U ^ e ≤ 2 ^ m ∧ 3 ^ m ≤ U ^ (2 * e + 2) := by
  have pos : U ^ e ≠ 0 := pow_ne_zero _ (by omega)
  refine ⟨Nat.log 2 (U ^ e) + 1, (Nat.lt_pow_succ_log_self one_lt_two _).le, ?_⟩
  calc 3 ^ (Nat.log 2 (U ^ e) + 1) ≤ (2 ^ 2) ^ (Nat.log 2 (U ^ e) + 1) := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ Nat.log 2 (U ^ e) * 2) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, pow_succ 2 (Nat.log ..)]
    _ ≤ (U ^ e * U) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_log_le_self 2 pos) hU) _
    _ = U ^ (2 * e + 2) := by rw [← pow_succ, ← pow_mul, mul_comm, Nat.mul_succ]

/-- A copy has no more posts than its data have components. -/
theorem Plan.cardLe_posts {X Ta Nm Cl : Type} [DecidableEq X] [Fintype Cl] {P : Pairs X} {T : PadTree X}
    (π : Plan P T Cl Ta Nm) {U a b : ℕ} (hA : CardLe U P.A a) (hB : CardLe U P.B b) :
    CardLe U (Σ o, π.copy.Post o) (max a b + 1) :=
  .of_card_le hA.two_le ((π.card_posts.trans Fintype.card_sum.symm).trans_le (hA.sum hB).card_le)

namespace Lane

variable {Nd : Type} {C : Codes} {X : Type}

/-- A number of regions that suffices for all names, when the basic index sets have exponent `a` and the sharing has `b`
stages and descent data with the number `m`. It plays the part of k in Lemma 25.20. -/
def areas (a b m : ℕ) : ℕ := 272 * a + 2 ^ b * (4 * a + 14 * m + 8)

/-- `areas` exceeds the exponents of the names outside the sharing, and that of the number of aggregates. -/
theorem le_areas (a b m : ℕ) : 272 * a + 8 * (b + 1) ≤ areas a b m :=
  Nat.add_le_add_left (mul_comm 8 _ ▸ Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_add_left ..)) _

/-- The names of the shares fit into `areas a b m` regions. -/
theorem _root_.Pke.IndependentFactors.Fall.width_le_areas [Fintype X] [DecidableEq X] {σ : System Nd C X}
    (F : Fall σ) {m : ℕ} (hm : F.m ≤ m) (a b : ℕ) : F.width b (4 * a) ≤ areas a b m :=
  (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left ..)

/-- All basic index sets have exponent `a`, for the base `U`. -/
structure Geo.Few (g : Geo X) (U a : ℕ) : Prop where
  pos : 0 < a
  lanes : CardLe U g.Ln a
  inputs : CardLe U g.V a
  legs : CardLe U g.Leg a
  conts : CardLe U g.Cont a
  sites : CardLe U g.Site a
  edges : CardLe U g.Ed a
  roots : CardLe U g.Root a
  cores : CardLe U g.Core a

namespace Geo.Few
variable {g : Geo X} {U a : ℕ} (h : g.Few U a)
include h

theorem two_le : 2 ≤ U := h.lanes.two_le

/-- The number of edge names. -/
theorem pairs : CardLe U g.Pair (2 * a) := (h.sites.prod h.edges).mono

/-- The number of input names. -/
theorem prims : CardLe U g.Prim (2 * a) := (h.conts.prod h.inputs).mono

/-- The number of names. -/
theorem names : CardLe U g.Name (3 * a) := (h.pairs.sum h.prims).mono (by have := h.pos; omega)

/-- The number of boxes. -/
theorem cells : CardLe U g.Cell (7 * a) :=
  (h.legs.sum (h.conts.sum (h.names.prod (h.cores.prod (.bool h.two_le))))).mono (by have := h.pos; omega)

/-- The number of links. -/
theorem pRoots : CardLe U g.PRoot (5 * a) :=
  have bit : CardLe U F2 1 := .of_le h.two_le (by simpa using h.two_le)
  ((h.pairs.prod h.cores).sum (h.prims.prod (h.cores.prod bit))).mono (by have := h.pos; omega)

/-- The number of terms in the rows (I) to (IV), before they are expanded along edges. -/
theorem termsAtStacks : CardLe U g.VDebt (8 * a) := by
  let f : g.VDebt → g.Root × g.Leg ⊕ g.Prim × g.Core × g.Leg ⊕ g.Prim × g.Core × g.Core × Bool ⊕
      g.Pair × g.Core × g.Core × g.Site
    | .root ρ d _ => .inl (ρ, d)
    | .leg u l d _ => .inr (.inl (u, l, d))
    | .half u l l' a => .inr (.inr (.inl (u, l, l', a)))
    | .tail v l l' σ _ => .inr (.inr (.inr (v, l, l', σ)))
  refine (((h.roots.prod h.legs).sum ((h.prims.prod (h.cores.prod h.legs)).sum
    ((h.prims.prod (h.cores.prod (h.cores.prod (.bool h.two_le)))).sum
      (h.pairs.prod (h.cores.prod (h.cores.prod h.sites)))))).of_injective (f := f) fun x y e => ?_).mono
    (by have := h.pos; omega)
  cases x <;> cases y <;> simp_all [f]

/-- The number of unknown terms in the rows (V) to (VII). -/
theorem termsAtInputs : CardLe U g.IDebt (7 * a) := by
  let f : g.IDebt → g.Pair × g.Core × g.Core × g.V ⊕ g.Pair × g.Core × g.Leg × g.V ⊕ g.Cont
    | .mask v l l' i _ => .inl (v, l, l', i)
    | .leg v l d i _ _ => .inr (.inl (v, l, d, i))
    | .shift c => .inr (.inr c)
  refine (((h.pairs.prod (h.cores.prod (h.cores.prod h.inputs))).sum
    ((h.pairs.prod (h.cores.prod (h.legs.prod h.inputs))).sum h.conts)).of_injective (f := f) fun x y e => ?_).mono
    (by have := h.pos; omega)
  cases x <;> cases y <;> simp_all [f]

/-- The number of unknown terms. -/
theorem debts : CardLe U g.Debt (10 * a) :=
  ((h.termsAtStacks.prod h.edges).sum h.termsAtInputs).mono (by have := h.pos; omega)

end Geo.Few

/-- With enough regions the injective maps of a factor naming exist: bit strings for the unknown terms, and chunk
strings for the pairs of a box and a bit string, the triples from `N`, the names and the unknown terms. -/
theorem Geo.Few.exists_words {g : Geo X} {N : Type} {a : ℕ} (h : g.Few (Fintype.card C.Chunk) a)
    (hN : CardLe (Fintype.card C.Chunk) N a) (hK : 27 * a + 2 ≤ Fintype.card C.Area) :
    ∃ (m : ℕ) (bits : g.Debt → Word m), bits.Injective ∧ 3 ^ m ≤ Fintype.card C.Chunk ^ (20 * a + 2) ∧
      Nonempty (g.Cell × Word m ↪ Wd C) ∧ Nonempty (N × N × N ↪ Wd C) ∧ Nonempty (g.Name ↪ Wd C) ∧
      Nonempty (g.Debt ↪ Wd C) := by
  have key {α : Type} {e : ℕ} (hα : CardLe (Fintype.card C.Chunk) α e) (he : e ≤ 27 * a + 2 := by omega) :
      Nonempty (α ↪ Wd C) :=
    (hα.mono (he.trans hK)).nonempty_embedding (by simp)
  obtain ⟨m, debts, words⟩ := exists_word_length h.two_le (10 * a)
  rw [← mul_assoc] at words
  obtain ⟨bits, hbits⟩ := exists_injective_word (h.debts.card_le.trans debts)
  exact ⟨m, bits, hbits, words, key (h.cells.prod ⟨h.two_le, .of_injective _ (Naming.entries Bool m).injective,
    (card_word_le m).trans words⟩), key (hN.prod (hN.prod hN)), key h.names, key h.debts⟩

namespace Coding
variable [Fintype Nd] [Fintype X] [DecidableEq X] {g : Geo X} {σ : System Nd C X} (κ : Coding g σ) {U a T : ℕ}

omit [Fintype X] in
/-- A bound on the number of indices of products of pads. -/
theorem _root_.Pke.CardLe.padNodes {J : Type} [Fintype J] (h : CardLe U (Nd × J) a) (e lam : ℕ) :
    CardLe U (σ.padTree J e lam).Node a :=
  h.of_injective (Subtype.val_injective.prodMap Function.injective_id)

/-- Bounds by one exponent `T` give the bounds by `M` that `Laws.holds` assumes. -/
theorem bounds {M : ℕ} (hM : Fintype.card C.Chunk ^ T ≤ M) (b : κ.b < T)
    (nodes : CardLe (Fintype.card C.Chunk) (Nd × κ.J) T) (sorts : CardLe (Fintype.card C.Chunk) κ.Sr T)
    (m : 3 ^ κ.m ≤ Fintype.card C.Chunk ^ T) (words : ∀ s, (κ.fall s).width κ.b κ.l ≤ T) :
    2 ≤ M ∧ 3 ^ κ.m ≤ M ∧ Fintype.card (Nd × κ.J) ≤ M ∧ κ.b ≤ M ∧ Fintype.card κ.Sr ≤ M ∧
      ∀ s, Fintype.card C.Chunk ^ (κ.fall s).width κ.b κ.l ≤ M :=
  have two := nodes.two_le
  have lt : T < M := (Nat.lt_pow_self two).trans_le hM
  ⟨by omega, m.trans hM, nodes.card_le.trans hM, by omega, sorts.card_le.trans hM,
    fun s => (Nat.pow_le_pow_right (by omega) (words s)).trans hM⟩

/-- The loss of the hybrids has exponent `5 * T`, if `T` bounds the exponents of the ingredients. -/
theorem count_le (h : g.Few (Fintype.card C.Chunk) a) (ha : 10 * a ≤ T)
    (nodes : CardLe (Fintype.card C.Chunk) (Nd × κ.J) T) (sorts : CardLe (Fintype.card C.Chunk) κ.Sr T)
    (frames : CardLe (Fintype.card C.Chunk) g.G T) (letters : CardLe (Fintype.card C.Chunk) κ.setting.Letter T)
    (m : 3 ^ κ.m ≤ Fintype.card C.Chunk ^ T) (words : ∀ s, (κ.fall s).width κ.b κ.l ≤ T) :
    κ.setting.count ≤ Fintype.card C.Chunk ^ (5 * T) := by
  have two := h.two_le
  have := h.pos
  -- the shares and the revealed tables
  have comps : CardLe _ (κ.full.Node × κ.full.Node) (T + T) := (nodes.padNodes ..).prod (nodes.padNodes ..)
  have prods : CardLe _ κ.share.J (T + T) :=
    sorts.sigma fun s => (CardLe.of_card_le two (κ.listed s).nameJ.card_le).mono (words s)
  have shown : CardLe _ κ.setting.Shown _ :=
    letters.sum (h.lanes.sum (h.lanes.sum (frames.sum (h.lanes.prod (.bool two)))))
  -- the posts of the opening and of the three copies
  have opening : CardLe _ (Σ x, κ.setting.opening.Post x) (7 * a + (T + (1 + (T + T)))) :=
    h.cells.sigma fun x => .of_card_le two (((κ.chain _).card_post_le κ.bits ⟨x, rfl⟩).trans
      (mul_le_pow_add m (mul_le_pow_add (two.trans_eq (pow_one _).symm) comps.card_le)))
  have unit : CardLe (Fintype.card C.Chunk) Unit 0 := .of_card_le two (by simp)
  have norm := κ.norm.cardLe_posts (h.debts.prod (unit.prod comps)) (h.debts.prod comps)
  have second := κ.second.cardLe_posts (h.pairs.prod comps) (h.pairs.prod comps)
  have third := κ.third.cardLe_posts prods prods
  -- each of the eleven summands has exponent `5 * T - 4`
  have key {α : Type} {_ : Fintype α} {e : ℕ} (hα : CardLe (Fintype.card C.Chunk) α e)
      (he : e ≤ 5 * T - 4 := by omega) : Fintype.card α ≤ Fintype.card C.Chunk ^ (5 * T - 4) := (hα.mono he).card_le
  have one := Nat.one_le_pow (5 * T - 4) _ (Nat.zero_lt_two.trans_le two)
  refine (le_pow_add 4 two (l := 5 * T - 4) ?_).trans_eq (congrArg _ (by omega))
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (key h.cells) (key h.debts)) (key h.pRoots)) (key h.names)) (key prods)) (key shown)) (key opening))
    (key norm)) (key second)) (key third)) one).trans (by omega)

end Coding

end Lane

end IndependentFactors

end Pke
