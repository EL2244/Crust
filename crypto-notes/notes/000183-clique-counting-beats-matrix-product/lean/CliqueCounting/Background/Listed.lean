import CliqueCounting.Background.Lookup

/-!
# Finite sets that a word RAM can list

These are the sets that index the tables of the algorithm: vertices, tuples, labels, and the subset of the kept pairs.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset
open Fintype (card)

variable {X : Type} [Stored X] {I J W : X → Type} [∀ a, Stored (I a)] [∀ a, Stored (J a)] [∀ a, Stored (W a)] {T N k : X → ℕ}

/-- The elements of `I a` are numbered, and the numbering can be looked up in both directions. -/
def Listed (T : X → ℕ) (I : X → Type) [∀ a, Stored (I a)] : Prop :=
  ∃ (N : X → ℕ) (e : ∀ a, I a ≃ Fin (N a)), Fast T N ∧ (Lookup T fun a i => e a i) ∧ Lookup T fun a i => (e a).symm i

/-- There is an injection of `I a` into `J a` that can be looked up in both directions. -/
def Embeds (T : X → ℕ) (I J : X → Type) [∀ a, Stored (I a)] [∀ a, Stored (J a)] : Prop :=
  ∃ (ι : ∀ a, I a → J a) (π : ∀ a, J a → Option (I a)), Lookup T ι ∧ Lookup T π ∧ ∀ a, Function.IsPartialInv (ι a) (π a)

namespace Listed

theorem weaken (h : Listed T I) : Listed (fun b : Σ a, W a => T b.1) fun b => I b.1 :=
  let ⟨_, e, hN, he, he'⟩ := h
  ⟨_, fun b => e b.1, hN.weaken, he.weaken, he'.weaken⟩

theorem fin (hN : Fast T N) : Listed T fun a => Fin (N a) := ⟨N, fun _ => .refl _, hN, .self, .self⟩

theorem unit : Listed T fun _ => Unit := ⟨fun _ => 1, fun _ => finOneEquiv.symm, .const 1, .const (.const 0), .const .unit⟩

theorem prod (hI : Listed T I) (hJ : Listed T J) : Listed T fun a => I a × J a := by
  obtain ⟨N, e, hN, number, element⟩ := hI
  obtain ⟨N', e', hN', number', element'⟩ := hJ
  have width : Lookup T fun a (t : Fin (N a * N' a)) => (t.val, N' a) := Lookup.self.finVal.pair (.const hN')
  refine ⟨_, fun a => ((e a).prodCongr (e' a)).trans finProdFinEquiv, hN.mulNat hN', .of_finVal ?_, .pair ?_ ?_⟩
  · exact (((number.comp Lookup.self.fst).pair (number'.comp Lookup.self.snd)).pair (.const hN')).map fun h =>
      h.fst.snd.finVal.addNat (h.snd.mulNat h.fst.fst.finVal)
  · exact element.comp (φ := fun _ t => t.divNat) (.of_finVal (width.map fun h => h.fst.divNat h.snd))
  · exact element'.comp (φ := fun _ t => t.modNat) (.of_finVal (width.map fun h => h.fst.modNat h.snd))

/-- Tuples are numbered by reading them as digits. -/
theorem of_powers {q : X → ℕ} (hk : Short T k) (hq : Fast T q) (total : Fast T fun a => q a ^ k a)
    (powers : Fast T fun a (i : Fin (k a)) => q a ^ i.val) : Listed T fun a => Fin (k a) → Fin (q a) := by
  refine ⟨_, fun _ => finFunctionFinEquiv, total, .of_finVal ?_, ?_⟩
  · exact (Lookup.self.pair (.const powers)).map_short hk fun hk h => hk.sum _
      ((Fast.app _ _ h.fst.weaken .var).finVal.mulNat (.app (fun p (i : Fin _) => q _ ^ i.val) _ h.snd.weaken .var))
  · refine (Lookup.self.pair (.const (powers.pair hq))).map_short hk fun hk h => hk.array _ ?_
    exact ((h.fst.finVal.weaken.divNat (.app _ _ h.snd.fst.weaken .var)).modNat h.snd.snd.weaken).ofToNat fun _ => rfl

/-- Tuples of a constant length. -/
theorem tuples (hN : Fast T N) (k : ℕ) : Listed T fun a => Fin k → Fin (N a) :=
  of_powers (.const k) hN (hN.powConst k) (.lamConst fun i => hN.powConst i)

/-- Words of logarithmic length over a constant alphabet. -/
theorem words (hk : Short T k) (q : ℕ) : Listed T fun a => Fin (k a) → Fin q :=
  of_powers hk (.const q) (hk.fast_pow q) (Lookup.fast (Lookup.self.map_short hk fun hk _ => hk.array _ (hk.counter.pow q)))

theorem eq (h : Listed T I) {f g : ∀ a, J a → I a} (hf : Lookup T f) (hg : Lookup T g) : Testable T fun a j => f a j = g a j :=
  let ⟨_, e, _, number, _⟩ := h
  (Testable.eq (number.comp hf).finVal (number.comp hg).finVal).congr fun a _ => (Fin.val_injective.comp (e a).injective).eq_iff.symm

variable [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]

private theorem card_eq {α : Type} [Fintype α] {n : ℕ} (e : α ≃ Fin n) : card α = n := by simpa using Fintype.card_congr e

theorem fast_card (h : Listed T I) : Fast T fun a => card (I a) := let ⟨_, e, hN, _⟩ := h; hN.congr fun a => card_eq (e a)

/-- A listed set embeds into any larger one. -/
theorem embeds (hI : Listed T I) (hJ : Listed T J) (le : ∀ a, card (I a) ≤ card (J a)) : Embeds T I J := by
  obtain ⟨N, e, hN, number, element⟩ := hI
  obtain ⟨N', e', -, number', element'⟩ := hJ
  replace le (a) : N a ≤ N' a := card_eq (e a) ▸ card_eq (e' a) ▸ le a
  have inside : Lookup T fun a j => if h : (e' a j).val < N a then some (⟨_, h⟩ : Fin (N a)) else none :=
    (number'.finVal.pair (.const hN)).map fun h => .dite (.ltNat h.fst h.snd) (.some (.finMk h.fst.restrict)) .none
  refine ⟨fun a i => (e' a).symm ((e a i).castLE (le a)), _, element'.comp (.of_finVal number.finVal),
    element.option.comp inside, fun a i j => ?_⟩
  have := (e a i).2
  split_ifs <;> simp [Equiv.symm_apply_eq, Fin.ext_iff] <;> omega

end Listed

variable [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]

section
variable (hI : Listed T I) (hJ : Listed T J) (rows : Within T fun a => card (I a))
  (entries : Within T fun a => card (I a) * card (J a))
include hI hJ rows entries

/-- The row sums of a table, if there is time for its entries. -/
theorem Lookup.sum {f : ∀ a, I a × J a → ℕ} (h : Lookup T f) : Lookup T fun a i => ∑ j, f a (i, j) := by
  obtain ⟨N, e, hN, number, element⟩ := hI
  obtain ⟨N', e', hN', -, element'⟩ := hJ
  simp only [Listed.card_eq (e _), Listed.card_eq (e' _)] at rows entries
  have matrix := (h.comp ((element.comp Lookup.self.fst).pair (element'.comp Lookup.self.snd))).matrix hN hN' rows entries
  have rowSums : Fast (fun A : Σ s : ℕ × ℕ, Fin s.1 → Fin s.2 → ℕ => A.1.1 + A.1.1 * A.1.2) fun A i => ∑ j, A.2 i j := by fast
  have sums := (rowSums.comp (T' := fun a => T a + (N a + N a * N' a))
    (((hN.pair hN').sigmaMk (δ := fun _ s => Fin s.1 → Fin s.2 → ℕ) matrix).mono fun _ => Nat.le_add_right ..)
    fun _ => Nat.le_add_left ..).within (Within.self.add (rows.add entries))
  exact ((Lookup.of_array sums).comp number).congr fun a i => by simpa using ((e' a).symm.sum_comp fun j => f a (i, j)).symm

theorem Lookup.intSum {f : ∀ a, I a × J a → ℤ} (h : Lookup T f) : Lookup T fun a i => ∑ j, f a (i, j) :=
  ((sum hI hJ rows entries (f := fun a p => (f a p).toNat) (h.map .intToNat)).pair
    (sum hI hJ rows entries (f := fun a p => (-f a p).toNat) (h.map fun h => h.negInt.intToNat))).map fun h =>
    (h.fst.difference h.snd).congr fun _ => by simp only [Nat.cast_sum, ← sum_sub_distrib, Int.toNat_sub_toNat_neg]

end

namespace Listed

/-- A subset is listed by counting the members before each element. -/
theorem subtype (hI : Listed T I) {p : ∀ a, I a → Prop} (hp : Testable T p) (time : Within T fun a => card (I a) * card (I a)) :
    Listed T fun a => {i // p a i} := by
  classical
  have ⟨N, e, _, number, element⟩ := hI
  have rows := time.mono fun a => Nat.le_mul_self (card (I a))
  let count (a : X) := #{i | p a i}
  let rank (a : X) (i : I a) := #{j | p a j ∧ (e a j).val < e a i}
  have hcount : Fast T count := (Lookup.sum .unit hI (.of_le (by simp)) (by simpa using rows)
    (.ite (hp.comp Lookup.self.snd) (.const (.const 1)) (.const (.const 0)))).fast.congr fun _ => card_filter ..
  have hrank : Lookup T rank := (Lookup.sum hI hI rows time (.ite ((hp.comp Lookup.self.snd).and
    (.lt (number.comp Lookup.self.snd).finVal (number.comp Lookup.self.fst).finVal))
    (.const (.const 1)) (.const (.const 0)))).congr fun _ _ => card_filter ..
  have increasing {a i j} (hi : p a i) (lt : (e a i).val < e a j) : rank a i < rank a j :=
    card_lt_card ((ssubset_iff_of_subset fun l => by simp; grind).2 ⟨i, mem_filter.2 ⟨mem_univ _, hi, lt⟩, by simp⟩)
  let place (a : X) (i : {i // p a i}) : Fin (count a) :=
    ⟨rank a i, card_lt_card ((ssubset_iff_of_subset fun l => by simp +contextual).2 ⟨i, by simp [i.2], by simp⟩)⟩
  have bijective (a) : Function.Bijective (place a) := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j eq => Subtype.ext ((e a).injective (Fin.ext (by
      have : rank a i = rank a j := congrArg Fin.val eq
      have := increasing (j := j) i.2
      have := increasing (j := i) j.2
      omega))), by simp [Fintype.card_subtype, count]⟩
  have few (a) : card (Fin (count a)) ≤ card (I a) := (Fintype.card_fin _).trans_le (card_le_univ _)
  refine ⟨count, fun a => .ofBijective _ (bijective a), hcount, .of_finVal (hrank.comp Lookup.self.val), ?_⟩
  -- The member of a given rank is picked out of a sum.
  have picked := Lookup.sum (.fin hcount) hI (rows.mono few) (time.mono fun a => Nat.mul_le_mul_right _ (few a))
    (.ite ((hp.comp Lookup.self.snd).and (.eq (hrank.comp Lookup.self.snd) Lookup.self.fst.finVal))
      (number.comp Lookup.self.snd).finVal (.const (.const 0)))
  have member : Lookup T fun a t => e a ((Equiv.ofBijective _ (bijective a)).symm t) := .of_finVal (picked.congr fun a t => by
    obtain ⟨i, rfl⟩ := (bijective a).2 t
    rw [Equiv.ofBijective_symm_apply_apply, Fintype.sum_eq_single i.1, ite_eq_left ⟨i.2, rfl⟩]
    exact fun j ne => ite_eq_right fun h => ne (congrArg Subtype.val ((bijective a).1 (Fin.ext h.2 : place a ⟨j, h.1⟩ = place a i))))
  exact ((element.comp member).congr fun _ _ => (Equiv.symm_apply_apply ..).symm).map fun h => h.same

/-- Greedy coloring of a graph on a listed set. -/
theorem exists_coloring (hI : Listed T I) (G : ∀ a, SimpleGraph (I a)) [∀ a, DecidableRel (G a).Adj] {L : X → ℕ}
    (adj : Testable T fun a (p : I a × I a) => (G a).Adj p.1 p.2) (hL : Fast T L) (degree : ∀ a u, (G a).degree u < L a)
    (time : Within T fun a => (card (I a) + 1) ^ 2 * (L a + 1)) :
    ∃ χ : ∀ a, (G a).Coloring (Fin (L a)), Lookup T fun a u => χ a u := by
  obtain ⟨N, e, hN, number, element⟩ := hI
  simp only [card_eq (e _)] at time
  let A (a : X) (u v : Fin (N a)) := decide ((G a).Adj ((e a).symm u) ((e a).symm v))
  have hA : Fast T A := (Lookup.matrix (adj.comp ((element.comp Lookup.self.fst).pair (element.comp Lookup.self.snd))) hN hN
    (time.mono fun a => by grind) (time.mono fun a => by grind)).congr fun a => funext₂ fun _ _ => decide_eq_decide.2 .rfl
  have known := Fast.known (T := fun _ => 0) fun a => (N a, L a, A a)
  obtain ⟨χ, hχ, proper⟩ := exists_fast_coloring known.fst known.snd.fst known.snd.snd fun p u =>
    (card_equiv (e p.1.1).symm (by simp [A])).trans_lt (degree p.1.1 ((e p.1.1).symm u))
  replace hχ := fast_with (W := fun _ => ℕ → ℕ) (T' := fun a => N a * (L a + L a * N a + 1)) (hN.pair (hL.pair hA)) hχ
    (time.mono fun a => by grind)
  replace proper (a) := proper ⟨⟨a, N a, L a, A a⟩, rfl⟩
  refine ⟨fun a => .mk (fun u => ⟨_, (proper a (e a u)).1⟩) fun {u v} h same => ?_,
    .of_finVal ((Lookup.of_array hχ).comp number.finVal)⟩
  obtain lt | gt := ((e a).injective.ne h.ne).lt_or_gt
  · exact (proper a _).2 _ lt (by simpa [A] using h.symm) (congrArg Fin.val same)
  · exact (proper a _).2 _ gt (by simpa [A] using h) (congrArg Fin.val same.symm)

end Listed

end CliqueCounting
