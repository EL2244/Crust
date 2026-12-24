import NoAdvice.Pads.Choices
import ThreeXors.Pads.TwoPartDecomposition.TilesMeetingDenseSets
import ThreeXors.Pads.TwoPartDecomposition.DecodingFromTiles

/-! # Drawing a tiling

A bilinear map of constant size is extended to long strings by applying it to many tiles. The tiles must meet every
dense set. Three XORs shows that such tiles exist, by an argument that in fact gives them probability 1/2. We repeat it
for this reason. The strings have logarithmic length, so all the dense sets can be tried. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Pke.Halving Pke.Halving.Long Pke.LookupMatrices Unif Finset

/-- Every dense subset of P × [W] has its share of points in all but an eighth of the N tiles. -/
def IsTiling {P : Type} [Fintype P] [DecidableEq P] {N W : ℕ} (l : ℕ) (ω : Fin N × P → Fin W) : Prop :=
  ∀ Z : Finset (P × Fin W), Fintype.card P * W ≤ 2 ^ (l + 1) * #Z →
    8 * #{i : Fin N | #{p : P | (p, ω (i, p)) ∈ Z} * (32 * W) < #Z} ≤ N

/-- Random tiles form a tiling with probability at least 1/2. -/
theorem rare_not_tiling {P : Type} [Fintype P] [DecidableEq P] {N W l : ℕ} [Nonempty (Fin W)] (hl : 128 ≤ l)
    (hP : 4 ^ l ≤ Fintype.card P) (hW : 8 ≤ W) (hN : 128 * l * W = N) :
    Rare 1 fun ω : Fin N × P → Fin W => ¬IsTiling l ω := by
  unfold IsTiling
  classical
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have e4 : 4 ^ l = 2 ^ (2 * l) := by rw [pow_mul]; rfl
  have ll : l < 2 ^ l := Nat.lt_two_pow_self
  have cM : Fintype.card (P × Fin W) = Fintype.card P * W := by rw [Fintype.card_prod, Fintype.card_fin]
  have W1 : 4 ^ l * W ≤ Fintype.card P * W := Nat.mul_le_mul_right _ hP
  generalize Fintype.card P * W = M at *
  -- Every dense set has at least y points.
  obtain ⟨y, hy⟩ : ∃ y, y = M / 2 ^ (l + 1) := ⟨_, rfl⟩
  have y1 : 2 ^ (l + 1) * y ≤ M := hy ▸ Nat.mul_div_le _ _
  have y2 : M < 2 ^ (l + 1) * (y + 1) := hy ▸ Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  have y3 : 2 ^ (l + 2) ≤ y := hy ▸ (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by
    rw [← pow_add, show l + 2 + (l + 1) = 2 * l + 3 by omega, pow_add, ← e4]
    exact (Nat.mul_le_mul_left _ (show 2 ^ 3 ≤ W from hW)).trans W1)
  have y4 : M + 1 ≤ 2 ^ y := by
    have b := y3
    rw [pow_add] at b
    obtain ⟨r, rfl⟩ : ∃ r, y = l + 1 + (r + 1) := ⟨y - (l + 2), by omega⟩
    have : r < 2 ^ r := Nat.lt_two_pow_self
    rw [pow_add 2 (l + 1)]
    exact le_trans y2 (Nat.mul_le_mul_left _ (by rw [pow_succ]; omega))
  -- A Chernoff bound for one set Z and one eighth A of the tiles, and a union bound over Z and A.
  let hit (Z : Finset (P × Fin W)) (A : Finset (Fin N)) (p : Fin N × P) (w : Fin W) : Prop := p.1 ∈ A ∧ (p.2, w) ∈ Z
  obtain ⟨n, hn⟩ : ∃ n, n = N / 8 + 1 := ⟨_, rfl⟩
  have rare : Rare 1 fun ω : Fin N × P → Fin W => ∃ s ∈ (range (M + 1)).filter fun s => M ≤ 2 ^ (l + 1) * s,
      ∃ Z ∈ univ.filter fun Z : Finset (P × Fin W) => #Z = s, ∃ A ∈ univ.filter fun A : Finset (Fin N) => #A = n,
        #(univ.filter fun p => hit Z A p (ω p)) ≤ n * s / (32 * W) := by
    refine Rare.exists_mem (k := y) _ ((card_filter_le _ _).trans (by rwa [card_range])) fun s hs => ?_
    have hs := (mem_filter.1 hs).2
    have ys : y ≤ s := Nat.le_of_mul_le_mul_left (y1.trans hs) (Nat.two_pow_pos _)
    refine Rare.exists_mem (k := s * (l + 1 + 2)) _
      (le_trans (card_le_card fun Z hZ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hZ).2.le⟩)
        (ballSt (P × Fin W) (l + 1) s (cM.trans_le hs))) fun Z hZ => ?_
    refine Rare.exists_mem (k := N) _ ((card_le_univ _).trans (by simp)) fun A hA => chern (hit Z A) ?_
    have hZ := (mem_filter.1 hZ).2
    have hA := (mem_filter.1 hA).2
    obtain ⟨z, hz⟩ : ∃ z, z = #(univ.filter fun q : P × Fin W => q ∈ Z) := ⟨_, rfl⟩
    have tot : ∑ p, #(univ.filter (hit Z A p)) = n * z := by
      rw [← hA, hz, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, ← smul_eq_mul, ← sum_const,
        ← Fintype.sum_ite_mem A]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        exact sum_congr rfl fun j _ => by rw [card_filter]; simp only [hit, hi, true_and]
      · rw [ite_eq_right hi]
        exact sum_eq_zero fun j _ => by rw [card_filter]; simp only [hit, hi, false_and, ite_false, sum_const_zero]
    have zz : s ≤ 2 * z := by
      have : #Z ≤ z := hz ▸ card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, hq⟩
      omega
    rw [tot, Fintype.card_fin]
    refine tile_num hl (le_trans (Nat.two_pow_pos _) (y3.trans ys)) ys (by omega) hN.le ?_ ?_ zz
    · refine Nat.le_of_mul_le_mul_left (le_trans ?_ (W1.trans hs)) (Nat.two_pow_pos (l + 1))
      rw [← mul_assoc, e4, show 512 = 2 ^ 9 by norm_num, ← pow_add]
      exact Nat.mul_le_mul_right _ (pw (by omega))
    · exact le_trans (le_of_eq (by ring)) (Nat.div_mul_le_self (n * s) (32 * W))
  -- If the tiles are bad for Z, then some eighth of them hits Z too rarely.
  refine rare.mono fun ω bad => Classical.byContradiction fun hω => bad fun Z hZ => ?_
  by_contra many
  obtain ⟨A, sub, hA⟩ := exists_subset_card_eq (n := n)
    (s := univ.filter fun i : Fin N => #(univ.filter fun p => (p, ω (i, p)) ∈ Z) * (32 * W) < #Z) (by omega)
  refine hω ⟨#Z, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq cM)), hZ⟩, Z,
    mem_filter.2 ⟨mem_univ _, rfl⟩, A, mem_filter.2 ⟨mem_univ _, hA⟩, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
  rw [card_filter, Fintype.sum_prod_type, sum_mul, ← hA, ← smul_eq_mul #A, ← sum_const, ← Fintype.sum_ite_mem A]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, ← card_filter]
    exact le_trans (Nat.mul_le_mul_right _ (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩))
      (mem_filter.1 (sub hi)).2.le
  · rw [ite_eq_right hi, sum_eq_zero fun j _ => ite_eq_right fun q => hi q.1, zero_mul]

instance {M : ℕ} (W : {W : Fin M // 0 < W.val}) : Nonempty (Fin W.1) := ⟨⟨0, W.2⟩⟩

variable {α : Type} {e : α → Unif.Tree} {p l : ℕ} {M W : α → ℕ}

/-- Tilings are at hand for all tiles of at most p points and all widths W ≤ M. -/
def HasTilings (e : α → Unif.Tree) (p l : ℕ) (M : α → ℕ) : Prop :=
  Chooses e fun a (i : Fin (p + 1) × {W : Fin (M a + 1) // 0 < W.val})
    (ω : Fin (128 * l * i.2.1) × Fin i.1 → Fin i.2.1) => IsTiling l ω

/-- Tilings are recognized by trying all the sets Z. -/
theorem pdec_isTiling {q N : α → ℕ} {ω : ∀ a, Fin (N a) × Fin (q a) → Fin (W a)} (hq : PTime e q) (le : ∀ a, q a ≤ p)
    (hW : LogSize e W) (hN : PTime e N) (hω : PTime e ω) : PDec e fun a => IsTiling l (ω a) := by
  have := hW.ptime
  have := ((Listed.fin hq).prod (.fin hW.ptime)).finset
    ((hW.const_mul p).pbound.two_pow_of_le fun a => by simpa using Nat.mul_le_mul_right (W a) (le a))
  unfold IsTiling
  ptime

open Classical in
/-- The same property for tiles whose points lie in J or are missing. -/
def Spreads {P J : Type} [Fintype P] [Fintype J] {N : ℕ} (l W : ℕ) (o : Fin N → P → Option J) : Prop :=
  ∀ Z : Finset J, Fintype.card P * W ≤ 2 ^ (l + 1) * #Z →
    8 * #(univ.filter fun i => #(imO (o i) ∩ Z) * (32 * W) < #Z) ≤ N

theorem IsTiling.spreads {P J : Type} [Fintype P] [Fintype J] {N W : ℕ} {ω : Fin N × Fin (Fintype.card P) → Fin W}
    (h : IsTiling l ω) (σ : P ≃ Fin (Fintype.card P)) (f : J ↪ Fin (Fintype.card P) × Fin W) :
    Spreads l W fun i x => inv f (σ x, ω (i, σ x)) := by
  classical
  intro Z dense
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i mem => mem_filter.2 ⟨mem_univ _, ?_⟩))
    (h (Z.map f) (by rwa [card_map, Fintype.card_fin]))
  rw [card_map]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (mem_filter.1 mem).2
  refine le_trans (card_le_card_of_injOn (fun x => (x, ω (i, x))) (fun x hit => ?_) fun _ _ _ _ => congrArg Prod.fst)
    (card_map f).le
  obtain ⟨j, mem, eq⟩ := mem_map.1 (mem_filter.1 (mem_coe.1 hit)).2
  exact mem_coe.2 (mem_map.2 ⟨j, mem_inter.2
    ⟨(@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, σ.symm x, (inv_iff f.injective).2 (by simpa using eq)⟩, mem⟩, eq⟩)

theorem extend_eq_inv {I J β : Type} (f : I ↪ J) (g : I → β) (g' : J → β) (j : J) :
    Function.extend f g g' j = (inv f j).elim (g' j) g := by
  by_cases used : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := used
    rw [f.injective.extend_apply, (inv_iff f.injective).2 rfl, Option.elim_some]
  · rw [Function.extend_apply' _ _ _ used, inv, dite_eq_right used, Option.elim_none]

theorem ptime_inv {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] [∀ a, Coded (J a)] [∀ a, Finite (J a)]
    {f : ∀ a, I a ↪ J a} (hf : PTime e fun a => ⇑(f a)) (hJ : Listed e J) : PTime e fun a => inv (f a) := by
  have := hf.listed
  refine (hf.extend (f := fun _ => some) (g := fun _ _ => none) (fun a => (f a).injective) (by ptime) (by ptime)).congr
    fun a => funext fun j => ?_
  rw [extend_eq_inv]
  cases inv (f a) j <;> rfl

/-- Tiles on any listed set J are computed from a tiling. -/
theorem HasTilings.exists_tiles (h : HasTilings e p l M) (P : Type) [Coded P] [Fintype P] {J : α → Type}
    [∀ a, Coded (J a)] [∀ a, Fintype (J a)] (hl : 128 ≤ l) (large : 4 ^ l ≤ Fintype.card P) (le : Fintype.card P ≤ p)
    (hJ : Listed e J) (hW : PTime e W) (range : ∀ a, 8 ≤ W a ∧ W a ≤ M a)
    (room : ∀ a, Fintype.card (J a) ≤ Fintype.card P * W a) :
    ∃ o : ∀ a, Fin (128 * l * W a) → P → Option (J a), PTime e o ∧ ∀ a, Spreads l (W a) (o a) := by
  obtain ⟨ω, hω, tiling⟩ :
      ∃ ω : ∀ a, Fin (128 * l * W a) × Fin (Fintype.card P) → Fin (W a), PTime e ω ∧ ∀ a, IsTiling l (ω a) := by
    obtain ⟨f, hf, ok⟩ := h
    let task (a) : Fin (p + 1) × {W : Fin (M a + 1) // 0 < W.val} :=
      (⟨Fintype.card P, Nat.lt_succ_of_le le⟩,
        ⟨⟨W a, Nat.lt_succ_of_le (range a).2⟩, Nat.lt_of_lt_of_le (Nat.succ_pos 7) (range a).1⟩)
    exact ⟨fun a => f a (task a), PTime.app _ _ hf (show PTime e task from (PTime.const (Fintype.card P)).pair hW),
      fun a => have : Nonempty (Fin (W a)) := ⟨⟨0, (task a).2.2⟩⟩
        ok a (task a)
          (rare_not_tiling (W := W a) (P := Fin (Fintype.card P)) hl (by simpa using large) (range a).1 rfl)⟩
  have places : Listed e fun a => Fin (Fintype.card P) × Fin (W a) := by ptime
  obtain ⟨f, hf⟩ := hJ.exists_embedding places fun a => by simpa using room a
  have := ptime_inv hf places
  have σ := Fintype.equivFin P
  exact ⟨fun a i x => inv (f a) (σ x, ω a (i, σ x)), by ptime, fun a => (tiling a).spreads σ (f a)⟩

end NoAdvice
