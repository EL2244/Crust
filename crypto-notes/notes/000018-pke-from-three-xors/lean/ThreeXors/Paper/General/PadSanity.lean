import ThreeXors.Paper.General.Decompositions
import ThreeXors.Paper.General.Sanity
import ThreeXors.Paper.General.TreeSanity

/-! # Tests of the ways to make pads

The conditions of `PadStatements` can be met together, and its objects do not exist for free at every size. -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography
variable {S : ℕ} {ε : ℝ}

/-! ## Large circuits notice the structure -/

/-- If at most half of all strings can occur, then a circuit with the list of them notices. -/
theorem few_values_are_noticed {X C Ω : Type} [Complexity.Bits X] [Faithful X] [Fintype X] [Nonempty X]
    [_root_.Finite C] [_root_.Finite Ω] [Nonempty Ω] (g : C → X) (few : 2 * Nat.card C ≤ Nat.card X) {G : Ω → X}
    (within : ∀ ω, G ω ∈ Set.range g)
    (large : Fintype.card X * (len X + 2 * len F2) ≤ S) (h : law G ≈[S, ε] unif X) : 1 / 2 ≤ ε := by
  classical
  let test (x : X) : F2 := if x ∈ Set.range g then 1 else 0
  have common := structure_must_be_hidden (test := test) ((HasCirc.table test).mono large)
    ⟨Ω, ‹_›, ‹_›, G, fun ω => ite_eq_left (within ω), h⟩
  rw [Law.pr_congr _ (F := (· ∈ Set.range g)) (by simp [test]), pr_unif'] at common
  have pos : (0 : ℝ) < Nat.card X := Nat.cast_pos.2 Nat.card_pos
  have rare : (Nat.card {x // x ∈ Set.range g} : ℝ) / Nat.card X ≤ 1 / 2 := by
    rw [div_le_div_iff₀ pos two_pos, one_mul, mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left 2 (Finite.card_range_le g)).trans few
  linarith

/-- A shallow function has more values to hide than its key has bits. -/
theorem shallow_functions_are_not_free {n w D : ℕ} (short : w < 4 * n + 3) :
    ∃ S, ∀ ε, ShallowWeakPRFExists n w D S ε → 1 / 2 ≤ ε := by
  classical
  let X (b : ℕ) := (Fin (2 ^ (4 * n + 3)) → Str b) × Str (2 ^ (4 * n + 3))
  let size (b : ℕ) := Fintype.card (X b) * (len (X b) + 2 * len F2)
  refine ⟨(Finset.range (2 ^ w + 1)).sup size, ?_⟩
  rintro ε ⟨a, ha, b, hb, f, -, -, Coins, _, _, H, -, secure⟩
  let test (y : X b) : F2 := if y.2 ∈ Set.range fun k i => f (k, y.1 i) then 1 else 0
  have close := secure test
    ((HasCirc.table test).mono (Finset.le_sup (f := size) (Finset.mem_range_succ_iff.2 hb)))
  have rare (points : Fin (2 ^ (4 * n + 3)) → Str b) : ((unif _).pr fun y => test (points, y) = 1) ≤ 1 / 2 := by
    rw [Law.pr_congr _ (F := (· ∈ Set.range fun k i => f (k, points i))) (by simp [test]), pr_unif',
      div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) two_pos, one_mul, mul_comm]
    refine mod_cast (Nat.mul_le_mul_left 2 (Finite.card_range_le _)).trans ?_
    simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (ha.trans_lt (Nat.pow_lt_pow_right one_lt_two short))
  rw [pr_law, Law.pr_eq_one _ fun p => ite_eq_left ⟨p.2, rfl⟩, Law.pr_prod] at close
  exact le_trans (by norm_num) ((sub_le_sub_left (Law.ex_le_const _ rare) 1).trans (le_of_abs_le close))

/-- That condition is needed: a key with one bit for each point, read by an inner product, is perfectly secure. -/
theorem long_keys_are_free {n w D : ℕ} (long : 4 * n + 3 < w) : ShallowWeakPRFExists n w (D + 1) S 0 := by
  classical
  generalize hq : 2 ^ (4 * n + 3) = q
  have room : q + q ≤ 2 ^ w := by
    rw [← hq, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos long
  have pos : 0 < q := hq ▸ Nat.two_pow_pos _
  have affine {X ι : Type} (v : ι → X → F2) (k : ι) : HasDegreeLEIn (flip v) (v k) 1 := .coord k
  let key (i : Fin q) : Str q × Str q → F2 := bit (α := Str q × Str q) (Sum.inl ⟨i, ()⟩)
  let point (i : Fin q) : Str q × Str q → F2 := bit (α := Str q × Str q) (Sum.inr ⟨i, ()⟩)
  refine ⟨q, by omega, q, by omega, ∑ i, key i * point i, ?_, ?_, ?_⟩
  · let input : Fin (q + q) → Str q × Str q → F2 := Fin.append key point
    let v : ℕ → Fin (2 ^ w) → Str q × Str q → F2
      | 0 => Function.extend (Fin.castLE room) input 0
      | _ + 1 => fun _ => ∑ i, key i * point i
    have wire (j : Fin (q + q)) : v 0 (j.castLE room) = input j := (Fin.castLE_injective room).extend_apply ..
    refine ⟨v, fun j => ?_, fun e j => ?_, ⟨0, Nat.two_pow_pos w⟩, rfl⟩
    · by_cases used : ∃ j', Fin.castLE room j' = j
      · obtain ⟨j, rfl⟩ := used
        rw [wire]
        refine j.addCases (fun i => ?_) fun i => ?_
        · simpa only [input, Fin.append_left] using affine bit _
        · simpa only [input, Fin.append_right] using affine bit _
      · rw [show v 0 j = _ from Function.extend_apply' _ _ _ used]
        exact HasDegreeLEIn.const 0
    · cases e with
      | succ e => exact (affine (v (e + 1)) j).mono one_le_two
      | zero =>
        change HasDegreeLEIn _ (∑ i, key i * point i) 2
        rw [Finset.sum_fn]
        refine HasDegreeLEIn.sum fun i _ => ?_
        have product := (affine (v 0) ((i.castAdd q).castLE room)).mul (affine (v 0) ((i.natAdd q).castLE room))
        simp only [wire, input, Fin.append_left, Fin.append_right] at product
        exact product
  · -- Node i + 1 holds bit i of the key, and its edge to the last node is labeled with bit i of the point.
    let named (g : Fin q → Str q × Str q → F2) (i : ℕ) := if h : i < q then g ⟨i, h⟩ else 0
    refine ⟨fun u v => if v = 2 ^ w then if u = 0 then 0 else named point (u - 1) else
      if u = 0 then named key (v - 1) else 0,
      fun v => if v = 0 then 1 else if v = 2 ^ w then ∑ i, key i * point i else named key (v - 1),
      fun u v => ?_, rfl, fun v hv => ?_, by simp⟩
    · simp only [named]
      split_ifs
      exacts [HasDegreeLEIn.const 0, affine bit _, HasDegreeLEIn.const 0, affine bit _, HasDegreeLEIn.const 0,
        HasDegreeLEIn.const 0]
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_one.2 hv
      rw [Finset.sum_range_succ']
      by_cases last : v + 1 = 2 ^ w
      · simp only [last, ite_true, Nat.succ_ne_zero, ite_false, mul_zero, add_zero, (Nat.two_pow_pos w).ne',
          Nat.add_sub_cancel]
        rw [Finset.sum_fin_eq_sum_range]
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ out => ?_).symm.trans
          (Finset.sum_congr rfl fun u hu => ?_) |>.symm
        · simp only [named, dite_eq_right (mt Finset.mem_range.2 out), mul_zero]
        · rw [Finset.mem_range] at hu
          simp only [named, dite_eq_left hu, ite_eq_right (show u + 1 ≠ 2 ^ w by omega)]
      · simp [last]
  · rw [hq]
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ i => Pi.single i 1,
      fun _ _ _ => ⟨∅, Set.subsingleton_empty, fun _ _ _ => rfl⟩, Indist.of_eq ?_⟩
    have value (k : Str q) (i : Fin q) : (∑ i, key i * point i) (k, Pi.single i 1) = k i := by
      rw [Finset.sum_apply]
      change ∑ j, k j * (Pi.single i 1 : Str q) j = _
      simp [Pi.single_apply]
    simp only [value]
    rw [law_map, law_const]
    exact law_snd fun k : Str q => ((fun i => Pi.single i 1 : Fin q → Str q), k)

set_option synthInstance.maxSize 1024 in
/-- A lookup matrix has more entries than its indices, pointers and tables have bits. -/
theorem lookups_are_not_free {n K b b' : ℕ} (small : 2 ^ b' * ((K + 1) * b * 2 ^ n + 2 ^ (2 * n + b)) < 2 ^ (3 * n)) :
    ∃ L, ¬LookupMatrixExists n K b b' L := by
  refine ⟨Fintype.card (TallMatrix n) * (len (TallMatrix n) + 2 * len F2) + 2, ?_⟩
  rintro ⟨ν, few, Φ, Key, _, _, G, within, secure⟩
  have half := few_values_are_noticed
    (fun (c : (Fin ν → Str n → Str b) × (Fin ν → Str n → Fin K → Str b) × (Fin ν → Str n × Str n → Table b)) =>
      (fun r x => ∑ i, Φ (c.1 i x) (c.2.2 i r ∘ c.2.1 i x) : TallMatrix n)) ?_
    (fun k => let ⟨index, pointer, table, eq⟩ := within k; ⟨(index, pointer, table), (funext₂ eq).symm⟩)
    ((Nat.le_add_right _ 2).trans Nat.lt_two_pow_self.le) secure
  · generalize Fintype.card (TallMatrix n) * (len (TallMatrix n) + 2 * len F2) = L at half
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ one_le_two
    rw [pow_add, div_le_div_iff₀ two_pos (by positivity)] at half
    linarith
  · simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, ← pow_add, ← pow_succ']
    refine Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt (lt_of_le_of_lt ?_ (small.trans_eq (by ring))))
    calc _ = ν * ((K + 1) * b * 2 ^ n + 2 ^ (2 * n + b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ few

set_option synthInstance.maxSize 1024 in
/-- An array has more entries than thin masks and the factors of few products have bits. -/
theorem few_products_are_noticed {n v : ℕ} {Y E : Type} [Fintype Y] [Fintype E] (Ω : Y → Set (Fin n))
    (π : E → Set (Fin n)) (thin : 2 * ∑ ϑ, 2 ^ (π ϑ)ᶜ.ncard ≤ 2 ^ n) (few : 8 * (Fintype.card Y + 1) ≤ 2 ^ v) :
    ∃ S, ∀ ε, HasPadsOfWidth Ω π v S ε → 1 / 2 ≤ ε := by
  classical
  let X := Str v → Str v → Table n
  refine ⟨Fintype.card X * (len X + 2 * len F2), fun ε pads => ?_⟩
  obtain ⟨Key, _, _, P, Q, -, secure⟩ := pads ∅ fun _ => ∅
  let mask (z : ∀ ϑ, (↥(π ϑ)ᶜ → F2) → F2) : Table n := ∑ ϑ, fun x => z ϑ fun i => x i
  have masks (ζ : Table n) (mem : ζ ∈ ⨆ ϑ, blind (∅ ∪ π ϑ)) : ζ ∈ Set.range mask := by
    induction mem using Submodule.iSup_induction' with
    | mem ϑ f hf =>
      obtain ⟨f', rfl⟩ := dependsOn_iff_exists_comp.1 (show DependsOn f (π ϑ)ᶜ by simpa [blind] using hf)
      refine ⟨Pi.single ϑ f', (Finset.sum_eq_single ϑ (fun ϑ' _ ne => ?_) (by simp)).trans ?_⟩
      · rw [Pi.single_eq_of_ne ne]; rfl
      · rw [Pi.single_eq_same]; rfl
    | zero => exact ⟨0, Finset.sum_eq_zero fun _ _ => rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨z, rfl⟩ := hf
      obtain ⟨z', rfl⟩ := hg
      exact ⟨z + z', Finset.sum_add_distrib⟩
  have uniform : (law fun (f : Str v → Str v → blind (n := n) ∅) α β => (f α β : Table n)) = unif X :=
    law_bijective ⟨fun f g same => funext₂ fun α β => Subtype.ext (congrFun₂ same α β),
      fun F => ⟨fun α β => ⟨F α β, fun x y same => congrArg _ (funext fun i => same i (by simp))⟩, rfl⟩⟩
  refine few_values_are_noticed
    (fun (c : (Y → Str v → Table n) × (Y → Str v → Table n) × (Str v → Str v → ∀ ϑ, (↥(π ϑ)ᶜ → F2) → F2)) =>
      (fun α β => mask (c.2.2 α β) + ∑ η, c.1 η α * c.2.1 η β : X)) ?_ ?_ le_rfl (uniform ▸ secure)
  · simp only [X, Nat.card_prod, Nat.card_fun, Nat.card_pi, Nat.card_zmod, Nat.card_fin, Nat.card_coe_set_eq,
      Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← pow_mul, ← pow_add, ← pow_succ']
    rw [← Nat.card_eq_fintype_card] at few
    refine Nat.pow_le_pow_right two_pos ?_
    simp only [pow_add]
    generalize ∑ ϑ, 2 ^ (π ϑ)ᶜ.ncard = m at thin ⊢
    have : 0 < 2 ^ n := n.two_pow_pos
    generalize 2 ^ n = N, 2 ^ v = a, Nat.card Y = y at *
    have products := Nat.mul_le_mul_left (N * a) few
    have masks := Nat.mul_le_mul_right (a * a) thin
    nlinarith [Nat.mul_pos this (show 0 < a by omega)]
  · rintro ⟨k, ζ⟩
    choose z hz using fun α β => masks _ (ζ α β).2
    exact ⟨(P k, Q k, z), funext₂ fun α β => congrArg (· + _) (hz α β)⟩

/-- **A tree that fits has no pads against circuits of every size.** Deal the coordinates of each segment out to its
columns in turn. Then every step picks more than u coordinates, so the masks are thin. -/
theorem pads_are_not_free {t : PadTree} (fits : t.Fits) : ∃ S, ∀ ε, t.HasPads S ε → 1 / 2 ≤ ε := by
  have ⟨hκ, wide, hz, room⟩ := fits
  have pos (r : ℕ) : 0 < t.columns r := by unfold PadTree.columns; positivity
  let col : t.Columns := fun _ r x => ⟨(x.val - t.z * t.start r) % t.columns r, Nat.mod_lt _ (pos r)⟩
  have long (ν : t.Nodes (· = 1)) : t.u + 1 ≤ (t.path col ν).ncard := by
    obtain ⟨_ | ⟨⟨r, T, card⟩, μ⟩, node, length⟩ := ν
    · simp at length
    have inside (p : T × Fin (2 * t.ω)) :
        t.z * t.start r + (p.1.val.val + p.2.val * t.columns r) < t.z * t.start (r + 1) := by
      have y : t.ω * (10 * t.ω ^ 2 + t.start r) ≤ (t.ω * (10 * t.ω ^ 2 + t.start r)) ^ t.κ := Nat.le_self_pow hκ.ne' _
      have ω : 2 * t.ω ≤ 24 * t.ω ^ 2 := by nlinarith [t.j.two_pow_pos]
      rw [PadTree.start, mul_add, add_lt_add_iff_left]
      calc _ < (p.2.val + 1) * t.columns r := by linarith [p.1.val.2]
        _ ≤ 2 * t.ω * t.columns r := Nat.mul_le_mul_right _ p.2.2
        _ = t.z * (2 * t.ω * (t.ω * (10 * t.ω ^ 2 + t.start r))) := by rw [PadTree.columns]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul ω y)
    have last : t.z * t.start (r + 1) ≤ t.n := (Nat.mul_le_mul_left _ ((t.start_strictMono.monotone r.2).trans
      fits.start_le)).trans ((mul_comm ..).trans_le room)
    let point (p : T × Fin (2 * t.ω)) : t.path col (⟨r, T, card⟩ :: μ) :=
      ⟨⟨_, (inside p).trans_le last⟩, _, μ, List.suffix_rfl, ⟨Nat.le_add_right .., .inl (inside p)⟩, by
        simp [col, Nat.mod_eq_of_lt p.1.val.2]⟩
    have injective : Function.Injective point := by
      rintro ⟨γ, i⟩ ⟨γ', i'⟩ same
      have eq : γ.val.val + i.val * t.columns r = γ'.val.val + i'.val * t.columns r :=
        Nat.add_left_cancel (congrArg (·.val.val) same)
      have first : γ.val.val = γ'.val.val := by
        simpa [Nat.mod_eq_of_lt γ.val.2, Nat.mod_eq_of_lt γ'.val.2] using congrArg (· % t.columns r) eq
      rw [first, add_right_inj, Nat.mul_left_inj (pos r).ne'] at eq
      exact Prod.ext (Subtype.ext (Fin.ext first)) (Fin.ext eq)
    have := Nat.card_le_card_of_injective point injective
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe, card, Nat.card_coe_set_eq] at this
    exact le_trans (by nlinarith [Nat.mul_pos t.j.two_pow_pos hz]) this
  have thin : 2 * ∑ ν : t.Nodes (· = 1), 2 ^ (t.path col ν)ᶜ.ncard ≤ 2 ^ t.n := by
    have each (ν : t.Nodes (· = 1)) : 2 ^ (t.path col ν)ᶜ.ncard * 2 ^ (t.u + 1) ≤ 2 ^ t.n := by
      have total := Set.ncard_add_ncard_compl (t.path col ν)
      rw [Nat.card_fin] at total
      exact pow_add 2 _ _ ▸ Nat.pow_le_pow_right two_pos (by linarith [long ν])
    refine Nat.le_of_mul_le_mul_right ?_ t.u.two_pow_pos
    calc _ = ∑ ν : t.Nodes (· = 1), 2 ^ (t.path col ν)ᶜ.ncard * 2 ^ (t.u + 1) := by rw [← Finset.sum_mul]; ring
      _ ≤ Fintype.card (t.Nodes (· = 1)) * 2 ^ t.n := Finset.sum_le_card_nsmul _ _ _ fun ν _ => each ν
      _ ≤ _ := (Nat.mul_le_mul_right _ (PadTree.card_nodes_le fits _)).trans_eq (mul_comm ..)
  have few : 8 * (Fintype.card (t.Nodes (· < 1) × Fin t.ω) + 1) ≤ 2 ^ (4 * t.ℓ) := by
    have ω : t.j < t.ω := t.j.lt_two_pow_self
    have u : t.ω ≤ t.u := Nat.le_mul_of_pos_right _ hz
    have two : 2 ≤ t.ω := by
      have : 0 < segments t.κ := by unfold segments tiers; positivity
      nlinarith [Nat.zero_le (exponent t.κ * t.j)]
    have ℓ : 2 * t.u ≤ t.ℓ := Nat.mul_le_mul_right _ two
    rw [Fintype.card_prod, Fintype.card_fin]
    calc _ ≤ 8 * (2 ^ t.u * 2 ^ t.j + 2 ^ t.u * 2 ^ t.j) := by
          gcongr
          exacts [PadTree.card_nodes_le fits _, Nat.mul_pos t.u.two_pow_pos t.j.two_pow_pos]
      _ = 2 ^ (t.u + t.j + 4) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨S, noticed⟩ := few_products_are_noticed (fun η : t.Nodes (· < 1) × Fin t.ω => t.nodeSet col η.1) _ thin few
  exact ⟨S, fun ε pads => noticed ε (pads col 1 (Nat.mul_pos (Nat.mul_pos two_pos t.κ.succ_pos) (Nat.succ_pos _)))⟩

/-- With one block and one term in the first part, the product of two lookups has no decomposition. -/
theorem decompositions_are_not_free (B : ℕ) : ¬HasDecomposition 2 1 1 0 B := by
  rintro ⟨e, parts⟩
  have span (S : Table 1) : ∃ W : Str 1 → F2, ∀ p : Fin 2 → Str 1,
      S (p 0) * S (p 1) = e 0 p 0 * W 0 + e 0 p 1 * W 1 := by
    obtain ⟨W, h, ignores, eq⟩ := parts (fun v => v 0 * v 1, fun y => if y = 1 then S else 0)
    refine ⟨fun c => W 0 fun _ => c, fun p => ?_⟩
    have same (ι) : h ι 0 p 0 = h ι 0 p 1 := ignores ι 0 p fun i ne => absurd (Subsingleton.elim i 0) ne
    have zero := eq p 0
    have one := eq p 1
    simp [same] at zero one
    change _ = e 0 p 0 * W 0 0 + e 0 p 1 * W 0 1
    linear_combination one - zero - (by decide : ∀ a : F2, a + a = 0) (e 0 p 0 * W 0 0)
  obtain ⟨u, hu⟩ := span fun c => 1 + c 0
  obtain ⟨v, hv⟩ := span fun c => c 0
  obtain ⟨w, hw⟩ := span 1
  -- The 3 × 3 matrix of values at three pairs of pointers has determinant 1, and it would have rank 2.
  have det : ∀ a b c : Fin 2 → Str 1, let x p (W : Str 1 → F2) := e 0 p 0 * W 0 + e 0 p 1 * W 1
      x a u * (x b v * x c w - x b w * x c v) - x a v * (x b u * x c w - x b w * x c u) +
        x a w * (x b u * x c v - x b v * x c u) = 0 := fun _ _ _ => by dsimp only; ring
  have := det 0 1 ![0, 1]
  simp only [← hu, ← hv, ← hw] at this
  exact absurd this (by decide)

/-! ## The conditions can be met -/

/-- The terms of both parts may have any index sets that are small enough. -/
theorem HasTwoParts.of_card_le {T A B : ℕ} {I X Y C J : Type} [Fintype C] [Fintype J] {F : I → X → (Fin T → Y) → F2}
    (pos : 0 < T) (hC : Fintype.card C ≤ 2 ^ A) (hJ : Fintype.card J ≤ 2 ^ B) (e : C → X → (Fin T → Y) → F2)
    (parts : ∀ o, ∃ (W : C → (Fin T → Y) → F2) (h : J → Fin T → X → (Fin T → Y) → F2),
      (∀ ι i x, DependsOn (h ι i x) {i}ᶜ) ∧ ∀ x y, F o x y = ∑ c, e c x y * W c y + ∑ ι, ∏ i, h ι i x y) :
    HasTwoParts A B F := by
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le (hC.trans_eq (Fintype.card_fin _).symm)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (hJ.trans_eq (Fintype.card_fin _).symm)
  refine ⟨Function.extend c e 0, fun o => ?_⟩
  obtain ⟨W, h, ignores, eq⟩ := parts o
  refine ⟨Function.extend c W 0, Function.extend j h 0, fun ι i x => ?_, fun x y => (eq x y).trans ?_⟩
  · by_cases used : ∃ ι', j ι' = ι
    · obtain ⟨ι, rfl⟩ := used
      exact j.injective.extend_apply h 0 ι ▸ ignores ι i x
    · rw [Function.extend_apply' _ _ _ used]
      exact fun _ _ _ => rfl
  · refine congrArg₂ (· + ·)
      (Fintype.sum_of_injective c c.injective _ _ (fun _ unused => ?_) fun _ => by simp only [c.injective.extend_apply])
      (Fintype.sum_of_injective j j.injective _ _ (fun _ unused => ?_) fun _ => by simp only [j.injective.extend_apply])
    · rw [Function.extend_apply' _ _ _ unused]
      exact zero_mul _
    · rw [Function.extend_apply' _ _ _ unused]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, pos⟩) rfl

theorem HasTwoParts.mono {T A A' B B' : ℕ} {I X Y : Type} {F : I → X → (Fin T → Y) → F2} (h : HasTwoParts A B F)
    (pos : 0 < T) (hA : A ≤ A') (hB : B ≤ B') : HasTwoParts A' B' F :=
  h.elim (.of_card_le pos ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos hA))
    ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos hB)))

/-- A lookup matrix with a decomposition meets the condition of `IdentityGivesPads`. -/
theorem lookups_give_identity {n T τ B K b b' u L f : ℕ} (pos : 0 < T) (short : b + b' ≤ u) (long : b ≤ f)
    (matrix : LookupMatrixExists n K b b' L) (parts : HasDecomposition K f T (τ * f) B) :
    PseudorandomWithin {θ : TallMatrix n | ∀ (p : Placement n T f) a,
      HasTwoParts (τ * f + u) (B + b') fun o x y => θ (a, p.put o y) x} (2 ^ L) (1 / 2 ^ L) := by
  obtain ⟨ν, few, Φ, Key, _, _, G, within, secure⟩ := matrix
  refine ⟨Key, ‹_›, ‹_›, G, fun k p a => ?_, secure⟩
  obtain ⟨index, pointer, table, entries⟩ := within k
  obtain ⟨e, parts⟩ := parts
  let pad (s : Str b) : Str f := Function.extend (Fin.castLE long) s 0
  have read (s : Str b) : pad s ∘ Fin.castLE long = s := Function.extend_comp (Fin.castLE_injective long) s 0
  refine .of_card_le (C := Fin ν × Str b × Fin (2 ^ (τ * f))) (J := Fin ν × Fin (2 ^ B)) pos ?_ ?_
    (fun c x y => (if index c.1 x = c.2.1 then 1 else 0) * e c.2.2 (pad ∘ pointer c.1 x) y) fun o => ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    refine (Nat.mul_le_mul_right _ few).trans ?_
    simp only [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · simp only [Fintype.card_prod, Fintype.card_fin, pow_add, mul_comm (2 ^ B)]
    exact Nat.mul_le_mul_right _ few
  · choose W h ignores eq using fun (m : Fin ν) (μ : Str b) =>
      parts (Φ μ, fun y s => table m (a, p.put o y) (s ∘ Fin.castLE long))
    refine ⟨fun c => W c.1 c.2.1 c.2.2, fun ι i x => h ι.1 (index ι.1 x) ι.2 i (pad ∘ pointer ι.1 x),
      fun _ _ _ => ignores .., fun x y => ?_⟩
    simp only [entries, Fintype.sum_prod_type, ← Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← eq]
    simp only [Function.comp_def] at read ⊢
    simp only [read]

/-- The condition of `IdentityGivesPads` gives that of `FormsGivePads`, with τ + 1 for τ. -/
theorem identity_gives_forms {n v T τ Λ b u : ℕ} (pos : 0 < T) (narrow : v + v ≤ n) (short : b ≤ u) (fits : b ≤ n)
    (matrices : ∀ f ∈ Set.Icc b (2 * n), PseudorandomWithin {θ : TallMatrix n | ∀ (p : Placement n T f) a,
      HasTwoParts (τ * f + u) Λ fun o x y => θ (a, p.put o y) x} S ε)
    {R G R' G' : Set (Fin n)} (disjoint : [R, G, R', G'].Pairwise Disjoint) (D : Rule R G T) (Z : Rule R' G' 2) :
    PseudorandomWithin {F : Str v → Str v → Table n |
      ∀ α β, ∃ f g, D.IsForm Λ f ∧ Z.IsForm ((τ + 1) * (G.ncard + u)) g ∧ F α β = f + g} S ε := by
  classical
  have small : G.ncard ≤ n := (Set.ncard_le_card G).trans_eq (Nat.card_fin n)
  obtain ⟨Key, _, _, θ, within, secure⟩ := matrices (G.ncard + b) ⟨by omega, by omega⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at disjoint
  obtain ⟨⟨RG, -, RG'⟩, ⟨GR', GG'⟩, R'G', -⟩ := disjoint
  obtain ⟨j⟩ : Nonempty (G ↪ Fin (G.ncard + b)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega)
  -- The coordinates in the second set of Z give the column, and the others give the row.
  let pair (α β : Str v) : Str n := Function.extend (Fin.castLE narrow) (Fin.append α β) 0
  let row (x : Str n) : Str n := fun ξ => if ξ ∈ Z.sets x 1 then 0 else x ξ
  let column (x : Str n) : Str n := fun ξ => if ξ ∈ Z.sets x 1 then x ξ else 0
  let read : TallMatrix n →+ Str v → Str v → Table n :=
    ⟨⟨fun θ α β x => θ (pair α β, row x) (column x), rfl⟩, fun _ _ => rfl⟩
  have onto : Function.Surjective read := by
    let entry (q : Str v × Str v × Str n) := ((pair q.1 q.2.1, row q.2.2), column q.2.2)
    have injective : Function.Injective entry := by
      rintro ⟨α, β, x⟩ ⟨α', β', x'⟩ same
      simp only [entry, Prod.mk.injEq] at same ⊢
      have total (x : Str n) : x = row x + column x := funext fun ξ => by
        simp only [row, column, Pi.add_apply]; split <;> simp
      have halves := Function.extend_injective (Fin.castLE_injective narrow) 0 same.1.1
      refine ⟨funext fun i => ?_, funext fun i => ?_, by rw [total x, total x', same.1.2, same.2]⟩
      · simpa using congrFun halves (Fin.castAdd v i)
      · simpa only [Fin.append_right] using congrFun halves (Fin.natAdd v i)
    exact fun F => ⟨fun r x => Function.extend entry (fun q => F q.1 q.2.1 q.2.2) 0 (r, x),
      funext₃ fun α β x => injective.extend_apply (fun q => F q.1 q.2.1 q.2.2) 0 (α, β, x)⟩
  refine ⟨Key, ‹_›, ‹_›, fun k => read (θ k), fun k α β => ?_, ?_⟩
  swap
  · have := Indist.map_proj secure (f := read) (show IsProj fun θ : TallMatrix n => fun α β x =>
      θ (pair α β, row x) (column x) by fun_prop)
    rwa [unif_map, law_of_surjective read onto] at this
  -- The sets of D are the blocks.
  let place (s : Fin T → Set (Fin n)) : Placement n T (G.ncard + b) :=
    { coordinates := Finset.univ.filter fun ξ => ξ ∈ G ∧ ∃ i, ξ ∈ s i
      block ξ := (Finset.mem_filter.1 ξ.2).2.2.choose
      position := ⟨fun ξ => j ⟨ξ, (Finset.mem_filter.1 ξ.2).2.1⟩, fun _ _ same =>
        Subtype.ext (Subtype.mk.inj (j.injective same))⟩ }
  let rest (x : Str n) : Str n := fun ξ => if ∃ i, ξ ∈ D.sets x i then 0 else row x ξ
  let blocks (x : Str n) (i : Fin T) : Str (G.ncard + b) :=
    Function.extend j (fun ξ => if ξ.val ∈ D.sets x i then x ξ else 0) 0
  have put (x : Str n) : (place (D.sets x)).put (rest x) (blocks x) = row x := funext fun ξ => by
    by_cases mem : ξ ∈ (place (D.sets x)).coordinates
    · have inG := (Finset.mem_filter.1 mem).2.1
      refine (dite_eq_left mem).trans ((j.injective.extend_apply _ _ ⟨ξ, inG⟩).trans ?_)
      exact (ite_eq_left (Finset.mem_filter.1 mem).2.2.choose_spec).trans
        (ite_eq_right fun inZ => Set.disjoint_left.1 GG' inG (Z.subset _ _ inZ)).symm
    · exact (dite_eq_right mem).trans (ite_eq_right fun ⟨i, hi⟩ =>
        mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, D.subset _ _ hi, i, hi⟩))
  choose e parts using fun p => (within k p (pair α β)).mono pos
    (show _ ≤ (τ + 1) * (G.ncard + u) by nlinarith [Nat.mul_le_mul_left τ short]) le_rfl
  choose W h ignores eq using parts
  have still {x x' : Str n} {s : Set (Fin n)} (same : Set.EqOn x x' sᶜ) (inside : s ⊆ G ∨ s ⊆ G') :
      D.sets x = D.sets x' ∧ Z.sets x = Z.sets x' :=
    ⟨D.dependsOn fun ξ mem => same fun hs => inside.elim (Set.disjoint_left.1 RG mem <| · hs)
      (Set.disjoint_left.1 RG' mem <| · hs),
    Z.dependsOn fun ξ mem => same fun hs => inside.elim (Set.disjoint_right.1 GR' mem <| · hs)
      (Set.disjoint_left.1 R'G' mem <| · hs)⟩
  have sameBlocks {x x' : Str n} {s : Set (Fin n)} (same : Set.EqOn x x' sᶜ) (sets : D.sets x = D.sets x') {i : Fin T}
      (apart : Disjoint (D.sets x i) s) : blocks x i = blocks x' i :=
    congrArg (Function.extend j · 0) (funext fun ξ => sets ▸ if_ctx_congr Iff.rfl
      (fun mem => same (Set.disjoint_left.1 apart mem)) fun _ => rfl)
  have sameColumn {x x' : Str n} {s : Set (Fin n)} (same : Set.EqOn x x' sᶜ) (sets : Z.sets x = Z.sets x')
      (apart : Disjoint (Z.sets x 1) s) : column x = column x' :=
    funext fun ξ => by
      simp only [column, ← sets]
      exact if_ctx_congr Iff.rfl (fun mem => same (Set.disjoint_left.1 apart mem)) fun _ => rfl
  have sameRest {x x' : Str n} {s : Set (Fin n)} (same : Set.EqOn x x' sᶜ) (sets : D.sets x = D.sets x')
      (sets' : Z.sets x = Z.sets x') (inside : s ⊆ Z.sets x 1 ∨ ∃ i, s ⊆ D.sets x i) : rest x = rest x' :=
    funext fun ξ => by
      simp only [rest, row, ← sets, ← sets']
      split_ifs with inD inZ
      exacts [rfl, rfl, same fun hs => inside.elim (inZ <| · hs) fun ⟨i, hi⟩ => inD ⟨i, hi hs⟩]
  refine ⟨_, _, ⟨fun ι i x => h (place (D.sets x)) (rest x) ι i (column x) (blocks x), fun ι i x x' same => ?_, rfl⟩,
    ⟨fun c => ![fun x => e (place (D.sets x)) c (column x) (blocks x),
      fun x => W (place (D.sets x)) (rest x) c (blocks x)], fun c i x x' same => ?_, rfl⟩, funext fun x => ?_⟩
  · obtain ⟨sets, sets'⟩ := still same (.inl (D.subset x i))
    simp only [← sets, ← sameRest same sets sets' (.inr ⟨i, le_rfl⟩),
      ← sameColumn same sets' (GG'.symm.mono (Z.subset x 1) (D.subset x i))]
    exact ignores _ _ _ _ _ fun i' ne => sameBlocks same sets (D.disjoint x ne)
  · obtain ⟨sets, sets'⟩ := still same (.inr (Z.subset x i))
    have unmoved : blocks x = blocks x' := funext fun i' =>
      sameBlocks same sets (GG'.mono (D.subset x i') (Z.subset x i))
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [Matrix.cons_val_zero, ← sets, ← unmoved, ← sameColumn same sets' (Z.disjoint x one_ne_zero)]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← sets, ← unmoved, ← sameRest same sets sets' (.inl le_rfl)]
  · have := eq (place (D.sets x)) (rest x) (column x) (blocks x)
    simp only [put] at this
    simp only [Pi.add_apply, Finset.sum_apply, Finset.prod_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.mul_apply]
    exact this.trans (add_comm ..)

/-- **The decompositions of Theorem 17.4 meet the conditions of Theorem 18.27,** with b = b' = z and as many lookups as
in Lemma 29.13. So the exponent 3/10 and the constant 256 fit together. -/
theorem decompositions_leave_room (κ x : ℕ) (hκ : 0 < κ) : ∃ j T τ B₀, ∀ᶠ z in atTop,
    let t : PadTree := { κ, j, z, n := (2 ^ j) ^ exponent κ * z }
    t.HasRoom T (τ + 1) (B₀ + z + z) ∧ z + z ≤ t.u ∧ ∀ K ≤ (8 * (2 ^ j) ^ exponent κ) ^ x,
      ∀ f ∈ Set.Icc z (2 * t.n), HasDecomposition K f T (τ * f) (B₀ + z) := by
  let E := exponent κ
  have wide : ∀ᶠ s : ℕ in atTop, segments κ * (segments κ + E * (4 * s) + 2) ≤ 2 ^ s := by growth
  obtain ⟨s, ⟨T, τ, B₀, pos, players, overhead, parts⟩, wide, large⟩ :=
    ((decompositions_exist (x * (4 * E + 3)) (4 * E + 1)).and (wide.and (eventually_ge_atTop (2 ^ 110)))).exists
  have one : 1 ≤ s := le_trans (Nat.two_pow_pos _) large
  have factors : 256 * (Nat.log 2 T + 2) ^ 3 ≤ s := by
    have root : (Nat.log 2 T : ℝ) ≤ (s : ℝ) ^ (3 / 10 : ℝ) := by
      rw [← Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_natCast]
      exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 pos.ne') players
    have power : Nat.log 2 T ^ 10 ≤ s ^ 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) root 10
      rw [← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_mul s.cast_nonneg] at this
      norm_num at this
      exact_mod_cast this
    generalize Nat.log 2 T = l at power
    obtain small | two := le_total l 2
    · calc _ ≤ 256 * (2 + 2) ^ 3 := by gcongr
        _ ≤ s := le_trans (by norm_num) large
    · refine (Nat.pow_le_pow_iff_left (n := 10) (by norm_num)).1 ?_
      calc _ ≤ (256 * (2 * l) ^ 3) ^ 10 := by gcongr; omega
        _ = 2 ^ 110 * (l ^ 10) ^ 3 := by ring
        _ ≤ s * (s ^ 3) ^ 3 := by gcongr
        _ = s ^ 10 := by ring
  refine ⟨4 * s, T, τ, B₀, ?_⟩
  obtain ⟨f₀, parts⟩ := eventually_atTop.1 parts
  filter_upwards [eventually_ge_atTop f₀, eventually_ge_atTop (B₀ + 256 * (T + 1) ^ 3 + 1)] with z long larger
  have three : 3 * z ≤ 2 ^ (4 * s) * z :=
    Nat.mul_le_mul_right z (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 4 * s by omega)))
  refine ⟨⟨⟨hκ, wide.trans (Nat.pow_le_pow_right two_pos (show s ≤ 4 * s by omega)), by dsimp only; omega, le_rfl⟩,
    pos, ?_, ?_⟩, ?_,
    fun K few f ⟨low, high⟩ => (parts f (long.trans low) K (few.trans ?_)).mono pos le_rfl ?_⟩
  · calc _ ≤ 2 ^ s * 2 ^ (s + 1) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos factors) ?_
          have := Nat.pow_le_pow_right two_pos one
          omega
      _ ≤ 2 ^ (4 * s) := pow_add 2 s _ ▸ Nat.pow_le_pow_right two_pos (by omega)
  · exact le_trans (by omega) three
  · exact le_trans (by omega) three
  · rw [show 8 = 2 ^ 3 from rfl, ← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (3 * x) one])
  · refine Nat.add_le_add_left (Nat.div_le_of_le_mul (high.trans ?_)) _
    dsimp only
    rw [← mul_assoc, ← pow_mul, ← pow_succ']
    exact Nat.mul_le_mul_right z (Nat.pow_le_pow_right two_pos (by nlinarith))

end ThreeXors.Paper
