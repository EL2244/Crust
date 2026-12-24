import Vrf.Symmetric.Keys.Proof.Binds
import Vrf.Math.Ideal.Coefficient
import Common.Coins.Main
/-! # Theorem A with matrices from an ideal cipher in counter mode

For almost every cipher, each context meets about its fair share of bad digests (`Common.Coins.factor`). -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Finset Matrix
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {B ι K : Type}

theorem mass_unif [Fintype B] [Nonempty B] (E : B → Prop) : mass (unif B) {b | E b} = (univ.filter E).card / Fintype.card B := by
  rw [mass, PMF.toOuterMeasure_uniformOfFintype_apply]; simp [Fintype.card_subtype]
/-- Distinct blocks of a uniform permutation against independent uniform blocks. -/
theorem blocks_le [Fintype B] [d : DecidableEq B] [Nonempty B] [Fintype ι] [DecidableEq ι] {e : ι → B} (he : e.Injective) (E : (ι → B) → Prop) :
    mass (unif (Equiv.Perm B)) {π | E fun i => π (e i)} ≤
      Fintype.card B ^ Fintype.card ι / (Fintype.card B).descFactorial (Fintype.card ι) * mass (unif (ι → B)) {y | E y} := by
  obtain rfl : d = fun _ _ => propDecidable _ := Subsingleton.elim _ _
  refine le_trans (mass_mono _ (E' := fun π => ∃ y ∈ univ.filter E, y.Injective ∧ ∀ x ∈ univ.image fun i => (e i, y i), π x.1 = x.2)
    fun π h => ⟨_, mem_filter.2 ⟨mem_univ _, h⟩, π.injective.comp he, by simp⟩)
    ((mass_union _ _ _ (b := ((Fintype.card B).descFactorial (Fintype.card ι) : ℝ)⁻¹) fun y _ => ?_).trans_eq ?_)
  · by_cases h : y.Injective
    · simp only [h, true_and, mass_eq]
      rw [Ideal.perm_count, card_image_of_injective _ fun i j x => he (congrArg Prod.fst x), card_univ]
      · simp
      · simp only [coe_image]; rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ x; rw [he x]
      · simp only [coe_image]; rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ x; rw [h x]
    · simp [h, mass]
  · rw [mass_unif, Fintype.card_fun, Nat.cast_pow]
    have : (Fintype.card B : ℝ) ≠ 0 := by simp
    field_simp
theorem perm_near [Fintype B] [DecidableEq B] [Nonempty B] [Fintype ι] [DecidableEq ι] {e : ι → B} (he : e.Injective)
    (E : (ι → B) → Prop) (h : Fintype.card B ^ Fintype.card ι * 1000 ≤ 1001 * (Fintype.card B).descFactorial (Fintype.card ι)) :
    mass (unif (Equiv.Perm B)) {π | E fun i => π (e i)} ≤ 1.001 * mass (unif (ι → B)) {y | E y} := by
  refine (blocks_le he E).trans (mul_le_mul_of_nonneg_right (div_le_of_le_mul₀ (by positivity) (by positivity) ?_) (mass_nonneg _ _))
  have : (Fintype.card B : ℝ) ^ Fintype.card ι * 1000 ≤ 1001 * (Fintype.card B).descFactorial (Fintype.card ι) := by exact_mod_cast h
  linarith
theorem counter_inj : counter.Injective := fun a b e => Fin.ext <| Nat.eq_of_testBit_eq fun i => by
  by_cases h : i < 128
  · have := congrFun e ⟨i, h⟩
    simp only [counter] at this
    revert this; cases a.val.testBit i <;> cases b.val.testBit i <;> simp
  · have big (c : Fin 320) : c.val.testBit i = false :=
      Nat.testBit_lt_two_pow (c.2.trans_le (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (not_lt.1 h))))
    rw [big, big]
def rowsHom : (Fin 320 → Bits 128) →+ Matrix (Fin 160) (Fin 200) F2 := ⟨⟨rows, rfl⟩, fun _ _ => rfl⟩
theorem rows_onto : Function.Surjective rowsHom := fun M =>
  ⟨fun n b => if h : 128 * (n.val % 2) + b.val < 200 then M ⟨n.val / 2, by omega⟩ ⟨_, h⟩ else 0, by
    ext i c
    show dite _ _ _ = _
    rw [dif_pos (by simp only; omega)]
    congr 2 <;> simp only <;> omega⟩
theorem ratio {N b : ℕ} (hN : N = 2 ^ 128) (hb : b ≤ 2 ^ 20) : N ^ b * 1000 ≤ 1001 * N.descFactorial b := by
  have N0 : (0 : ℝ) < N := by rw [hN]; positivity
  have le : b ≤ N := hb.trans (by rw [hN]; norm_num)
  have a : ((N - b : ℕ) : ℝ) ^ b ≤ N.descFactorial b := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_sub_le_descFactorial N b)
  have r : (b : ℝ) / N ≤ 1 / 2 ^ 108 := by
    rw [div_le_div_iff₀ N0 (by positivity), hN]
    have : (b : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hb
    push_cast; linarith
  have c := one_add_mul_le_pow (a := -((b : ℝ) / N)) (by linarith [show (1 : ℝ) / 2 ^ 108 ≤ 1 by norm_num]) b
  have d : (b : ℝ) * (b / N) ≤ 2 ^ 20 * (1 / 2 ^ 108) := mul_le_mul (by exact_mod_cast hb) r (by positivity) (by positivity)
  have e : ((N - b : ℕ) : ℝ) ^ b = N ^ b * (1 + -((b : ℝ) / N)) ^ b := by
    rw [← mul_pow, Nat.cast_sub le]; congr 1; field_simp; ring
  have f : (1000 / 1001 : ℝ) ≤ (1 + -((b : ℝ) / N)) ^ b := le_trans (by norm_num at d ⊢; linarith) c
  have : (N : ℝ) ^ b * 1000 ≤ 1001 * N.descFactorial b := by nlinarith [mul_le_mul_of_nonneg_left f (pow_pos N0 b).le]
  exact_mod_cast this
/-- Strings expanded from digests: the share of bad digests, in every context at once. -/
theorem expand_le {C V Y : Type} [Fintype C] [DecidableEq C] [Fintype V] [Fintype Y] [Nonempty C] [Nonempty V] [Nonempty Y] (bad : Y → V → Prop)
    {ε δ t : ℝ} (h : ∀ y, mass (unif V) {v | bad y v} ≤ ε) (h0 : 0 ≤ δ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ share : (C → V) → ℝ, (∀ E y, mass (unif C) {d | bad y (E d)} ≤ share E) ∧ mean (unif (C → V)) (fun E => .ofReal (share E)) ≤
      .ofReal ((1 + t) * ε + δ + Fintype.card Y * Real.exp (-(t * Fintype.card C * δ))) := by
  choose top htop using fun g : Unit × C → V => Finite.exists_max fun y : Y => Coins.part bad g ((), y)
  have fin (E y) : Coins.part (A := Unit) (C := C) bad E y ≠ ⊤ := mean_ne_top _ fun _ => ind_le_one _
  have e0 : 0 ≤ ε := (mass_nonneg _ _).trans (h (Classical.arbitrary _))
  refine ⟨fun E => (Coins.part bad (fun x => E x.2) ((), top fun x => E x.2)).toReal, fun E y =>
    (mass_eq _ _).le.trans (ENNReal.toReal_mono (fin _ _) (htop (fun x => E x.2) y)), ?_⟩
  simp only [ENNReal.ofReal_toReal (fin _ _)]
  refine le_trans (le_of_eq ?_) ((Coins.factor Unit C V Y bad (fun g => .pure ((), top g)) δ t h0 t0 t1).trans ?_)
  · simp only [Coins.luck, mean_pure]
    let e : (C → V) ≃ (Unit × C → V) := ⟨fun E x => E x.2, fun g c => g ((), c), fun _ => rfl, fun _ => rfl⟩
    have := mean_unif_congr e fun g => Coins.part bad g ((), top g)
    refine this.trans ?_
    congr! 2
  · have fair : Coins.fair bad (fun g : Unit × C → V => .pure ((), top g)) ≤ .ofReal ε :=
      mean_le _ fun _ _ => mean_le _ fun x _ => (ofReal_mass _ (bad x.2)).ge.trans (ENNReal.ofReal_le_ofReal (h _))
    rw [Fintype.card_unique, Nat.cast_one, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_add (p := _ + δ) (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) h0,
      ENNReal.ofReal_mul (p := 1 + t) (by positivity)]
    gcongr
theorem exists_list [Finite K] [Nonempty K] {S : Set K} {L : ℕ} (h : S.ncard ≤ L) : ∃ f : Fin L → K, S ⊆ Set.range f := by
  have := Fintype.ofFinite S
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin L) (by
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  exact ⟨Function.extend e (·.1) fun _ => Classical.arbitrary K, fun k hk => ⟨e ⟨k, hk⟩, e.injective.extend_apply ..⟩⟩

theorem items {Y : ℕ} (a : Y ≤ 2 ^ 139600) :
    (Y : ℝ) * Real.exp (-(1 / 2 ^ 8 * Fintype.card (Bits 256) * (1 / 2 ^ 150))) ≤ 1 / 2 ^ 160 := by
  have two (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) n
  have b : (Y : ℝ) ≤ Real.exp (139600 : ℕ) := le_trans (by exact_mod_cast a) (two _)
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (two 160) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff, show Fintype.card (Bits 256) = 2 ^ 256 by simp]
  norm_num
theorem val_stream {Ω Z' A : Type} {V' : Z' → Type} (tab : Ω → Table V') {n} (c) (r : (Fin n → Bits 128) → A) (u d) :
    Vole.val (tabs cipher tab u) (stream c r d) = r fun i => u.1 d (c i) := by
  simp only [stream, Core.left, Vole.val_map, Vole.val_each, Vole.val_via, Vole.val_call]; rfl
/-- Bounds for maps read from uniform blocks pass to blocks from the cipher. A context is the point, and for the second map
the list of keys. -/
theorem streamed (T : Stages) [Fintype T.K] [Nonempty T.K] {n₁ n₂ : ℕ} {c₁ : Fin n₁ → Bits 128} {r₁ : (Fin n₁ → Bits 128) → T.A₁}
    {c₂ : Fin n₂ → Bits 128} {r₂ : (Fin n₂ → Bits 128) → T.A₂} (i₁ : c₁.Injective) (i₂ : c₂.Injective) (b₁ : n₁ ≤ 2 ^ 20)
    (b₂ : n₂ ≤ 2 ^ 20) (L : ℕ) (few : Fintype.card T.C * (Fintype.card T.K ^ L + 1) ≤ 2 ^ 139600) {ε δ ε' : ℝ}
    (h₁ : ∀ c, mass (unif _) {y | ∃ p, L < {k | T.one c (r₁ y) k = p}.ncard} ≤ ε) (h0 : 0 ≤ δ)
    (h₂ : ∀ c k k', k ≠ k' → mass (unif _) {y | T.two c (r₂ y) k = T.two c (r₂ y) k'} ≤ δ) (hδ : L.choose 2 * δ ≤ ε)
    (le' : (1 + 1 / 2 ^ 8) * (1.001 * ε) + 1 / 2 ^ 150 + 1 / 2 ^ 160 ≤ ε') : T.BindsStreamed c₁ r₁ c₂ r₂ ε' := fun Ω Z' V' τ tab => by
  have e0 : 0 ≤ ε := (mul_nonneg (Nat.cast_nonneg _) h0).trans hδ
  let bad (y : T.C × Option (Fin L → T.K)) (π : Equiv.Perm (Bits 128)) : Prop :=
    y.2.elim (∃ p, L < {k | T.one y.1 (r₁ fun i => π (c₁ i)) k = p}.ncard) fun l =>
      ∃ k ∈ Set.range l, ∃ k' ∈ Set.range l, k ≠ k' ∧ T.two y.1 (r₂ fun i => π (c₂ i)) k = T.two y.1 (r₂ fun i => π (c₂ i)) k'
  obtain ⟨share, le, avg⟩ := expand_le (C := Bits 256) bad (ε := 1.001 * ε) (δ := 1 / 2 ^ 150) (t := 1 / 2 ^ 8) (fun ⟨c, o⟩ => match o with
    | none => (perm_near i₁ (fun y => ∃ p, L < {k | T.one c (r₁ y) k = p}.ncard) (ratio (by simp) (by simpa))).trans
        (mul_le_mul_of_nonneg_left (h₁ c) (by norm_num))
    | some l => (perm_near i₂ (fun y => ∃ k ∈ Set.range l, ∃ k' ∈ Set.range l, k ≠ k' ∧ T.two c (r₂ y) k = T.two c (r₂ y) k')
        (ratio (by simp) (by simpa))).trans (mul_le_mul_of_nonneg_left ((clash_le _ (fun y => T.two c (r₂ y)) (h₂ c) h0 (by
          rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp))).trans hδ) (by norm_num)))
    (by positivity) (by positivity) (by norm_num)
  have nd {n A} (c) (r : (Fin n → Bits 128) → A) (d) : NoDraw (stream (V' := V') c r d) :=
    Vole.noDraw_map _ (Vole.noDraw_each fun _ => Vole.noDraw_via (fun _ => Vole.noDraw_call _) (Vole.noDraw_call _))
  refine Expand.binds L (nd _ _) (nd _ _) _ _ (fun u => share u.1) (le_trans (by positivity) le') (fun u c => ?_) (fun u c S hS => ?_) ?_
  · refine le_trans (mass_mono _ fun d hd => ?_) (le u.1 (c, none))
    rwa [Expand.Full, val_stream] at hd
  · obtain ⟨l, hl⟩ := exists_list hS
    refine le_trans (mass_mono _ fun d hd => ?_) (le u.1 (c, some l))
    rw [Expand.Clash, val_stream] at hd
    obtain ⟨k, hk, k', hk', h⟩ := hd
    exact ⟨k, hl hk, k', hl hk', h⟩
  · simp only [pair, mean_bind, mean_map, mean_const]
    refine avg.trans (ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (items ?_)).trans le'))
    rwa [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin]
theorem theoremACounter : TheoremACounter := fun f => streamed (selfBinding f) counter_inj counter_inj (by norm_num) (by norm_num) (2 ^ 10)
  (by rw [card_selfKey, show Fintype.card (Ascon.State F2) = (2 ^ 64) ^ 5 by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]]
      decide +kernel) (ε := 1 / 2 ^ 141) (δ := 1 / 2 ^ 160)
  (fun c => (mass_hom rowsHom rows_onto fun M => ∃ p, 2 ^ 10 < {k | (selfBinding f).one c M k = p}.ncard).trans_le
    ((masked_full lift_inj _ 10).trans (full_number.trans (by norm_num)))) (by positivity)
  (fun c k k' ne => (mass_hom rowsHom rows_onto fun M => (selfBinding f).two c M k = (selfBinding f).two c M k').trans_le
    (masked_pair (lift_inj.ne ne) _ _)) (by rw [mul_one_div]; exact pair_number) (by norm_num)
end Vrf.Symmetric.Keys
