import Vrf.Symmetric.Keys.Statement.Calls
import Vrf.Symmetric.Keys.Proof.Same
import Vrf.Math.Ideal.Proof.CoefficientCount
import Vrf.Math.Ascon.Main
/-! # Rows (c) and (d) and the hashed AES mode as keyed calls, with their crowds -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Finset Function
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {Ω U ι S : Type}

theorem mean_pair (μ : PMF U) (τ : PMF Ω) (g : U × Ω → ℝ≥0∞) : mean (pair μ τ) g = mean μ fun u => mean τ fun w => g (u, w) := by
  simp [pair]
theorem pair_apply (μ : PMF U) (τ : PMF Ω) (u w) : pair μ τ (u, w) = μ u * τ w := by
  rw [← mean_ind_eq, mean_pair]
  simp only [Prod.mk.injEq, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
/-- The mean of the largest of some counts, by three thresholds. -/
theorem mean_top (p : PMF Ω) (n : Ω → ι → ℕ) (a b c B : ℕ) (hB : ∀ w i, n w i ≤ B) {x y z : ℝ}
    (hx : mass p {w | ∃ i, a < n w i} ≤ x) (hy : mass p {w | ∃ i, a + b < n w i} ≤ y) (hz : mass p {w | ∃ i, a + b + c < n w i} ≤ z) :
    mean p (fun w => ⨆ i, (n w i : ℝ≥0∞)) ≤ .ofReal (a + b * x + c * y + B * z) := by
  have x0 := (mass_nonneg _ _).trans hx; have y0 := (mass_nonneg _ _).trans hy; have z0 := (mass_nonneg _ _).trans hz
  calc _ ≤ mean p fun w => (a : ℝ≥0∞) + b * ind (∃ i, a < n w i) + c * ind (∃ i, a + b < n w i) + B * ind (∃ i, a + b + c < n w i) := by
        refine mean_mono _ fun w _ => iSup_le fun i => ?_
        by_cases h₃ : a + b + c < n w i
        · rw [ind_pos (p := ∃ i, a + b + c < n w i) ⟨i, h₃⟩, mul_one]; exact le_add_left (Nat.cast_le.2 (hB w i))
        refine le_add_right ?_
        by_cases h₂ : a + b < n w i
        · rw [ind_pos (p := ∃ i, a + b < n w i) ⟨i, h₂⟩, ind_pos (p := ∃ i, a < n w i) ⟨i, by omega⟩]; norm_cast; omega
        refine le_add_right ?_
        by_cases h₁ : a < n w i
        · rw [ind_pos (p := ∃ i, a < n w i) ⟨i, h₁⟩]; norm_cast; omega
        · exact le_add_right (Nat.cast_le.2 (by omega))
    _ ≤ _ := by
        simp only [mean_add, mean_const, mean_mul, ← ofReal_mass]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        gcongr
theorem ind_forall [Fintype ι] (Q : ι → Prop) : ind (∀ i, Q i) = ∏ i, ind (Q i) := by
  by_cases w : ∀ i, Q i
  · rw [ind_pos w, prod_eq_one fun a _ => ind_pos (w a)]
  · obtain ⟨a, ha⟩ := not_forall.1 w
    rw [ind_neg w]; exact (prod_eq_zero (mem_univ a) (ind_neg ha)).symm
/-- Events at different places of a uniform table are independent. -/
theorem places_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] [Fintype ι] {a : ι → A} (ha : a.Injective)
    (Q : ι → B → Prop) {ρ : ℝ≥0∞} (h : ∀ i, mean (unif B) (fun v => ind (Q i v)) ≤ ρ) :
    mean (unif (A → B)) (fun H => ind (∀ i, Q i (H (a i)))) ≤ ρ ^ Fintype.card ι := by
  have e (H : A → B) : ind (∀ i, Q i (H (a i))) = ∏ x, ind (∀ i, a i = x → Q i (H x)) := by
    rw [← ind_forall]; exact ind_congr ⟨fun w x i e => e ▸ w i, fun w i => w _ i rfl⟩
  simp only [e]
  rw [Ideal.mean_unif_pi fun x v => ind (∀ i, a i = x → Q i v)]
  refine (prod_le_prod_of_subset_of_le_one' (subset_univ (univ.image a)) fun _ _ _ => mean_ind_le_one _ _).trans ?_
  rw [prod_image fun _ _ _ _ e => ha e]
  exact prod_le_pow_card _ _ _ fun i _ => (mean_ind_mono _ fun v _ w => w i rfl).trans (h i)
/-- `t` entries of a uniform table with one image under `φ`. -/
theorem table_crowd {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] [Fintype C] (φ : B → C) {ρ : ℝ}
    (h : ∀ c, mass (unif B) {v | φ v = c} ≤ ρ) (t : ℕ) :
    mass (unif (A → B)) {H | ∃ c, t ≤ {a | φ (H a) = c}.ncard} ≤ Fintype.card C * ((Fintype.card A).choose t * ρ ^ t) := by
  refine le_trans (mass_mono _ (E' := fun H => ∃ c ∈ univ, ∃ T ∈ (univ : Finset A).powersetCard t, ∀ a ∈ T, φ (H a) = c)
    fun H ⟨c, hc⟩ => ?_) (mass_union _ _ _ fun c _ => (mass_union _ _ _ (b := ρ ^ t) fun T hT => ?_).trans_eq (by simp))
  · rw [Set.ncard_eq_toFinset_card'] at hc
    obtain ⟨T, sub, e⟩ := exists_subset_card_eq hc
    exact ⟨c, mem_univ _, T, mem_powersetCard.2 ⟨subset_univ _, e⟩, fun a ha => by simpa using sub ha⟩
  · have ρ0 := (mass_nonneg _ _).trans (h c)
    rw [mass_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have := places_le (a := fun a : T => a.1) Subtype.val_injective (fun _ v => φ v = c) (ρ := .ofReal ρ)
      fun _ => (ofReal_mass _ _).ge.trans (ENNReal.ofReal_le_ofReal (h c))
    rw [Fintype.card_coe, (mem_powersetCard.1 hT).2, ← ENNReal.ofReal_pow ρ0] at this
    simpa using this

theorem table_top {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] [Fintype C] (φ : B → C) {ρ nA nC : ℝ}
    (h : ∀ c, mass (unif B) {v | φ v = c} ≤ ρ) (hA : Fintype.card A = nA) (hC : Fintype.card C = nC) (τ : PMF Ω) (a b c : ℕ)
    {X : (A → B) × Ω → ℝ≥0∞} (hX : ∀ w, X w ≤ ⨆ c, ({a | φ (w.1 a) = c}.ncard : ℝ≥0∞)) : mean (pair (unif (A → B)) τ) X ≤
      .ofReal (a + b * (nC * (nA ^ (a + 1) / (a + 1).factorial * ρ ^ (a + 1))) +
        c * (nC * (nA ^ (a + b + 1) / (a + b + 1).factorial * ρ ^ (a + b + 1))) +
        nA * (nC * (nA ^ (a + b + c + 1) / (a + b + c + 1).factorial * ρ ^ (a + b + c + 1)))) := by
  have ρ0 := (mass_nonneg _ _).trans (h (φ (Classical.arbitrary B)))
  have tail (t) : mass (unif (A → B)) {H | ∃ c, t < {a | φ (H a) = c}.ncard} ≤
      nC * (nA ^ (t + 1) / (t + 1).factorial * ρ ^ (t + 1)) := by
    refine (table_crowd φ h (t + 1)).trans ?_
    have : ((Fintype.card A).choose (t + 1) : ℝ) ≤ _ := Nat.choose_le_pow_div (t + 1) (Fintype.card A)
    rw [← hA, ← hC]; gcongr
  rw [mean_pair, ← hA] at *
  exact le_trans (mean_mono _ fun H _ => mean_le _ fun w _ => hX (H, w)) (mean_top (unif (A → B)) (fun H c => {a | φ (H a) = c}.ncard)
    a b c _ (fun _ _ => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le) (tail _) (tail _) (tail _))

/-! ## The AES mode -/
@[reducible] def modeCalls [Fintype S] (a b : Ω → S → Fin 2 → Bits 128) : Calls Ω (Bits 128) (Bits 128) where
  S := S
  K := Bits 128
  I := Fin 2
  a := a
  b := b
  inp := .id _
  out := .id _
  inp_inj := injective_id
  out_inj := injective_id
theorem mode_amb [Fintype S] (a b : Ω → S → Fin 2 → Bits 128) (E w c) :
    (modeCalls a b).amb E w c ↔ (a w c.1).Injective ∧ modeKey E (a w c.1) (b w c.1) c.2 := by
  simp only [Calls.amb, modeKey, funext_iff]; rfl
theorem mode_weight [Fintype S] (a b : Ω → S → Fin 2 → Bits 128) : (modeCalls a b).weight = 1 / (2 ^ 128 - 1) := by
  simp [Calls.weight]; norm_num
/-- The cipher key seed‖i. -/
def tagged (s : Bits 127) (i : Fin 2) : Bits 128 := Fin.snoc (α := fun _ => F2) s (i : F2)
theorem tagged_inj {s s' i i'} (e : tagged s i = tagged s' i') : s = s' ∧ i = i' := by
  have := Fin.snoc_inj.1 e; exact ⟨this.1, this.2⟩
theorem rowC_amb (b : Ω → Bits 127 → Fin 2 → Bits 128) (E w c) :
    (modeCalls (fun _ => tagged) b).amb E w c ↔ modeKey E (tagged c.1) (b w c.1) c.2 :=
  (mode_amb ..).trans (and_iff_right fun _ _ e => (tagged_inj e).2)
theorem rowC_crowd (b : Ω → Bits 127 → Fin 2 → Bits 128) (w) : (modeCalls (fun _ => tagged) b).crowd w ≤ 1 :=
  iSup_le fun _ => Nat.cast_le_one.2 ((Set.ncard_le_one (Set.toFinite _)).2 fun _ h _ h' =>
    Prod.ext (tagged_inj (h.1.trans h'.1.symm)).1 (tagged_inj (h.1.trans h'.1.symm)).2)
abbrev ModeHash := Bits 128 × Fin 2 → Bits 128 × Bits 128
/-- Cipher keys and offsets from the hash in the side draw. -/
abbrev hashedCalls (Ω : Type) := modeCalls (Ω := ModeHash × Ω) (fun w s i => (w.1 (s, i)).1) fun w s i => (w.1 (s, i)).2
theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp
theorem mass_fst {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (c : A) :
    mass (unif (A × B)) {v | v.1 = c} = (Fintype.card A : ℝ)⁻¹ := by
  rw [← mass_point c, mass_eq, mass_eq, mean_unif_prod]; simp
set_option exponentiation.threshold 10000 in
theorem hashed_crowd (τ : PMF Ω) : mean (pair (unif ModeHash) τ) (hashedCalls Ω).crowd ≤ .ofReal 43 := by
  have one (c : Bits 128) : mass (unif (Bits 128 × Bits 128)) {v | v.1 = c} ≤ 1 / 2 ^ 128 :=
    (mass_fst c).trans_le (by rw [card_bits]; norm_num)
  refine (table_top (nA := 2 ^ 129) (nC := 2 ^ 128) Prod.fst one (by rw [Fintype.card_prod, card_bits]; norm_num)
    (by rw [card_bits]; norm_num) τ 42 1 26 fun w => ?_).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  exact iSup_le fun x => le_iSup_of_le x.1 (Nat.cast_le.2 (Set.ncard_le_ncard (fun c h => h.1) (Set.toFinite _)))

/-! ## Ascon's 128-bit form -/
open Ascon
def putHom (a : Fin 5) : Ascon.Key F2 →+ State F2 where
  toFun := put a
  map_zero' := by funext i; simp [put]
  map_add' k k' := by funext i; simp only [put, Pi.add_apply]; split_ifs <;> simp
theorem put_inj (a : Fin 5) : Injective (put (K := F2) a) := fun k k' e => by
  have ne : a + 1 ≠ a := by simp
  exact Prod.ext (by simpa [put] using congrFun e a) (by simpa [put, ne] using congrFun e (a + 1))
@[reducible] def asconCalls [Fintype S] (h : Ω → S → State F2) : Calls Ω Unit (State F2) where
  S := S
  K := Ascon.Key F2
  I := Unit
  a _ _ _ := ()
  b w s _ := h w s
  inp := putHom 1
  out := (AddMonoidHom.mk' lin lin_add).comp (putHom 3)
  inp_inj := put_inj 1
  out_inj := (LeftInverse.injective unlin_lin).comp (put_inj 3)
theorem ascon_amb [Fintype S] (h : Ω → S → State F2) (P w s y) :
    (asconCalls h).amb P w (s, fun _ => y) ↔ asconKey P (h w s) y := by
  simp only [Calls.amb, asconKey, funext_iff, Calls.val, add_comm (h w s), forall_const]
  exact and_iff_right fun _ _ _ => rfl
theorem card_lane : Fintype.card (Lane F2) = 2 ^ 64 := by simp
theorem card_state : Fintype.card (State F2) = 2 ^ 320 := by
  rw [Fintype.card_fun, card_lane, Fintype.card_fin, ← pow_mul]
theorem card_key : Fintype.card (Ascon.Key F2) = 2 ^ 128 := by simp
theorem ascon_K [Fintype S] (h : Ω → S → State F2) : Fintype.card (asconCalls h).K = 2 ^ 128 := card_key
theorem ascon_I [Fintype S] (h : Ω → S → State F2) : Fintype.card (asconCalls h).I = 1 := Fintype.card_unit
/-- The three lanes without the key. -/
def unkeyed : State F2 →+ Lane F2 × Lane F2 × Lane F2 := .mk' (fun s => (s 0, s 3, s 4)) fun _ _ => rfl
set_option exponentiation.threshold 1000 in
theorem ascon_crowd (τ : PMF Ω) :
    mean (pair (unif (Bits 128 → State F2)) τ) (asconCalls fun w (s : Bits 128) => w.1 s).crowd ≤ .ofReal 4 := by
  have e' : (Fintype.card (Lane F2 × Lane F2 × Lane F2) : ℝ) = 2 ^ 192 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_lane]; norm_num
  have one (c) : mass (unif (State F2)) {v | unkeyed v = c} ≤ 1 / 2 ^ 192 :=
    (mass_hom unkeyed (fun c => ⟨![c.1, 0, 0, c.2.1, c.2.2], rfl⟩) (· = c)).trans_le ((mass_point c).trans_le (by rw [e', one_div]))
  refine (table_top (nA := 2 ^ 128) unkeyed one (by rw [card_bits]; norm_num) e' τ 3 1 0 fun w => ?_).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))
  refine iSup_le fun x => le_iSup_of_le (unkeyed x.2) (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn Prod.fst (fun c ⟨_, k, e⟩ => ?_) (fun _ _ _ _ e => Prod.ext e rfl) (Set.toFinite _)
  show unkeyed (w.1 c.1) = _
  rw [← e]; simp [unkeyed, putHom, put]
end Vrf.Symmetric.Keys
