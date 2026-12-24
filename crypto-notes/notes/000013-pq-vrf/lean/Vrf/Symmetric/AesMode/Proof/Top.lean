import Vrf.Symmetric.AesMode.Proof.Game
/-! # Collisions of hash values, and the bound -/
noncomputable section
namespace Vrf.Symmetric.AesMode
open Classical Common Vrf.Core Function Vrf.Tape Finset Setting
open AesSum (note Picks picks_from mean_beside)
open scoped ENNReal
attribute [-instance] instDecidableEqSum
section
variable {A X : Type} [Fintype A] [Nonempty A] [Fintype X] [Nonempty X]
def Equal (v : Fin 2 → A × X) : Prop := v 0 = v 1
/-- One cipher key, and blocks in rising order. -/
def Rising (v : Fin 3 → A × X) : Prop := (∀ i, (v i).1 = (v 0).1) ∧ StrictMono fun i => Fintype.equivFin X (v i).2
theorem equal_rare : mean (unif (Fin 2 → A × X)) (fun v => ind (Equal v)) ≤ (Fintype.card A * Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [← mean_unif_congr (finTwoArrowEquiv (A × X)).symm, mean_unif_prod, mean_comm]
  refine mean_le _ fun b _ => (mean_ind_eq _ b).le.trans ?_
  rw [unif_apply]; simp
theorem rising_rare : mean (unif (Fin 3 → A × X)) (fun v => ind (Rising v)) ≤ (6 * (Fintype.card A : ℝ≥0∞) ^ 2)⁻¹ := by
  refine (mean_unif_set {v | Rising v} (Fintype.card A * (Fintype.card X).choose 3) ?_).trans ?_
  · rw [← coe_filter_univ, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    refine (card_le_card_of_injOn (t := univ ×ˢ powersetCard 3 (univ : Finset (Fin (Fintype.card X))))
      (fun v => ((v 0).1, univ.image fun i => Fintype.equivFin X (v i).2)) (fun v hv => ?_) fun v hv v' hv' e => ?_).trans (by simp)
    · simp [card_image_of_injective _ (mem_filter.1 hv).2.2.injective]
    · have h := (mem_filter.1 hv).2; have h' := (mem_filter.1 hv').2
      have e2 := (h.2.range_inj h'.2).1 (by simpa using congrArg (fun u => (u.2 : Set (Fin (Fintype.card X)))) e)
      funext i
      exact Prod.ext ((h.1 i).trans ((congrArg Prod.fst e).trans (h'.1 i).symm)) ((Fintype.equivFin X).injective (congrFun e2 i))
  · have c : 6 * (Fintype.card X).choose 3 ≤ Fintype.card X ^ 3 := by
      have := Nat.descFactorial_le_pow (Fintype.card X) 3
      rwa [Nat.descFactorial_eq_factorial_mul_choose] at this
    rw [ENNReal.le_inv_iff_mul_le, ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul ?_
    simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin, one_mul]
    exact_mod_cast (calc _ = Fintype.card A ^ 3 * (6 * (Fintype.card X).choose 3) := by ring
      _ ≤ _ := by rw [mul_pow]; gcongr)
end
variable {C : Setting} {g : C.PK × C.In → C.A × C.X} {pk : C.PK} {l : Rec C.Rep}
theorem picks_twin (h : Twin g pk l) : Picks Equal (notes g pk l) := by
  obtain ⟨x, x', n, a, a', e⟩ := h
  refine ⟨![((pk, x), g (pk, x)), ((pk, x'), g (pk, x'))], fun i => by fin_cases i <;> exact mem_notes g ‹_›, fun i j e => ?_, e⟩
  fin_cases i <;> fin_cases j <;> simp_all
theorem picks_triple (h : Triple g pk l) : Picks Rising (notes g pk l) := by
  obtain ⟨x, a, k, inj⟩ := h
  let f (i) := Fintype.equivFin C.X (g (pk, x i)).2
  have hf : Injective (f ∘ Tuple.sort f) := ((Fintype.equivFin C.X).injective.comp inj).comp (Equiv.injective _)
  exact ⟨fun i => ((pk, x (Tuple.sort f i)), g (pk, x (Tuple.sort f i))), fun i => mem_notes g (a _),
    fun i j e => hf (congrArg (fun z => Fintype.equivFin C.X (g z).2) e), fun i => (k _).trans (k _).symm,
    (Tuple.monotone_sort f).strictMono_of_injective hf⟩

theorem law_le (C : Setting) (A : C.Sys.Player (List C.X)) {u h n g m} (b : C.Budget A u h n g m) (hN : 4 * u + 2 < Fintype.card C.X) :
    mean (C.world.law ((C.Sys.game C.lists).run A ())) ind ≤
      ((h + n + g : ℕ) ^ 2 * (Fintype.card C.A * Fintype.card C.X : ℝ≥0∞)⁻¹ + (h + n + g : ℕ) ^ 3 * (6 * (Fintype.card C.A : ℝ≥0∞) ^ 2)⁻¹) +
        (2 * u + g + m : ℕ) * ((Fintype.card C.X - (4 * u + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  let A' (pk) := ext g (A pk)
  have cw : Law.Calls Sum.isRight (whole A') (h + n + g) := add_assoc h n g ▸
    calls_whole (fun pk => by simpa using calls_ext (c := 0) (fun _ => le_rfl) (b.hash pk) g)
      fun pk => by simpa using calls_ext (c := 1) (fun _ => le_rfl) (b.ask pk) g
  refine (transfer_mean _ _ _ _ ind ((whole A').serve note []) (fun r => ind (Picks Equal r.2) + ind (Picks Rising r.2)) _
    fun t => ?_).trans (add_le_add_left ?_ _)
  · refine (mean_mono _ fun E _ => (lists_le t A E).trans (mean_mono _ fun k _ => mean_mono _ fun s _ =>
      right_le t _ (k, E) (b.guess _))).trans ?_
    refine le_trans ?_ (add_le_add_left (mean_congr _ fun E _ => (mean_whole t A' E
      fun l => ind (Picks Equal l) + ind (Picks Rising l)).symm).le _)
    have w := fun s => win_le t s (p := A') hN (fun pk => by simpa using calls_ext (c := 0) (fun _ => le_rfl) (b.cipher pk) g)
      (fun pk => by simpa using calls_ext (c := 0) (fun _ => le_rfl) (b.guess pk) g) fun pk => leaves_ext (b.list pk) g
    have w' := mean_le (unif C.Seed) fun s _ => w s
    simp only [mean_unif_prod] at w'
    rw [mean_comm, mean_congr _ fun k _ => mean_comm _ _ _, mean_comm] at w'
    refine le_trans ?_ (add_le_add_right w' _)
    simp only [← mean_add]
    refine mean_mono _ fun E _ => mean_mono _ fun k _ => mean_mono _ fun s _ => mean_mono _ fun r _ => ?_
    by_cases tw : Twin t (s, keyOf (k, E) s) r.2
    · rw [ind_pos (picks_twin tw), add_assoc]; exact (ind_le_one _).trans le_self_add
    by_cases tr : Triple t (s, keyOf (k, E) s) r.2
    · rw [ind_pos (picks_triple tr)]; exact (ind_le_one _).trans (le_add_self.trans le_self_add)
    exact (ind_mono fun w => ⟨w, tw, tr⟩).trans le_add_self
  · rw [mean_add, mean_beside, mean_beside]
    exact add_le_add (mean_le _ fun e _ => picks_from Equal _ cw equal_rare e) (mean_le _ fun e _ => picks_from Rising _ cw rising_rare e)
theorem listing_holds : Listing := by
  intro C A u h n g m b hN N M
  have l := law_le C A b hN
  rw [mean_ind_true] at l
  have a0 : (Fintype.card C.A : ℝ≥0∞) ≠ 0 := by simp
  have x0 : (Fintype.card C.X : ℝ≥0∞) ≠ 0 := by simp
  have d0 : ((Fintype.card C.X - (4 * u + 2) : ℕ) : ℝ≥0∞) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
  refine (ENNReal.toReal_mono (by finiteness) l).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, N, M]
  rw [Nat.cast_sub hN.le]
  push_cast; ring
set_option exponentiation.threshold 400 in
theorem listing192_holds : Listing192 := by
  intro C A u h n g m q b hX hA s hq
  refine (listing_holds C A u h n g m b (by rw [hX]; omega)).trans ?_
  simp only [hX, hA]
  have q0 : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hq
  have s1 : (h + n + g : ℝ) ≤ q := by exact_mod_cast (by omega : h + n + g ≤ q)
  have s2 : (2 * u + g + m : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : 2 * u + g + m ≤ 2 * q)
  have s3 : (u : ℝ) ≤ q := by exact_mod_cast (by omega : u ≤ q)
  have p : (0 : ℝ) ≤ q := by positivity
  push_cast
  have e1 : (2 * u + g + m : ℝ) / (2 ^ 128 - (4 * u + 2)) ≤ 2.035 * q / 2 ^ 128 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : (2 ^ 128 : ℝ) * 2 ≤ 2.035 * (2 ^ 128 - (4 * u + 2)) := by linarith
    nlinarith
  have e2 : (h + n + g : ℝ) ^ 3 / (6 * (2 ^ 192) ^ 2) ≤ q ^ 3 / 2 ^ 386 :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) (by norm_num)
  have e3 : (h + n + g : ℝ) ^ 2 / (2 ^ 192 * 2 ^ 128) ≤ 0.005 * q / 2 ^ 128 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (h + n + g : ℝ) ^ 2 ≤ q * 2 ^ 120 := by nlinarith [show (0 : ℝ) ≤ h + n + g by positivity]
    nlinarith
  linarith
end Vrf.Symmetric.AesMode
