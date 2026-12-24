import LogDepthKeys.Security.Flatten
import LogDepthKeys.Classes.Statements
import Shared.Complexity.Math.Sizes

/-!
# Three ways to say that `NC ≠ NC¹`

The assumption may be read for languages, for families of functions, or with one constant for all functions of a given
size. These agree, because a non-uniform language can hold the deepest function at each length.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

variable {ι : Type} [Fintype ι] {g : (ι → F2) → F2} {n v C : ℕ} {e : ℝ}

/-! ## From `n` to `⌊log n⌋` -/

theorem logb_le_two_mul_natLog (hn : 2 ≤ n) : logb 2 n ≤ (2 * Nat.log 2 n : ℕ) := by
  have := Nat.log_pos one_lt_two hn
  exact (logb_lt_natLog_two_add_one n).le.trans (by exact_mod_cast (by omega : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n))

theorem pow_le_two_pow_natLog (hn : 2 ≤ n) (C : ℕ) : n ^ C ≤ 2 ^ (C * (2 * Nat.log 2 n)) :=
  mul_assoc C 2 _ ▸ pow_le_two_pow_mul_log (mul_comm 2 C).le (Nat.log_pos one_lt_two hn)

theorem two_pow_natLog_le_pow (hn : 1 ≤ n) (C : ℕ) : 2 ^ (C * Nat.log 2 n) ≤ n ^ C :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) C)

/-- The constants in the size and the depth are absorbed by taking `v` to be a multiple of `log n`. -/
theorem HasCircuit.rescale (h : HasCircuit g (n ^ C) (C * logb 2 n ^ e)) (hn : 2 ≤ n) (he : 1 ≤ e)
    (hv : C * (2 * Nat.log 2 n) ≤ v) : HasCircuit g (2 ^ v) ((v : ℝ) ^ e) := by
  refine h.mono ((pow_le_two_pow_natLog hn C).trans (Nat.pow_le_pow_right two_pos hv)) ?_
  have := logb_two_natCast_nonneg n
  have hC : (C : ℝ) ≤ (C : ℝ) ^ e := by
    rcases C.eq_zero_or_pos with rfl | hC
    · exact Nat.cast_zero.trans_le (by positivity)
    · exact self_le_rpow_of_one_le (Nat.one_le_cast.2 hC) he
  have := logb_le_two_mul_natLog hn
  calc _ ≤ (C : ℝ) ^ e * ((2 * Nat.log 2 n : ℕ) : ℝ) ^ e := by gcongr
    _ = ((C * (2 * Nat.log 2 n) : ℕ) : ℝ) ^ e := by rw [Nat.cast_mul C, mul_rpow (by positivity) (by positivity)]
    _ ≤ _ := rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hv) (by linarith)

/-! ## Families -/

theorem Collapses.flatten (h : Collapses e) (he : 1 ≤ e) (C : ℕ) : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (ℓ : ℕ) (g : Str ℓ → F2), HasCircuit g (n ^ C) (C * logb 2 n ^ e) → HasCircuit g (n ^ K) (K * logb 2 n) := by
  obtain ⟨K, flat⟩ := h
  have grows : Tendsto (fun n => (C + 1) * (2 * Nat.log 2 n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by rw [add_mul]; omega) (Nat.tendsto_log_atTop one_lt_two)
  refine ⟨2 * K * (C + 1) + C + 1, ?_⟩
  filter_upwards [grows.eventually flat, eventually_ge_atTop 2] with n flat hn ℓ g hg
  have shallow := flat _ g (hg.rescale hn he (Nat.mul_le_mul_right _ C.le_succ))
  rw [show K * ((C + 1) * (2 * Nat.log 2 n)) = 2 * K * (C + 1) * Nat.log 2 n by ring] at shallow
  generalize 2 * K * (C + 1) = K at shallow
  refine shallow.hasCircuit.mono ?_ ?_
  · calc _ ≤ n ^ C + n ^ K := Nat.add_le_add hg.card_le (two_pow_natLog_le_pow (by omega) K)
      _ ≤ n ^ (K + C) + n ^ (K + C) := by gcongr <;> omega
      _ ≤ _ := by rw [← mul_two, pow_succ]; gcongr
  · rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (by omega)) (natLog_two_le_logb n) (by positivity) (by positivity)

theorem Collapses.subset (h : Collapses e) (he : 1 ≤ e) : Family.NC e ⊆ Family.NC 1 := fun g ⟨C, hg⟩ =>
  (h.flatten he C).imp fun K flat => by
    filter_upwards [hg, flat] with n hg flat
    simpa only [rpow_one] using flat _ _ hg

/-- The family of the deepest functions in `NCᵉ`. If it is in `NC¹`, then all are, with the same constant. -/
theorem exists_deepest (e : ℝ) :
    ∃ g : ∀ n, Str n → F2, Family.mk _ g ∈ Family.NC e ∧ (Family.mk _ g ∈ Family.NC 1 → Collapses e) := by
  classical
  have nonneg (n : ℕ) : 0 ≤ logb 2 n ^ e := rpow_nonneg (logb_two_natCast_nonneg n) e
  have deepest (n : ℕ) : ∃ g : Str n → F2, HasCircuit g (n + n) (logb 2 n ^ e) ∧
      ∀ f D, HasCircuit f (n + n) (logb 2 n ^ e) → HasDepth (coords _) D g → HasDepth (coords (Fin n)) D f := by
    let Class := {g : Str n → F2 // HasCircuit g (n + n) (logb 2 n ^ e)}
    have : Nonempty Class :=
      ⟨fun _ => 0, ((Computes.const (n := 0) (k := 0) 0).hasCircuit rfl).mono (by simp) (by simpa using nonneg n)⟩
    have depth (g : Class) : ∃ D, HasDepth (coords _) D g.1 := ⟨_, g.2.hasDepth⟩
    obtain ⟨g, most⟩ := Finite.exists_max fun g => Nat.find (depth g)
    exact ⟨g.1, g.2, fun f D hf hg =>
      (Nat.find_spec (depth ⟨f, hf⟩)).mono ((most _).trans (Nat.find_min' (depth g) hg))⟩
  choose g circuit deepest using deepest
  refine ⟨g, ⟨2, (eventually_ge_atTop 2).mono fun n hn => (circuit n).mono ?_ ?_⟩, fun ⟨K, shallow⟩ => ⟨K, ?_⟩⟩
  · rw [← mul_two, sq]
    gcongr
  · exact le_mul_of_one_le_left (nonneg n) (by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually shallow] with v shallow ι _ f hf
  -- Give `f` unused inputs, so that it has exactly `2 ^ v`.
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le (hf.card_le.trans (Fintype.card_fin _).ge)
  obtain ⟨s, hs, circuit⟩ := hasCircuit_iff.1 hf
  have log : logb 2 (2 ^ v : ℕ) = v := by rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]
  have padded := deepest (2 ^ v) (fun x => f (x ∘ place)) _
    (hasCircuit_iff.2 ⟨s, by rw [Fintype.card_fin]; omega, log ▸ circuit.rename place⟩) shallow.hasDepth
  rw [log, rpow_one, ← Nat.cast_mul, Nat.floor_natCast] at padded
  refine ((padded.apply (e := 0) (a := fun z => Function.extend place z 0) fun j => ?_).congr
    fun z => by rw [Function.extend_comp place.injective]).mono (by omega)
  by_cases hj : ∃ i, place i = j
  · obtain ⟨i, rfl⟩ := hj
    exact (HasDepth.coord i).congr fun z => place.injective.extend_apply ..
  · exact (HasDepth.const 0).congr fun z => Function.extend_apply' _ _ j hj

theorem collapses_iff_subset (he : 1 ≤ e) : Collapses e ↔ Family.NC e ⊆ Family.NC 1 :=
  let ⟨_, mem, deepest⟩ := exists_deepest e
  ⟨fun h => h.subset he, fun h => deepest (h mem)⟩

/-! ## Languages -/

/-- A language is in `NC k` exactly if its family of functions is. -/
theorem mem_NC_iff {L : Lang} {k : ℕ} : L ∈ NC k ↔ Family.mk _ (fun n => onBits (atLength L n)) ∈ Family.NC k := by
  simp only [NC, Family.NC, Set.mem_ofPred_eq, hasCircuit_iff, onBool_onBits, Fintype.card_fin, rpow_natCast,
    Nat.log2_eq_log_two]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C + 2, ?_⟩
    filter_upwards [h, eventually_ge_atTop 2] with n h hn
    refine ⟨n ^ C, ?_, h.mono le_rfl (Nat.le_floor ?_)⟩
    · calc _ ≤ n ^ (C + 1) + n ^ (C + 1) :=
            Nat.add_le_add (Nat.le_self_pow (by omega) n) (Nat.pow_le_pow_right (by omega) C.le_succ)
        _ ≤ _ := by rw [← mul_two, pow_succ n (C + 1)]; gcongr
    · have := natLog_two_le_logb n
      push_cast
      gcongr
      linarith
  · rintro ⟨C, h⟩
    refine ⟨C * 2 ^ k, ?_⟩
    filter_upwards [h, eventually_ge_atTop 2] with n ⟨s, hs, h⟩ hn
    refine h.mono
      (le_trans (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right C (Nat.two_pow_pos k))))
      (Nat.floor_le_of_le ?_)
    rw [mul_assoc, ← mul_pow, Nat.cast_mul, Nat.cast_pow]
    gcongr
    exact logb_le_two_mul_natLog hn

theorem exists_lang (g : ∀ n, Str n → F2) : ∃ L : Lang, (fun n => onBits (atLength L n)) = g := by
  refine ⟨.ofFamily fun n => onBool (g n), funext fun n => ?_⟩
  have same (x : Fin n → Bool) : onBool (g (List.ofFn x).length) (List.ofFn x).get = onBool (g n) x :=
    congrArg (fun p => onBool (g p.1) p.2) (List.equivSigmaTuple.apply_symm_apply ⟨n, x⟩)
  rw [← onBits_onBool (g n)]
  exact congrArg onBits (funext fun x => by simp [atLength, Lang.ofFamily, same])

theorem separation_iff (he : 1 < e) : Separation ↔ ¬Collapses e := by
  refine not_congr ⟨fun equal => ?_, fun collapse => ?_⟩
  · obtain ⟨g, mem, deepest⟩ := exists_deepest (2 : ℕ)
    obtain ⟨L, rfl⟩ := exists_lang g
    have : L ∈ NC 1 := equal ▸ Set.mem_iUnion.2 ⟨2, mem_NC_iff.2 mem⟩
    exact (deepest (by simpa using mem_NC_iff.1 this)).all (by norm_num) e
  · refine (Set.iUnion_subset fun k L hL => mem_NC_iff.2 ?_).antisymm (Set.subset_iUnion _ 1)
    have deeper : L ∈ NC (k + 1) := hL.imp fun C h => by
      filter_upwards [h, eventually_ge_atTop 2] with n h hn
      exact h.mono le_rfl (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (Nat.log2_eq_log_two ▸ Nat.log_pos one_lt_two hn) k.le_succ))
    simpa using (collapse.all he _).subset (by simp) (mem_NC_iff.1 deeper)

theorem just_too_deep : JustTooDeep := fun _ he => (separation_iff he).trans (collapses_iff_subset he.le).not

end LogDepthKeys
