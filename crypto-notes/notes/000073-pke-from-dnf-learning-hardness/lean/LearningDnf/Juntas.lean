import LearningDnf.Encryption.FewLookups
import LearningDnf.Juntas.AllSettings
import LearningDnf.Labels.Defs

/-! # The scheme for juntas (Section 11.3)

The labels of a hard junta are a lookup generator as they stand, with K + 1 lookups in a product. For points of 2^z bits
it is secure at the level K^δ z, and it fits into a setting of the scheme whose constant U is a small power of K. The
scheme needs about the level U² z, so the gap between running it and breaking it widens with K. In the end we combine
the schemes for all settings. -/

noncomputable section
namespace LearningDnf
open Pke Filter Finset Juntas
open Generic (Large Hypothesis HintIsHard E U)

/-- **For a junta the OR is an XOR to begin with.** There is one product for each row e of the truth table. Its factors
check that the point has the bits e at the secret positions, and one more factor looks up the value of that row. -/
theorem generator_of_junta {K z L : ℕ} (d : HardLabels (IsJunta K (2 ^ z)) L) (short : K < z) :
    HasLookupGenerator L (K + 1) z L := by
  have describe (ω) : ∃ (P : V K → F2) (position : Fin K → Fin (2 ^ z)), ∀ x, d.f ω x = P fun k => x (position k) := d.mem ω
  choose P position junta using describe
  obtain ⟨store⟩ : Nonempty (F2 ↪ Fin (2 ^ z)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_self_pow (n := z) (by omega) 2)
  obtain ⟨read, read_store⟩ := store.injective.hasLeftInverse
  let pointer (ω : d.Ω) (e : V K) (k : Option (Fin K)) : Fin (2 ^ z) := k.elim (store (P ω e)) (position ω)
  let table (x : V (2 ^ z)) (e : V K) (k : Option (Fin K)) (p : Fin (2 ^ z)) : F2 := k.elim (read p) fun k => x p + e k + 1
  have output (ω x) : ∑ e, ∏ k, table x e k (pointer ω e k) = d.f ω x := by
    simp only [table, pointer, Fintype.prod_option, Option.elim_none, Option.elim_some, read_store _, junta,
      F2.prod_add_add_one fun k => x (position ω k)]
    simp
  have local_table : IsShift fun (X : V L → V (2 ^ z)) a => table (X a) :=
    .pi fun a => .pi fun e => .pi fun k => .pi fun p => by
      cases k <;> simp only [table, Option.elim_none, Option.elim_some] <;> fun_prop
  have random := Indist.map_shift (d.random (V L) (by simp)) ((local_table.comp IsShift.id.fst).prodMk IsShift.id.snd)
  let G : LookupGenerator (V L) (V K) (Option (Fin K)) (Fin (2 ^ z)) L :=
    { Ω := .of (d.Ω × (V L → d.Ξ))
      pointer := fun ω => pointer ω.1
      table := fun ω a => table (d.point ω.1 (ω.2 a))
      random := by simp only [output]; exact random }
  exact G.resize le_rfl (by simpa using Nat.pow_le_pow_right two_pos short.le) (by simp) (by simp) le_rfl

/-- For a hard K take the last setting s with U³ ≤ K^δ. Then K is still only a fixed power of U. -/
theorem exists_setting_for_juntas {δ : ℝ} (pos : 0 < δ) (κ : ℕ) : ∃ (x : ℕ) (s : ℕ → ℕ), 0 < x ∧ Tendsto s atTop atTop ∧
    ∀ᶠ K : ℕ in atTop, U κ (4 * s K) ^ 3 ≤ ⌊(K : ℝ) ^ δ⌋₊ ∧ K + 1 ≤ 2 ^ (x * (E κ * (4 * s K) + 3)) := by
  obtain ⟨w, w_gt⟩ := exists_nat_gt (1 / δ)
  have step_pos : 0 < 4 * 3 * E κ := by have := six_le_E κ; omega
  have hardness := lowExp_floor_rpow pos.le
  have grows : Tendsto (fun K : ℕ => ⌊(K : ℝ) ^ δ⌋₊.log2 / (4 * 3 * E κ)) atTop atTop :=
    ((LowExp.id.div_const one_pos step_pos).tendsto one_pos).comp (tendsto_log2.comp (hardness.tendsto pos))
  refine ⟨6 * w + 1, _, by omega, grows, ?_⟩
  filter_upwards [grows.eventually (eventually_gt_atTop 0), hardness.eventually_pos,
    UpExp.id.eventually_lt (hardness.pow w) ((div_lt_iff₀ pos).1 w_gt)] with K s_pos A_pos K_lt
  generalize ⌊(K : ℝ) ^ δ⌋₊ = A at *
  constructor
  · rw [U_pow, ← Nat.le_log2 A_pos.ne']
    exact Nat.div_mul_le_self ..
  · have next := Nat.lt_mul_div_succ A.log2 step_pos
    generalize A.log2 / (4 * 3 * E κ) = s at *
    have log_le : A.log2 + 1 ≤ 6 * (E κ * (4 * s)) := by nlinarith
    refine (Nat.succ_le_of_lt K_lt).trans ((Nat.pow_le_pow_left Nat.lt_log2_self.le w).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right w log_le).trans (by nlinarith))

/-- Against attackers of any polynomial size, infinitely many settings satisfy the hypothesis of the scheme. -/
theorem hypothesis_of_hard_juntas {δ : ℝ} {κ c₀ : ℕ} (large : Large κ c₀) (pos : 0 < δ) (h : HardJuntas δ)
    (hints : ∀ q, ∀ᶠ u in atTop, HintIsHard u (q * u)) (q : ℕ) :
    ∃ᶠ s in atTop, ∀ᶠ z in atTop, Hypothesis κ (2 ^ s) (4 * s) z (q * (U κ (4 * s) ^ 2 * z)) := by
  obtain ⟨x, setting, x_pos, grows, suits⟩ := exists_setting_for_juntas pos κ
  obtain ⟨c, hypothesis⟩ := hypothesis_of_few_lookups_of_le large x_pos
  obtain ⟨j₀, hypothesis⟩ := eventually_atTop.1 hypothesis
  have deep : ∀ᶠ s : ℕ in atTop, x * (E κ * (4 * s) + 3) + 4 ≤ 2 ^ s := by growth
  refine frequently_atTop.2 fun s₀ => ?_
  obtain ⟨K, juntas, ⟨U_le, K_le⟩, depth, s_ge⟩ :=
    (Frequently.and_eventually h (suits.and (grows.eventually (deep.and (eventually_gt_atTop (s₀ + j₀ + q)))))).exists
  generalize setting K = s at *
  generalize ⌊(K : ℝ) ^ δ⌋₊ = A at *
  obtain ⟨u₀, hints⟩ := eventually_atTop.1 (hints A)
  refine ⟨s, by omega, ?_⟩
  filter_upwards [juntas, eventually_gt_atTop (K + u₀), eventually_ge_atTop (2 ^ (c * (4 * s)))] with z labels z_gt long
  have ω_le : 2 ^ (4 * s) ≤ U κ (4 * s) := Nat.le_self_pow (by have := six_le_E κ; omega) _
  have q_lt : q + 1 ≤ U κ (4 * s) := by have := (4 * s).lt_two_pow_self; omega
  have level : q * (U κ (4 * s) ^ 2 * z) + 2 ^ (4 * s) * (U κ (4 * s) * z) ≤ A * z :=
    calc _ ≤ q * (U κ (4 * s) ^ 2 * z) + U κ (4 * s) * (U κ (4 * s) * z) := by gcongr
      _ = (q + 1) * (U κ (4 * s) ^ 2 * z) := by ring
      _ ≤ U κ (4 * s) * (U κ (4 * s) ^ 2 * z) := by gcongr
      _ = U κ (4 * s) ^ 3 * z := by ring
      _ ≤ A * z := by gcongr
  have hard (k : ℕ) : HintIsHard ((k + 1) * z) (A * z) :=
    have le : z ≤ (k + 1) * z := Nat.le_mul_of_pos_left z k.succ_pos
    Encryption.hintIsHard_of_le (hints _ (by omega)) (Nat.mul_le_mul_left A le)
  exact hypothesis (4 * s) (by omega) _ z (K + 1) _ depth long K_le
    ((generator_of_junta labels.some (by omega)).mono K.succ_pos (by omega) le_rfl le_rfl level)
    (Encryption.hintIsHard_of_le (hard 1) level) (Encryption.hintIsHard_of_le (hard _) (by omega))

/-- **Hard juntas and a hard hint problem give encryption.** -/
theorem encryption_of_hard_juntas {δ : ℝ} (pos : 0 < δ) (h : HardJuntas δ)
    (hints : ∀ q, ∀ᶠ u in atTop, HintIsHard u (q * u)) : PassiveSchemeExists :=
  let ⟨_, _, large, _⟩ := GeneralProof.eng
  passive_encryption_of_settings (hypothesis_of_hard_juntas large pos h hints)

end LearningDnf
