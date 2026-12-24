import BlockCiphers.SchemeSecurity.PadsAndRows.GeneratorAtPrescribedCut
import BlockCiphers.SchemeSecurity.PadsAndRows.KeyAndLabelStatements
import ThreeXors.IndependentFactors.Rows.PadsAndRows
import ThreeXors.IndependentFactors.ShallowCircuit.PrescribedCircuitShape

/-! Assume `KeyStatement`, `LabelStatement`, a subexponentially secure pseudorandom function in NC¹, and hardness of
the hint problem at an exponent γ > 1. Then for β < γ, suitable trees have pads, pseudorandom rows and a quadratic
generator at a prescribed cut (`cutLaw`), all secure at size 2^(n^β) for large n (`exists_plan_laws`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys

/-- A planted problem is padded with extra hidden bits that stay unused. -/
private theorem exists_padded_progs {r v v' l B : ℕ} {φ : V r × V v → Fin v → V l} (v₀ : Fin v) (le : v ≤ v')
    (pos : 0 < B) (progs : HasProgs φ B) : ∃ (φ' : V r × V v' → Fin v' → V l) (v₀' : Fin v'), HasProgs φ' B ∧
      ∀ Z η, Solved φ' v₀' Z η → Solved φ v₀ Z η := by
  have inj := Fin.castLE_injective le
  refine ⟨fun p => Function.extend (Fin.castLE le) (φ (p.1, fun i => p.2 (i.castLE le))) fun _ => 0, v₀.castLE le,
    .pi fun i => ?_, fun Z η => .of_extend (r := id) .id inj 0 fun ρ c => by simp only [inj.extend_apply, id]⟩
  by_cases hi : ∃ a, Fin.castLE le a = i
  · obtain ⟨a, rfl⟩ := hi
    simp only [inj.extend_apply]
    exact HasProgs.comp_affine (g := (φ · a)) (fun j => progs ⟨a, j⟩) (IsProj.isAffine (by fun_prop))
  · simp only [Function.extend_apply' _ _ _ hi]
    exact (IsAffine.const _).hasProgs.mono pos

theorem exists_plan_laws (keys : KeyStatement) (labels : LabelStatement) {F : Notions.Family} {β γ : ℝ}
    (shallow : InNC1 F) (secure : SubexponentiallySecure F) (hints : HintsHard γ) (one : 1 < γ) (lt : β < γ) :
    ∃ e a : ℕ, ∀ p : Keys.Plan, a ≤ p.a → 0 < p.k → ∀ᶠ n in atTop,
      ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n),
        PadsAndRows (p.system label col) (p.Index n) (Fin (2 ^ p.u n)) (Fin (2 ^ (8 * p.u n))) (n ^ e)
          (4 * (p.k * p.u n)) (level β n) (1 / level β n) ∧
        ∀ {Src : Type}
          (Φ : Quad.Frame (p.shape n).Node (p.Index n) (Fin (2 ^ p.u n)) (Fin (2 ^ (8 * p.u n))) C (2 * p.ka + 1))
          (Sr : Sources C (2 * p.ka + 1) Src), Φ.len ≤ p.k → Fintype.card C.Chunk ≤ 2 ^ p.u n →
          (Sr.cutLaw Φ (n ^ e) (p.levels label col) rfl).Holds (level β n) (1 / level β n) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨β', above, below⟩ := exists_between (max_lt lt one)
  obtain ⟨more, one'⟩ := max_lt_iff.1 above
  obtain ⟨y, y_gt, y_lt⟩ := exists_between ((div_lt_one (one_pos.trans one)).2 below)
  have y_pos : 0 < y := lt_trans (div_pos (by linarith) (by linarith)) y_gt
  obtain ⟨j, hj⟩ := exists_nat_gt β'
  obtain ⟨a₀, keys⟩ := keys F shallow secure j
  obtain ⟨a₁, labels⟩ := labels F β' γ y shallow secure hints one y_pos ((div_lt_iff₀' (one_pos.trans one)).1 y_gt)
  obtain ⟨e, two, e₀, e₁⟩ : ∃ e, 2 ≤ e ∧ a₀ ≤ e ∧ a₁ ≤ e := ⟨a₀ + a₁ + 2, by omega⟩
  obtain ⟨_, keys⟩ := keys e
  obtain ⟨A, labels⟩ := labels e
  obtain ⟨b₀, pads⟩ := exists_plan_holds shallow two
  obtain ⟨b₁, K₁, rows⟩ := exists_plan_rows shallow two A
  obtain ⟨b₂, K₂, cut⟩ := exists_plan_cutLaw shallow two A
  refine ⟨e, b₀ + b₁ + b₂, fun p ha hk => ?_⟩
  have hu := p.lowExp_u
  have gates := upExp_floor_rpow y_pos.le
  filter_upwards [keys, labels, pads p (by omega) hk, rows p (by omega) hk, cut p (by omega), p.eventually_fits,
    eventually_pow_mul_le_level one' more 1 (K₁ + K₂ + 3), eventually_gt_atTop 0,
    show ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ y⌋₊ ≤ p.u n by growth] with n keys labels pads rows cut fits room pos few
  have up {i : ℕ} (h : i ≤ e) : n ^ i ≤ n ^ e := Nat.pow_le_pow_right pos h
  obtain ⟨r, v, φ, v₀, size, progs, hard⟩ := labels _ (up e₁) le_rfl
  have short := fits.short
  have : p.u n ≤ p.k * p.u n := Nat.le_mul_of_pos_left _ hk
  replace size := size.trans (pow few)
  obtain ⟨φ, v₀, progs, reduce⟩ := exists_padded_progs (v' := 2 ^ p.u n) v₀ (le_trans (by omega) size)
    (Nat.pow_pos pos) progs
  replace hard := mt (reduce _ _) hard
  have prf := (keys _ (up e₀) le_rfl).2.1.mono (level_le_two_pow hj.le pos).1 (level_le_two_pow hj.le pos).2
  have hR : len (V r) ≤ 2 ^ n := by simpa using le_trans (by omega) (size.trans (pow (show _ ≤ n by omega)))
  have hV := (Fintype.card_fin (2 ^ p.u n)).le
  rw [pow_one] at room
  have S_pos := level_pos β n
  have big {K : ℕ} (h : K ≤ K₁ + K₂ + 1) : 4 * (level β n * 2 ^ (K * n)) ≤ level β' n := by
    refine le_trans ?_ room
    have : 4 * 2 ^ (K * n) ≤ 2 ^ ((K₁ + K₂ + 3) * n) := (pow_add 2 2 _).ge.trans (pow (by nlinarith))
    calc _ = level β n * (4 * 2 ^ (K * n)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) this
  have hs {K : ℕ} (h : K ≤ K₁ + K₂ + 1) : 3 * level β n + 2 ^ (K * n) ≤ level β' n := by
    have := Nat.two_pow_pos (K * n)
    nlinarith [big h]
  have loss {K i : ℕ} (h : K ≤ K₁ + K₂ + 1) (hi : i ≤ K * n) : (2 : ℝ) ^ i * (1 / level β' n) ≤ 1 / level β n := by
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (level_pos ..)) (Nat.cast_pos.2 S_pos), one_mul]
    have : 2 ^ i * level β n ≤ level β' n := ((mul_comm ..).trans_le (Nat.mul_le_mul_left _ (pow hi))).trans
      (le_trans (by omega) (big h))
    exact_mod_cast this
  have level_le : level β n ≤ level β' n :=
    le_trans (by omega) ((Nat.le_add_right (3 * level β n) _).trans (hs (K := 0) (by omega)))
  refine fun {_} label col => ⟨⟨fun d hd => ⟨_, (pads label col d hd _ _ prf).mono le_rfl
    level_le (loss (K := 1) (by omega) (by omega))⟩, fun d hd D Sg S hD => ?_⟩, fun Φ Sr hlen chunk so name S => ?_⟩
  · exact (rows label col d hd φ v₀ hR hV (by simpa using pow (by omega)) (by simpa using pow (by omega)) progs prf hard
      (hs (by omega)) D Sg S hD).mono le_rfl (loss (by omega) le_rfl)
  · exact Indist.mono (cut label col Φ Sr φ v₀ hlen chunk hR hV (by simp) progs prf hard (hs (by omega)) so name S)
      le_rfl (loss (by omega) le_rfl)

end Pke.IndependentFactors
