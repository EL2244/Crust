import Vrf.Symmetric.Keys.Proof.PlantKeyed
import Vrf.Qrom.Counted
/-! # Witnesses for commitments by an ideal primitive

Broken commitments lose the games, each game can be won at some table, and the premises of row (a) hold at 128 bits. -/
noncomputable section
namespace Vrf.Symmetric.Keys.Witness
open Classical Common Vrf.Core Qrom Equiv
open Vrf.Math (F2 Bits)
variable {U Z C : Type} {V : Z → Type}

/-- A program that always names an ambiguous commitment wins for sure. -/
theorem wins_one (μ : PMF U) (t : U → Qrom.Table V) {amb : U → C → Prop} (p : Prog (Z ⊕ Empty) (Two V fun _ => Unit) C)
    (w : ∀ u, ∀ c ∈ (fixed (tabs t (fun _ _ => ()) (u, ())) p).support, amb u c) :
    wins (pair μ (.pure ())) (tabs t fun _ _ => ()) p (fun u c => amb u.1 c) = 1 := by
  rw [wins, mean_congr _ (g' := fun _ => 1) fun u _ => (mean_congr _ fun c hc => ind_pos (w u.1 c hc)).trans (mean_const _ _)]
  simp
theorem loses {μ : PMF U} {t : U → Qrom.Table V} {amb : U → C → Prop} (p : Prog (Z ⊕ Empty) (Two V fun _ => Unit) C) {h : ℕ}
    (c : Law.Calls Sum.isLeft p h) (w : ∀ u, ∀ c ∈ (fixed (tabs t (fun _ _ => ()) (u, ())) p).support, amb u c) :
    (∀ n s (ε : ℝ), (h + n : ℕ) * ε < 1 → ¬ Hard μ t (.pure ()) (fun u _ => amb u) n s ε) ∧
    ∀ H (b : ℝ → ℝ), h < H → b h < 1 → ¬ HardClassical μ t (.pure ()) (fun u _ => amb u) H b := by
  refine ⟨fun n s ε l hd => ?_, fun H b lt l hd => ?_⟩
  · have := (hd _ _ _ (fun _ _ => ()) (fun _ y => {y}) 1 (by simp)).1 p 0 0 0 h ((closed _ _ _ p _ _).1 h c)
    simp only [Finset.mem_singleton, exists_eq_left, wins_one μ t p w, work, mul_one] at this
    rw [Nat.cast_zero, mul_zero, Real.sqrt_zero, mul_zero, add_zero, Real.sq_sqrt (Nat.cast_nonneg _)] at this
    linarith
  · have := hd _ _ _ (fun _ _ => ()) (fun _ => id) p h lt c
    simp only [id, wins_one μ t p w] at this; linarith
theorem twice_all {n : ℕ} : Twice fun _ : Bits (n + 1) => True := ⟨0, 1, zero_ne_one, trivial, trivial⟩

/-! ## Broken commitments -/
/-- Two blocks under a fixed key, in place of the seed. -/
def keyless (E : Bits 128 → Perm (Bits 128)) (c : Bits 128 × Bits 128) : Prop := Twice fun _ : Bits 128 => E 0 0 = c.1 ∧ E 0 1 = c.2
theorem keyless_loses : ¬ Even (ciphers _ _) cipher (.pure ()) (fun E _ => keyless E) 3 (1 / 2 ^ 128) ∧
    ¬ HardClassical (ciphers _ _) cipher (.pure ()) (fun E _ => keyless E) (2 ^ 128 - 1)
      fun h => (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 := by
  have := loses (μ := ciphers _ _) (t := cipher) (amb := keyless) (h := 2)
    (.ask (.inl (0, true, 0)) fun y => .ask (.inl (0, true, 1)) fun y' => .ret (y, y'))
    ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ fun E c hc => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hc
      obtain ⟨k, k', ne, -⟩ := twice_all (n := 127); exact ⟨k, k', ne, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact ⟨this.1 _ _ _ (by norm_num), this.2 _ _ (by norm_num) (by norm_num)⟩
theorem mode_id (a b : Fin 2 → Bits 128) : modeKey (fun _ => 1) a b b := by
  obtain ⟨k, k', ne, -⟩ := twice_all (n := 127)
  have (k : Bits 128) (i) : (1 : Perm (Bits 128)) (k + b i) + k = b i := by
    rw [Perm.one_apply, add_right_comm, Math.bits_add_self, zero_add]
  exact ⟨k, k', ne, this k, this k'⟩
/-- The AES mode without its cipher calls. -/
theorem cipherless_loses : ¬ Even (ciphers (Bits 128) (Bits 128)) cipher (.pure ())
    (fun _ _ (y : Fin 2 → Bits 128) => modeKey (fun _ => 1) 0 0 y) 3 (1 / (2 ^ 128 - 1)) :=
  (loses (amb := fun _ y => modeKey (fun _ => 1) 0 0 y) (h := 0) (.ret 0) trivial fun _ c hc => by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hc; exact mode_id 0 0).1 _ _ _ (by norm_num)
/-- A leaf hash that drops the seed. -/
theorem seedless_loses : ¬ Even (V := fun _ => Bits 256) (unif (Bits 128 → Bits 256)) id (.pure ())
    (fun H _ (c : Bits 128) => ∃ k, k ≠ c ∧ H 0 = H 0) 2 (1 / 2 ^ 129) :=
  (loses (amb := fun (H : Bits 128 → Bits 256) c => ∃ k, k ≠ c ∧ H 0 = H 0) (h := 0) (.ret 0) trivial fun _ c _ =>
    (exists_ne c).imp fun _ h => ⟨h, rfl⟩).1 _ _ _ (by norm_num)

/-! ## Each game can be won at some table -/
theorem sum_reached {S : Type} (c : Unit → S → Bits 128) (s : S) : sumKey c (fun _ => 1) () (s, c () s, c () s + Pi.single 0 1) := by
  obtain ⟨k, k', ne, -⟩ := twice_all (n := 127); exact ⟨k, k', ne, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem calls_reached {Ω κ X : Type} [AddCommGroup X] (M : Calls Ω κ X) (w s) (inj : (M.a w s).Injective) {k : M.K} (hk : k ≠ 0) :
    ∃ E y, M.amb E w (s, y) := by
  refine ⟨Function.extend (M.a w s) (fun i => plantAt 1 (M.inp k + M.b w s i) (M.inp 0 + M.b w s i - M.out k)) 1,
    fun i => M.inp 0 + M.b w s i, inj, k, 0, hk, funext fun i => ?_, funext fun i => ?_⟩ <;> simp only [Calls.val, inj.extend_apply]
  · simp
  · rw [plantAt_other ((M.at_inj w s i).ne hk.symm) fun e => hk (M.out_inj ?_)]
    · simp
    · simpa [Calls.at', eq_comm (a := M.b w s i), sub_eq_self] using e
theorem ascon_reached (h : Ascon.State F2) : ∃ P y, asconKey P h y := by
  obtain ⟨P, y, w⟩ := calls_reached (asconCalls fun (_ _ : Unit) => h) () () (fun _ _ _ => rfl) (k := 1) one_ne_zero
  exact ⟨P, y (), (ascon_amb (fun (_ _ : Unit) => h) P () () (y ())).1 w⟩

/-! ## Row (a) at its parameters: a 128-bit seed beside 128 bits of salt, on neighbouring blocks -/
theorem leaf_bits {Ω : Type} (n : ℕ) (τ : PMF Ω) : Even (ciphers (Bits (n + 1) × Bits (n + 1)) (Bits (n + 1))) cipher τ
    (fun E _ (c : (Bits (n + 1) × {x : Bits (n + 1) // x 0 = 0}) × _ × _) =>
      Twice fun k => E (c.1.1, k) c.1.2 = c.2.1 ∧ E (c.1.1, k) (c.1.2.1 + Pi.single 0 1) = c.2.2) 3 (1 / 2 ^ (n + 1)) := by
  have h := rowA Ω (Bits (n + 1)) (Bits (n + 1)) _ (Bits (n + 1)) (Bits (n + 1) × {x : Bits (n + 1) // x 0 = 0}) τ (.refl _)
    (·.1) (·.2.1) (·.2.1 + Pi.single 0 1) 1 le_rfl
    (by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    (fun p e => by simpa using congrFun e 0) le_rfl fun _ x => (Set.ncard_le_one (Set.toFinite _)).2 fun p h p' h' => by
      have a := p.2.2; have a' := p'.2.2
      refine Prod.ext (h.1.trans h'.1.symm) ?_
      rcases h.2 with e | e <;> rcases h'.2 with e' | e'
      · exact Subtype.ext (e.trans e'.symm)
      · simpa [a, a'] using congrFun (e.trans e'.symm) 0
      · simpa [a, a'] using congrFun (e.trans e'.symm) 0
      · exact Subtype.ext (add_right_cancel (e.trans e'.symm))
  rwa [card_bits, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
def CallsClaim : Prop :=
  (¬ Even (ciphers _ _) cipher (.pure ()) (fun E _ => keyless E) 3 (1 / 2 ^ 128) ∧
    ¬ HardClassical (ciphers _ _) cipher (.pure ()) (fun E _ => keyless E) (2 ^ 128 - 1)
      fun h => (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2) ∧
  (¬ Even (ciphers (Bits 128) (Bits 128)) cipher (.pure ())
    (fun _ _ (y : Fin 2 → Bits 128) => modeKey (fun _ => 1) 0 0 y) 3 (1 / (2 ^ 128 - 1))) ∧
  (¬ Even (V := fun _ => Bits 256) (unif (Bits 128 → Bits 256)) id (.pure ())
    (fun H _ (c : Bits 128) => ∃ k, k ≠ c ∧ H 0 = H 0) 2 (1 / 2 ^ 129)) ∧
  (∀ (c : Unit → Unit → Bits 128), ∃ E pk, sumKey c E () pk) ∧ (∀ a b, ∃ E y, modeKey E a b y) ∧ (∀ h, ∃ P y, asconKey P h y) ∧
  ∀ (Ω : Type) (n : ℕ) (τ : PMF Ω), Even (ciphers (Bits (n + 1) × Bits (n + 1)) (Bits (n + 1))) cipher τ
    (fun E _ (c : (Bits (n + 1) × {x : Bits (n + 1) // x 0 = 0}) × _ × _) =>
      Twice fun k => E (c.1.1, k) c.1.2 = c.2.1 ∧ E (c.1.1, k) (c.1.2.1 + Pi.single 0 1) = c.2.2) 3 (1 / 2 ^ (n + 1))
theorem callsClaim : CallsClaim := ⟨keyless_loses, cipherless_loses, seedless_loses, fun c => ⟨_, _, sum_reached c ()⟩,
  fun a b => ⟨_, _, mode_id a b⟩, ascon_reached, fun _ => leaf_bits⟩
instance : Nonempty (Calls Unit Unit (Ascon.State F2)) := ⟨asconCalls fun (_ _ : Unit) => 0⟩
end Vrf.Symmetric.Keys.Witness
