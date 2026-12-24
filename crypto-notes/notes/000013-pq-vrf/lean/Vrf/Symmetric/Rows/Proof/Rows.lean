import Vrf.Symmetric.Rows.Proof.Table
import Vrf.Symmetric.Rows.Proof.Ascon
import Vrf.Symmetric.Rows.Proof.AesRows
import Vrf.Symmetric.Rows.Proof.Games
/-! # The three rows meet the premises -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding beside right
variable {A B In G : Type} {RG : G → Type} {a b n : ℕ}

/-- A finite type with at most 2^a elements. -/
def Fits (A : Type) (a : ℕ) : Prop := Finite A ∧ Nat.card A ≤ 2 ^ a
theorem Fits.prod (h : Fits A a) (h' : Fits B b) : Fits (A × B) (a + b) :=
  have := h.1; have := h'.1; ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.2 h'.2⟩
theorem Fits.pi [Fintype B] (h : Fits A a) (e : card B = b) : Fits (B → A) (a * b) :=
  have := h.1; ⟨inferInstance, by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := B), e, pow_mul]; exact Nat.pow_le_pow_left h.2 _⟩
theorem Fits.mono (h : Fits A a) (l : a ≤ b) : Fits A b := ⟨h.1, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem fits_bit : Fits F2 1 := ⟨inferInstance, by simp⟩
theorem fits_bits (n) : Fits (Bits (Fin n)) (1 * n) := fits_bit.pi (card_fin n)
theorem fits_block : Fits Ascon128.Block (1 * 64 * 5) := (fits_bit.pi (ZMod.card 64)).pi (card_fin 5)

/-- The first 128 bits of a string. -/
def head (h : 128 ≤ n) (k : Fin n → A) : Fin 128 → A := fun i => k (i.castLE h)
theorem head_zero (h : 128 ≤ n) : mean (unif (Bits (Fin n))) (fun k => ind (head h k = 0)) ≤ .ofReal (1 / 2 ^ 128) := by
  let f : Bits (Fin n) →+ Blk := ⟨⟨head h, rfl⟩, fun _ _ => rfl⟩
  have : mass (unif (Bits (Fin n))) {k | f k = 0} = 1 / 2 ^ 128 := by
    have a := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f fun y => ⟨front n y, funext fun i => dif_pos i.2⟩).toEquiv,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Blk), card_blk] at a
    have p : (0 : ℝ) < Nat.card f.ker := by exact_mod_cast Nat.card_pos
    rw [mass_unif_eq, a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (div_mul_cancel_right₀ p.ne' _).trans (one_div _).symm
  rw [← this, mass, ← mean_ind, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _))]; rfl
theorem blk_zero : mean (unif Blk) (fun k => ind (id k = 0)) ≤ .ofReal (1 / 2 ^ 128) := head_zero le_rfl

theorem small {i : Fintype A} {j : Fintype B} (h : a + 4 * Nat.card A + Nat.card B + 100 ≤ b) : a + 4 * card A + card B + 100 ≤ b := by
  rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
theorem short_meets : Meets 88 (Ascon128.short In) (fun K _ _ _ => Ascon128.shortCircuit In K) 9 :=
  ⟨fun _ _ _ _ => Ascon128.short_exact In, Ascon128.short_opens In, by omega, fun g => by
      rw [← mean_ind_true]
      simpa only [Math.fixed_map, Math.fixed_seq, Math.fixed_sample, Math.fixed_call, Math.fixed_pure, mean_map, mean_bind, mean_pure,
        mean_const] using blk_zero,
    fun _ _ _ _ => small (A := ZMod 64) (B := Bool × Bool × Fin 5 × ZMod 64) (by simp), inferInstance,
    (((fits_bits _).prod fits_block).prod (fits_block.prod (fits_block.prod fits_block))).mono (by norm_num), fun _ _ _ _ _ _ => rfl⟩
theorem sum_meets : Meets 216 (Aes.aesSum In) (fun K _ _ _ => Aes.aesSumCircuit K) 15 :=
  have b := fits_bits 128
  ⟨fun K _ _ _ => (Aes.exacts K In).1, (Aes.openings In).1, by omega, fun g => by
      rw [← mean_ind_true]
      simpa only [Math.fixed_map, Math.fixed_seq, Math.fixed_sample, Math.fixed_call, Math.fixed_pure, mean_map, mean_bind, mean_pure,
        mean_const] using blk_zero,
    fun _ _ _ _ => small (A := Fin 640) (B := Fin _) (by simp only [Nat.card_fin]; decide), inferInstance,
    ((b.prod (b.prod b)).prod (b.prod (b.prod (b.prod b)))).mono (by norm_num), fun _ _ _ _ _ _ => rfl⟩
theorem mode_meets : Meets 128 (Aes.aesMode In) (fun K _ _ _ => Aes.aesModeCircuit K) 15 :=
  have b := fits_bits 128
  ⟨fun K _ _ _ => (Aes.exacts K In).2, (Aes.openings In).2, by omega, fun g => by
      rw [← mean_ind_true]
      simpa only [Math.fixed_map, Math.fixed_seq, Math.fixed_sample, Math.fixed_call, Math.fixed_pure, mean_map, mean_bind, mean_pure,
        mean_const] using blk_zero,
    fun _ _ _ _ => small (A := Empty) (B := Fin _) (by simp only [Nat.card_fin, Nat.card_of_isEmpty]; decide), inferInstance,
    ((b.prod (b.prod b)).prod (b.prod (((b.prod b).prod (b.prod b)).prod ((fits_bits 192).prod b)))).mono (by norm_num), fun _ _ _ _ _ _ => rfl⟩

theorem bytes_blk : Nat.card Blk = 2 ^ (8 * 16) := Nat.card_eq_fintype_card.trans card_blk
theorem bytes_block : Nat.card Ascon128.Block = 2 ^ (8 * 40) := by
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod, Nat.card_fin, ← pow_mul]
theorem at_of {k d y : ℕ} {R : Direct RG (8 * k)} {C : Circuits R} (h : Meets k R C d) [∀ x, Fintype (RG x)] (ρ) {l l' ε}
    (hε : ∀ a ∈ ε, ∃ o, R.Binds (.random ρ) o 2 a) (hy : Nat.card R.Val = 2 ^ (8 * y)) (am : (∀ x ∈ l, Ample x.2.1 d) ∧ ∀ x ∈ l', Ample x.2.1 d)
    (a : ∀ x ∈ l, (x.1, x.2.1) ∈ pairs ∧ (x.1, x.2.1, x.2.2.1) ∈ Count.sets ∧ 256 ≤ 8 * x.2.2.1 * x.1 ∧
      Size.bytes x.1 x.2.1 x.2.2.1 (128 + 8 * k) d y 0 = x.2.2.2)
    (b : ∀ x ∈ l', (x.1, x.2.1) ∈ pairs ∧ (x.1, x.2.1) ∈ [(11, 115), (11, 114), (10, 114), (9, 112), (7, 110), (7, 109)] ∧
      Modest x.1 x.2.1 (8 * 17) (8 * k) d ∧
      Size.bytes x.1 x.2.1 17 (128 + 8 * k) d y 0 = x.2.2) : At R C d y ρ ε l l' :=
  ⟨fun x m => hashedAt h ρ hε hy (am.1 x m) (a x m).1 (a x m).2.1 (a x m).2.2.1 (a x m).2.2.2,
    fun x m => aesAt h ρ hε hy (am.2 x m) (b x m).1 (Aes.Main.sets _ ((by decide : ∀ s ∈ _, s ∈ _) _ (b x m).2.1)) (by norm_num) (by omega) (b x m).2.2.1 (b x m).2.2.2⟩
instance (x) : Fintype (Aes.SumHash In x) := by cases x <;> infer_instance
instance (x) : Fintype (Aes.ModeHash In x) := by cases x <;> infer_instance
theorem othersAt : OthersAt := fun _ => ⟨at_of short_meets _ nofun bytes_block (by decide +kernel) (by decide +kernel) (by decide +kernel),
  at_of sum_meets _ nofun bytes_blk (by decide +kernel) (by decide +kernel) (by decide +kernel), at_of mode_meets _ nofun bytes_blk (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
theorem quickAt : QuickAt := fun _ =>
  aesAt short_meets _ (ε := none) nofun bytes_block (by decide +kernel) (by decide) Aes.Main.quick.1 le_rfl (by omega) (by decide +kernel) (by decide +kernel)
theorem sumSecret : SumSecret := by
  intro In x Γ c b B u v h n l q R s r C L hp b₁ b₂ hc hA hB hn hq hh hl N
  have hE := Proof.whole_random (sumLaw In)
  have β : Blk ≃ₗ[F2] Γ.K := .ofFinrankEq _ _ (by
    have := Module.card_eq_pow_finrank (K := F2) (V := Γ.K)
    rw [hp.field, ZMod.card] at this
    rw [← Nat.pow_right_injective le_rfl this]; simp)
  have a := leanSecret _ _ _ R Γ C 15 c b s _ (sum_meets.exact _ β) sum_meets.opens hp hE r (0 : Blk) B u n hA hc
  have bd := (budgets _ _ _ R Sum.isRight 0 1 (0 : Blk) u n l h v
    ⟨⟨0, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩).1 Γ C 15 c s _ B hA hB
  have li := (sumListing In x _ _ _ _ _ q bd hn (by omega) hh hl).1
  have z : R.zero (.random (sumLaw In)) ≤ 1 / 2 ^ 128 := (steady_of_tabled (Proof.whole_tabled hE _)).one fun g => by
    rw [Math.fixed_pr]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (sum_meets.zero g)
  refine a.trans ?_
  have am : Ample b 15 := ⟨by omega, (show 15 * 2 ^ 9 ≤ 2 ^ 14 by decide).trans (Nat.pow_le_pow_right two_pos (by omega)), b₂⟩
  rw [add_div]
  exact add_le_add_left (add_le_add ((add_le_add li z).trans_eq (add_assoc ..)) (many_le (stuck_small _ am hp.chal rfl))) _
end Vrf.Symmetric.Rows
