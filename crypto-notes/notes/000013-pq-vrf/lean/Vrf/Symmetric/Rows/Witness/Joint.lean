import Vrf.Symmetric.Rows.Witness.Met
import Vrf.Symmetric.Rows.Witness.EndingRows
import Vrf.Symmetric.Quantum.Witness.Met
/-! # The premises of the quantum theorems hold together, at the page's sets and with inputs of 256 bits -/
noncomputable section
namespace Vrf.Symmetric.Rows.Met
open Classical Vrf.Core Vole Fintype Qrom
open Common hiding beside right
open Sharp.Witness (In)
open Quantum.Witness (thenAsk thenAsk_counted thenAsk_calls Small salted_le square_le stuck_nonneg card_bits)
/-- Salts and digests of 256 bits, 256 fresh bits for each proof, and labels that cover the commitments. -/
abbrev freshSizes (b d : ℕ) : Sizes :=
  { Salt := Bits (Fin 256), Sent := Bits (Fin 256), D := Bits (Fin 256), Key := Unit, counters := 2 ^ 32, num := 2 ^ (b - 64) / d, den := 2 ^ 64,
    covers := true, binds := false }
theorem fresh_hides (F : LeanForm) {τ b d} (v : Even F.G τ b) (t9 : 9 ≤ τ) (am : Ample b d) (s : (F.G.τ, b, 17) ∈ Count.sets) (f : F.Fine)
    (hH : card F.Head = 128) (hC : card F.Com = 2 ^ 136) (hz : F.z = freshSizes b d) (sa : F.sa = .hashed) (co : F.co = .fresh) (mo : F.R.more = 0) :
    ∃ ε, F.QHides (digests (S := F.S) F.R F.X) id rfl true ε ∧ Small (ε F.faker.stuck) := by
  have cs : card F.z.Salt = 2 ^ 256 := by rw [hz]; exact Real.card_bits 256
  have cd : card F.z.D = 2 ^ 256 := by rw [hz]; exact Real.card_bits 256
  have ct : card F.z.Sent = 2 ^ 256 := by rw [hz]; exact Real.card_bits 256
  have z := leanSizes F hH (v.τ ▸ t9) (by
    have := v.bits; rw [Nat.card_eq_fintype_card, card_sigma] at this
    simp only [card_fin] at this; exact this.trans_le (by have := v.range; omega)) cs
  have st : F.faker.stuck ≤ 1 / 2 ^ 700 := by
    have : F.faker.stuck = (1 - valid F.G F.z fun _ => True) ^ F.z.counters := hashedStuck ..
    rw [this, hz]; exact invalid_small am (Nat.card_eq_fintype_card.trans (card_chal (sets_pos _ s) v.lead v.depth))
  refine ⟨_, (leanSalted F 128 f (by rw [hz]) (by rw [hH, hC]; norm_num)).2, fun W n W' a b c d e g => ?_⟩
  simp only [hH, mo, zero_add]
  refine (salted_le (by rw [cd]; norm_num) z.1 z.2 (by rw [co]; show (0 : ℝ) ≤ _; positivity) (stuck_nonneg _)
    (st.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))) a b c d ?_).trans (by norm_num)
  rw [co, sa]
  show _ / (card F.z.Sent : ℝ) + _ / (card F.z.Salt : ℝ) ≤ _
  have := square_le e g
  have f : n ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ c d 2
  rw [cs, ct]; norm_num at this f ⊢; linarith
theorem spread_blk : Spread (unif Blk) (1 / 2 ^ 128) := fun a => by simp [unif, PMF.uniformOfFintype_apply, ZMod.card]; norm_num

/-- The AES-sum row at 115 bits and 17 bytes with digests and fresh coins, for hashes of the whole statement and of (pk, x, y). The players make one
quantum query on two hashes of the proof and ask for a proof. -/
def Committed (Γ : Gadget) : Prop := let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let z := freshSizes 115 15
  let L := R.form Γ C 15 17 z .fresh .hashed; let H := digests (S := L.S) L.R L.X
  R.Exact C (Size.dm 15 + 1) ∧ R.Opens ∧ Quantum.Tabled (Env.random (sumLaw In)) all ∧ Spread (unif Blk) (1 / 2 ^ 128) ∧
  Nonempty (Blk ≃ₗ[F2] Γ.K) ∧ L.co.Unkeyed ∧ (∀ pk x, Law.Calls all (R.point pk x) 1) ∧ (∃ ε, L.QHides H id rfl true ε ∧ Small (ε L.faker.stuck)) ∧
  (let A : ((R.told Γ C 15 17 z .fresh .hashed H id rfl (0 : Blk)).outputs Cipher.Dg).Player Prop := fun _ =>
      thenAsk (fun i => .inl (.inl (.inr (.salt ⟨0, 0, 0, 0, 0, ()⟩ (if i = 0 then 0 else 1 : In))))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())));
    (∀ k, Counted Sum.isLeft Sum.isLeft 1 1 1 0 (A k)) ∧ Sends Sum.isLeft A 1) ∧
  let A : ((R.named Γ C 15 17 z .fresh (0 : Blk)).outputs Cipher.Dg).Player Prop := fun _ =>
    thenAsk (fun i => .inl (.inl (.inr (.salt ⟨0, 0, 0, 0, 0, ()⟩ (if i = 0 then 0 else 1 : In))))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())));
  (∀ k, Counted Sum.isLeft Sum.isLeft 1 1 1 0 (A k)) ∧ Sends Sum.isLeft A 1
theorem committed_of {Γ} (β : Blk ≃ₗ[F2] Γ.K) (v : Even Γ 9 115) : Committed Γ := by
  unfold Committed; intro R C z L H
  have x : R.Exact C (Size.dm 15 + 1) := sum_meets.exact _ β
  have fs : Finite R.St := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have fin : Finite (Pt (S := L.S) L.R L.X) := @Normal.Trees.Witness.finite_pt L.S L.R L.X fs (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) inferInstance inferInstance
  exact ⟨x, sum_meets.opens, Proof.whole_tabled (Proof.whole_random _) _, spread_blk, ⟨β⟩, trivial, fun _ _ => ⟨le_rfl, fun _ => trivial⟩,
    fresh_hides L v le_rfl (by decide +kernel) (v.τ ▸ (by decide +kernel : (9, 115, 17) ∈ Count.sets) : (Γ.τ, 115, 17) ∈ _) ⟨v.exact, Circuit.graded _ x.graded, fin, trivial⟩
      (card_fin _) (Real.card_bits _) rfl rfl rfl rfl,
    ⟨fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩,
    fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩
theorem committed : Committed (Crt.even 9 115) := committed_of (basis 9 115) (even (by decide) rfl)
/-- An owner of an AES-sum key with one quantum query on two hashes of inputs and one classical call has the effort (1, 1, 1). -/
theorem effort : (Effort.quantum 1 1 1).Fits all (thenAsk (R := Aes.SumHash In)
    (fun i => .inr (0, if i = 0 then 0 else 1)) (fun _ h => h.1 0) (.inl 0)) :=
  ((Ideal.Witness.sums_holds ..).1 fun _ => rfl).bind (n := 1) fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
/-- The work of these players, with the calls of the reductions. -/
theorem works : Core.work (1 : ℕ) (1 : ℕ) ((0 : ℕ) + 3 * (1 : ℕ) + 1) ≤ 2 ^ 100 ∧ Core.work (1 : ℕ) (1 : ℕ) ((0 : ℕ) + 2 * (1 : ℕ) + 1) ≤ 2 ^ 100 := by
  have : √(4 : ℝ) = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have a : Core.work (1 : ℕ) (1 : ℕ) 4 ≤ 2 ^ 100 := by norm_num [Core.work, this]
  refine ⟨a.trans' (by norm_num), a.trans' ?_⟩
  unfold Core.work; push_cast; gcongr <;> norm_num
end Vrf.Symmetric.Rows.Met
