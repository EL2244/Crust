import Vrf.Symmetric.Rows.Witness.Served
import Vrf.Symmetric.Rows.Proof.QuantumSum
/-! # The same schemes with digests, and the counts of the reductions at the AES-sum VRF -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
variable {G Z : Type} {RG : G → Type} {V : Z → Type}
/-- The sizes of lean.py, with a key of 256 bits for the coins. -/
@[reducible] def keyedSizes (b d : ℕ) : Sizes :=
  { Salt := Cipher.Dg, Sent := Unit, D := Cipher.Dg, Key := Cipher.Dg, counters := 2 ^ 32, num := 2 ^ (b - 64) / d, den := 2 ^ 64,
    covers := false, binds := false }
theorem keyed_runs {Γ τ b c d} (v : Even Γ τ b) (s : (Γ.τ, b, c) ∈ Count.sets) (hd : 2 ≤ d) (am : Ample b d) {St : Type} :
    Runs Γ d c b (keyedSizes b d) ∧ (Salting.hashed : Salting St Unit Cipher.Dg).Room (2 ^ 256) ∧
      card (keyedSizes b d).D * stuck Γ (keyedSizes b d) ≤ 1 / 2 ^ 444 :=
  have p := priced v s hd
  ⟨⟨s, p.depth, p.lead, p.exact, p.field, p.digest.ge, hd, p.ground⟩, show (2 ^ 256 : ℝ) ≤ card Cipher.Dg by rw [card_dg]; exact_mod_cast le_rfl,
    le_of_eq_of_le (congrArg (· * _) (show (card Cipher.Dg : ℝ) = 2 ^ 256 by rw [card_dg]; norm_cast)) (times_le (invalid_small am p.chal))⟩
/-- **The AES-sum VRF,** with digests, a hash of the whole statement as the salt and keyed coins. -/
theorem digests_met (In : Type) (κ : Cipher.Dg) : ∀ Γ, Γ = Crt.even 9 115 → let R := Aes.aesSum In; let C := Aes.aesSumCircuit Γ.K; let z := keyedSizes 115 15
      let L := R.form Γ C 15 17 z (.keyed () κ) .hashed; let E := Nizk.rom (.random (sumLaw In)) Pt.law
      let D := R.told Γ C 15 17 z (.keyed () κ) .hashed (digests (S := L.S) L.R L.X) id rfl (0 : Blk)
      UpTo D.F D.Γ E (unif Cipher.Dg) (leanErr (nv L.S L.R)) ∧ Correct (D.scheme.hashed _) (R.outer E) (1 / 2 ^ 444) := by
  intro Γ hΓ
  have v : Even Γ 9 115 := even (by decide) hΓ
  obtain ⟨β⟩ := Witness.basis_exists Γ.K (Nat.card_eq_fintype_card.symm.trans v.field)
  obtain ⟨r, a, b⟩ := keyed_runs (c := 17) (d := 15) (St := (Aes.aesSum In).St) v (by rw [v.τ]; decide +kernel) (by omega) (by decide +kernel)
  have hE := Proof.whole_random (sumLaw In)
  have : ∀ g, Nonempty _ := fun g => ⟨(sumLaw In g).support_nonempty.some⟩
  exact ⟨((toldKept _ _ _ _ _ Γ _ 15 17 115 _ _ _ _ hE (sum_meets.exact _ β) r).2 (.inr a)).2.1, Correct.mono
    (toldCorrect _ _ _ _ _ Γ _ 15 17 _ _ _ _ (Proof.whole_tabled hE _) (sum_meets.exact _ β) sum_meets.opens v.exact).2.2 b⟩
/-- **The counts at the AES-sum VRF,** for hashes of whole statements and of names: n requests, one test for a call, and 2 n further
hashes of inputs or requests. -/
theorem sum_lifts (In : Type) (Γ : Gadget) (β : Blk ≃ₗ[F2] Γ.K) (c z) (q l h n : ℕ) : let R := Aes.aesSum In; let C := Aes.aesSumCircuit Γ.K
    let P {V : _ → Type} (B : (R.frame (Z := Pt (S := (R.lean Γ C 15 c z .fresh 0).S) C.rel (R.lean Γ C 15 c z .fresh 0).X) V).keyed.tested.Player Prop) :=
      ∀ pk, Law.Calls asks (B pk) n ∧ Counted (R.frame V).keyed.tested.mark tests 1 q l h (B pk) ∧
        Counted (R.frame V).keyed.tested.mark (hashes Sum.isRight) 1 q l (2 * n + h) (B pk)
    (∀ co sa H dg n₀ μ (A : ((R.told Γ C 15 c z co sa H dg n₀ (0 : Blk)).outputs Cipher.Dg).Player Prop),
      (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n → P ((R.told Γ C 15 c z co sa H dg n₀ (0 : Blk)).reduce μ A)) ∧
    ∀ μ (A : ((R.named Γ C 15 c z .fresh (0 : Blk)).outputs Cipher.Dg).Player Prop),
      (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n → P ((R.named Γ C 15 c z .fresh (0 : Blk)).reduce μ A) := by
  intro R C P
  have r (co) := rowsLift _ _ _ R Γ C 15 c z co (0 : Blk) Sum.isRight 0 1 (sum_meets.exact _ β) sum_meets.opens
    ⟨⟨0, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨fun co sa H dg n₀ μ A ct s pk => ?_, fun μ A ct s pk => ?_⟩
  · exact (show 0 + (1 + 1) * n + h = 2 * n + h by omega) ▸ ((r co).1 sa H dg n₀).2 _ μ A q l h n ct s pk
  · exact (show 2 * 0 + (1 + 1) * n + h = 2 * n + h by omega) ▸
      ((((r .fresh).2 trivial).2 1 fun _ _ => ⟨le_rfl, fun _ => trivial⟩).2 le_rfl μ A q l h n ct s pk)
end Vrf.Symmetric.Rows
