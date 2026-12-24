import Vrf.Symmetric.Rows.Main
/-! # Binding at ideal primitives, the general quantum bounds, and the counts of a reduction -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype Aes
open Common hiding right
open Nizk (rom)
open _root_.Quantum (Tabled)

/-- The six bounds on two openings, for owners that list m keys or name one. -/
theorem binds_read (In Z : Type) (V : Z → Type) (E : Env Z V) (t : Tabled E all) :
    let sum := twoKeys (Keys.ciphers _ _) Keys.cipher (aesSum In).read (fun u => sumOpens fun k => u k) (beside (.random (sumLaw In)) E)
    let mode := twoKeys (Keys.ciphers _ _) Keys.cipher (aesMode In).read (fun u => modeOpens fun k => u k) (beside (.random (modeLaw In)) E)
    let perm := twoKeys (Keys.ciphers Unit _) (fun u => both (u ())) (Ascon128.short In).read (fun u => shortOpens (u ()))
      (beside (.random fun _ => unif _) E)
    (∀ j q d h m : ℕ, (∀ p, Counted all Sum.isRight j q d h p → Leaves (·.length ≤ m) p → sum p ≤ work (j * q) d (h + 3 * m : ℕ) / 2 ^ 128) ∧
      (∀ p, Counted all seeds j q d h p → mode (([·]) <$> p) ≤ work (j * q) d (h + 4 : ℕ) * (44 / (2 ^ 128 - 1))) ∧
      ∀ p, Counted all Sum.isRight j q d h p → Leaves (·.length ≤ m) p → perm p ≤ work (j * q) d (h + 3 * m : ℕ) / 2 ^ 190) ∧
    ∀ h : ℕ, h < 2 ^ 128 - 1 → (∀ p, Law.Calls Sum.isRight p h → sum (([·]) <$> p) ≤ (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2) ∧
      (∀ p, Law.Calls seeds p h → mode (([·]) <$> p) ≤ (22 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 + (h + 1) / 2 ^ 128) ∧
      ∀ p, Law.Calls Sum.isRight p h → perm (([·]) <$> p) ≤ (h ^ 2 / 2 + 2 ^ 128) / (2 ^ 320 - h) :=
  ⟨fun j q d h m => (Top.idealBinds.2.1 In).2 Z V E j q d h m t, fun h b => Top.idealBinds.2.2 In Z V E h t b⟩
/-- The owner of a list of claims is bounded by its own chance of two openings, and each listed key counts. -/
theorem owners_read {G Z Y W O P Out : Type} {RG : G → Type} {V : Z → Type} {T : Y → Type} {ℓ} (R : Row RG ℓ) (offset : R.Key → O)
    (wit : R.St → R.Key → W) (rel) (Γ : Nizk.System rel V P O) (E : Env G RG) (E' : Env Z V) (μ : PMF Out) (t : (y : Y) → T y) :
    let side := beside E' (.random fun _ : (R.PK × R.In) × R.Val => μ)
    let game := twoKeys (.pure ()) (fun _ => t) R.read (fun _ => R.opens) (beside E side)
    (Math.Steady (beside E side) → ∀ p,
    (R.frame V offset wit).ambiguous Γ (beside E E') ((Normal.holding (S := ((R.frame V offset wit).core Γ).toVerifier) μ id).run (computing t p)) ≤
      game (List.map (·.1) <$> p)) ∧
    ∀ l, game (pure l) = (beside E side).Pr (sample (.pure ()) >>= fun _ => anyOf l fun pk => (fun d => Keys.Twice (R.opens pk d)) <$> left (R.read pk)) :=
  ⟨fun s => (namedOwners G Z Y W O P Out RG V T ℓ R offset wit rel Γ E E' μ t s).1, fun _ => rfl⟩
section
variable {G : Type} {RG : G → Type} [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] {t : ℕ} (R : Direct RG t) (Γ : Gadget)
  (C : Circuit Γ.K R.St (128 + t)) (d c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (y₀ : R.Val) (E : Env G RG)
/-- Uniqueness on a running transcript, also with each ending that refuses Δ = 0, and the four terms of δ with those
endings and with hashes of (pk, x, y). -/
theorem quantum_read (x : R.Exact C (Size.dm d + 1)) :
    (∀ sa b o n ε, Whole E → Runs Γ d c b z → R.Binds E o n ε → let L := R.form Γ C d c z co sa
      let bound (e : Effort) (m : ℕ) := e.work ((m + 2) * nv L.S L.R) / 2 ^ 128 + e.work (n * m) * ε
      (∀ e, AnyKey ((R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀).scheme.hashed Cipher.Dg).toVerifier (R.outer (rom E Pt.law))
        ((R.frame _).truth.hashed _) (unif _) bound) ∧
      ∀ μ e, ¬ μ matches .one .. → μ.Ok (S := L.S) L.R → AnyKey ((R.ended Γ C d c z co sa μ e y₀).scheme.hashed Cipher.Dg).toVerifier
        (R.outer (rom E Pt.law)) ((R.frame _).truth.hashed _) (unif _) bound) ∧
    ∀ one ε ω η (ρ : ℝ) (ν : PMF Cipher.Dg) (q l h n : ℕ), R.Opens → Tabled E all → 0 ≤ ρ → Spread η ρ → let W := work q l h
      (∀ sa μ e, ¬ μ matches .one .. → let L := R.form Γ C d c z co sa; let D := R.ended Γ C d c z co sa μ e y₀
        μ.QHides (S := L.S) D.M (L.tells _ _) one ε → ∀ A : (D.outputs _).Player Prop, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) →
        Sends Sum.isLeft A n → (D.simulator _ ω η).delta (Normal.world (rom E Pt.law) _ ν) (fun _ => ν) A ≤
          ε D.M.stuck W n (work q l (h + n + 1)) + R.zero E + (R.frame _).keyed.telling (rom E Pt.law) ω η (D.reduce ν A) + √(W * ρ)) ∧
      ∀ k, co.Unkeyed → (∀ pk x, Law.Calls all (R.point pk x) k) → let N := R.named Γ C d c z co y₀; let L := R.lean Γ C d c z co 0
        N.scheme.hashed Cipher.Dg = R.hashed Γ C d c z co ∧ (L.QHides (digests (S := L.S) _ _) id rfl one ε →
        ∀ A : (N.outputs Cipher.Dg).Player Prop, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
        (N.simulator _ ω η).Still (fun _ => ν) (max (k + 1) 3) ∧ (N.simulator _ ω η).delta (Normal.world (rom E Pt.law) _ ν) (fun _ => ν) A ≤
          ε L.faker.stuck W n (work q l (h + n + 1)) + R.zero E + (R.frame _).keyed.telling (rom E Pt.law) ω η (N.reduce ν A) + √(W * ρ)) :=
  ⟨fun sa b o n ε w r i => ⟨fun e => Top.runningAnyKey G RG E Γ d c b z co o n ε w t R C sa e y₀ x r i,
      fun μ e u k => (Top.ended G RG t R Γ C d c z co sa μ e y₀ E u x).2.1 b o n ε k w r i⟩,
    fun one ε ω η ρ ν q l h n o a p s => ⟨fun sa μ e u k A i j =>
      ((Top.ended G RG t R Γ C d c z co sa μ e y₀ E u x).2.2 one ε ω η ρ o a p s k _ ν A q l h n i j).2,
      fun k u v => (Top.namedSecret G RG t R Γ C d c z co y₀ E one ε ω η ρ k x o a p s u v).imp_right fun f k A i j => f k ν A q l h n i j⟩⟩
end
/-- With fresh coins and digests both sets of Ascon's 128-bit form hide, at the written error. -/
theorem fresh_read (In : Type) (f : Finite (Ascon128.short In).St) : ∀ x ∈ [(12, 118), (9, 114)], ∀ Γ, Γ = Crt.even x.1 x.2 →
    let L := (Ascon128.short In).lean Γ (Ascon128.shortCircuit In Γ.K) 9 17 (nonced Cipher.Dg x.2 9) .fresh 0
    L.QHides (digests (S := L.S) _ _) id rfl true fun _ W n W' => √(W / 2 ^ 128) + 2 * √(W / 2 ^ 252) + 12 * √(W * n / 2 ^ 256) +
      (4 * W' ^ 2 + 12 * n ^ 2) / 2 ^ 256 + 2 * n ^ 2 / card Cipher.Dg + 2 * n / 2 ^ 700 + 1 / 2 ^ 128 := fun x hx Γ e =>
  Top.freshHides.1 _ _ Cipher.Dg (x.1, x.2, 17, 9) (by clear e; revert x; decide) Γ e _ _ _ f (Ascon128.short_exact In)
/-- The counts of the player in the bound for the AES-sum row. -/
theorem players_read : ∀ (In : Type) Γ c z co sa H dg n₀ one ε, let R := aesSum In; let C := aesSumCircuit (In := In) Γ.K
      Nonempty (Blk ≃ₗ[F2] Γ.K) → (R.form Γ C 15 c z co sa).QHides H dg n₀ one ε → let D := R.told Γ C 15 c z co sa H dg n₀ (0 : Blk)
      ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) (q l h n : ℕ), (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) →
      Sends Sum.isLeft A n → n ≤ 2 ^ 64 → work q l (h + 3 * n + 1) ≤ 2 ^ 128 / 16 → let S := sumSetting In
      let B : S.keyed.tested.Player Prop := fun pk => apart Pt.law (D.reduce μ A pk)
      S.Probes B q l (h + 2 * n) n ∧ (∀ pk, Counted S.keyed.tested.mark (· matches .inr (.peek _)) 1 q l h (B pk)) ∧
      Law.Calls Sum.isRight (S.prober.run B ()) (2 * n + 2) :=
  fun In Γ c z co sa H dg n₀ one ε a b Y μ A q l h n i j k w => (Top.aesSumQuantum.2 In Γ c z co sa H dg n₀ one ε a b Y μ A q l h n i j k w).2
end Vrf.Symmetric.Rows
