import Vrf.Symmetric.Rows.Proof.Kept
import Vrf.Symmetric.Rows.Proof.Served
import Vrf.Symmetric.Rows.Proof.RowsLift
import Vrf.Symmetric.Rows.Statement.EndingRows
import Vrf.Symmetric.Rows.Witness.Sets
/-! # The schemes of the quantum theorems at the sets of the tables, and pins of their verifiers -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
variable {G Z : Type} {RG : G → Type} {V : Z → Type}
/-- The salt is the statement, coins have a key of 256 bits, and a point is a transcript in A or a digest. -/
@[reducible] def long (St A : Type) [Fintype St] [Nonempty St] [Fintype A] (b d : ℕ) : Sizes :=
  { Salt := St × Unit, Sent := Unit, D := A ⊕ Cipher.Dg, Key := Cipher.Dg, counters := 2 ^ 32, num := 2 ^ (b - 64) / d, den := 2 ^ 64,
    covers := false, binds := false }
/-- A fork costs W/2^128 beside the chance of two openings, a proof is never wrong, and a gap costs W/2^700. -/
def Works {m : ℕ} {W P K : Type} (R : Row RG m) (E₀ : Env G RG) {G' : Type} {RG' : G' → Type} (F : Frame RG' V W K) {rel : F.St → W → Prop}
    (Γ : Nizk.System rel V P K) (S : Scheme _ (Two (Two RG' V) fun _ : (F.PK × F.In) × F.Val => Cipher.Dg)) (E : Env _ (Two RG' V)) (v p : ℕ) : Prop :=
  Kept R E₀ F Γ S.toVerifier E (fun e k => e.work ((k + 2) * v) / 2 ^ 128) ∧
    Served S (beside E (.random fun _ => unif _)) fun e n => e.work (n * p + 1) / 2 ^ 700
theorem runs_long {Γ τ b c d} {St A : Type} [Fintype St] [Nonempty St] [Fintype A] (v : Even Γ τ b) (s : (Γ.τ, b, c) ∈ Count.sets) (hd : 2 ≤ d)
    (am : Ample b d) : Runs Γ d c b (long St A b d) ∧ stuck Γ (long St A b d) ≤ 1 / 2 ^ 700 :=
  have p := priced v s hd
  ⟨⟨s, p.depth, p.lead, p.exact, p.field, by rw [← card_dg]; exact card_le_of_injective Sum.inr Sum.inr_injective, hd, p.ground⟩,
    invalid_small am p.chal⟩
theorem served_le {Q : Type} {A : Q → Type} {S : Scheme Q A} {E} {L : LeanForm} (h : Served S E (gapErr L)) (s : stuck L.G L.z ≤ 1 / 2 ^ 700) :
    Served S E fun e n => e.work (n * np L.S L.R L.z + 1) / 2 ^ 700 :=
  ⟨h.errs, fun U d B e n u l => (h.gaps U d B e n u l).trans ((mul_le_mul_of_nonneg_left s (work_nonneg _)).trans_eq (mul_one_div ..))⟩
theorem script_finite {S : Shape} (R : Rel S.K S.Wit S.Pad) [Finite S.K] [Finite S.First] [Finite R.St] [Finite R.M0] [Finite R.Msg] :
    Finite (Script R (R.St × Unit)) := inferInstance
/-- At τ trees, b bits and commitments of c bytes, a row meets Runs and its scheme works. -/
def ToldAt {t : ℕ} (R : Direct RG t) (C : Circuits R) (d : ℕ) (ρ : (x : G) → PMF (RG x)) (x : ℕ × ℕ × ℕ) : Prop :=
  ∀ Γ y₀, Γ = Crt.even x.1 x.2.1 → ∃ β z r κ i e, z.counters = 2 ^ 32 ∧ Runs Γ d x.2.2 x.2.1 z ∧
    let L := R.form Γ (C Γ.K β) d x.2.2 z (.keyed r κ) (.direct i)
    let D := R.told Γ (C Γ.K β) d x.2.2 z (.keyed r κ) (.direct i) (running (S := L.S) L.R L.X e) e rfl y₀
    Works R.toRow (.random ρ) D.F D.Γ (D.scheme.hashed _) (Nizk.rom (.random ρ) Pt.law) (nv L.S L.R) (np L.S L.R z)
theorem toldAt {k d : ℕ} {R : Direct RG (8 * k)} {C : Circuits R} (h : Meets k R C d) (ρ) [Finite R.In] [Nonempty R.St] {l : List (ℕ × ℕ × ℕ)}
    (p : ∀ x ∈ l, (x.1, x.2.1) ∈ pairs ∧ x ∈ Count.sets ∧ Ample x.2.1 d) : ∀ x ∈ l, ToldAt R C d ρ x := by
  rintro ⟨τ, b, c⟩ hx Γ y₀ hΓ
  obtain ⟨p, s, am⟩ := p _ hx
  have v : Even Γ τ b := even p hΓ
  clear hΓ hx
  obtain rfl := v.τ
  obtain ⟨β⟩ := Witness.basis_exists Γ.K (Nat.card_eq_fintype_card.symm.trans v.field)
  have := h.finite.1
  have : Finite R.St := Finite.of_injective (fun s : R.St => (s.x, s.pk, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : ∀ g, Nonempty (RG g) := fun g => ⟨(ρ g).support_nonempty.some⟩
  let S := Γ.lean (Fin 128) (Fin (8 * k)) Empty (Bits (Fin (8 * c))) (Size.dm d) 4
  have : Finite S.K := Finite.of_fintype Γ.K
  have : Finite S.First := inferInstance
  have : Finite (Script (S := S) (C Γ.K β).rel (R.St × Unit)) := @script_finite S (C Γ.K β).rel _ _ ‹_› (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit))
  let _ := Fintype.ofFinite R.St
  let _ := Fintype.ofFinite (Script (S := S) (C Γ.K β).rel (R.St × Unit))
  obtain ⟨r, st⟩ := runs_long (St := R.St) (A := Script (S := S) (C Γ.K β).rel (R.St × Unit)) v s h.degree.1 am
  have hE := Proof.whole_random ρ
  exact ⟨β, long R.St (Script (S := S) (C Γ.K β).rel (R.St × Unit)) b d, (), 0, .refl _, .inl, rfl, r, (toldKept _ _ _ _ R Γ _ d c b _ _ _ y₀ hE (h.exact _ β) r).1 _,
    served_le ((toldCorrect _ _ _ _ R Γ _ d c _ _ _ y₀ (Proof.whole_tabled hE _) (h.exact _ β) h.opens v.exact).1 _) st⟩
abbrev In256 := Bits (Fin 256)
/-- **The three rows,** at each set of the table for hashed trees. -/
theorem told_met :
    (∀ x ∈ [(12, 118, 17), (9, 114, 17)], ToldAt (Ascon128.short In256) (fun K _ _ _ => Ascon128.shortCircuit _ K) 9 (fun _ => unif _) x) ∧
    (∀ x ∈ [(17, 121, 18), (9, 115, 17)], ToldAt (Aes.aesSum In256) (fun K _ _ _ => Aes.aesSumCircuit K) 15 (sumLaw _) x) ∧
    ∀ x ∈ [(14, 120, 17), (9, 115, 17)], ToldAt (Aes.aesMode In256) (fun K _ _ _ => Aes.aesModeCircuit K) 15 (modeLaw _) x := by
  have : Nonempty (Ascon128.short In256).St := ⟨⟨0, 0, 0, 0, 0, ()⟩⟩
  have : Nonempty (Aes.aesSum In256).St := ⟨⟨0, 0, 0, 0, 0, ()⟩⟩
  have : Nonempty (Aes.aesMode In256).St := ⟨⟨0, 0, 0, 0, 0, ()⟩⟩
  exact ⟨toldAt short_meets _ (by decide +kernel),
    toldAt sum_meets _ (by decide +kernel), toldAt mode_meets _ (by decide +kernel)⟩
/-- Read the statement of (pk, x, y), check the proof on it, and give y if it passes. -/
def check {W K P : Type} (F : Frame RG V W K) (v : F.St → P → Prog Z V Bool) (pk : F.PK) (x : F.In) (p : F.Val × P) :
    Nizk.World RG V (Option F.Val) := do
  let s ← F.stmt pk x p.1; let ok ← Nizk.own (v s p.2); pure (if ok then some p.1 else none)
/-- **The verifiers** check by the verifier of the slim proof. -/
theorem verifier_pins :
    ∀ t (R : Direct RG t) Γ C d c z co sa y₀,
      (∀ H dg n₀, (R.told Γ C d c z co sa H dg n₀ y₀).scheme.verify = check (R.frame _) (leanOps Γ z H sa co).verify) ∧
      ∀ μ e, (R.ended Γ C d c z co sa μ e y₀).scheme.verify = check (R.frame _) ((R.form Γ C d c z co sa).runsAt μ e).verify := by
  refine fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ => ?_, fun _ _ => ?_⟩ <;>
    exact funext₃ fun _ _ _ => bind_congr fun _ => congrArg (Nizk.own · >>= _) (if_pos trivial)
end Vrf.Symmetric.Rows
