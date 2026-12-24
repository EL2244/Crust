import Vrf.Symmetric.Rows.Statement.EndingRows
import Vrf.Symmetric.Statement.AsconRuled
/-! # The schemes of the quantum theorems are correct and unique, and their reductions lift

The claims are on Direct.told, with any salt and coins, on a running transcript and with digests. Correctness also
holds for Direct.ended. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype AsconVrf
open Common hiding right
open Nizk (rom)
variable {G Z : Type} {RG : G → Type} {V : Z → Type}

/-- S has the verifier of the frame with the proof Γ. It is unique and unbiasable up to b and a named owner's chance of two openings,
and outright if the key binds. -/
def Kept {m : ℕ} {W P K : Type} (R : Row RG m) (E₀ : Env G RG) {G' : Type} {RG' : G' → Type} (F : Frame RG' V W K) {rel : F.St → W → Prop}
    (Γ : Nizk.System rel V P K) (S : Verifier _ (Two (Two RG' V) fun _ : (F.PK × F.In) × F.Val => Cipher.Dg)) (E : Env _ (Two RG' V))
    (b : Effort → ℕ → ℝ) : Prop :=
  S = (F.scheme Γ Cipher.Dg).toVerifier ∧ UpTo F Γ E (unif Cipher.Dg) b ∧ ∀ o n ε, R.Binds E₀ o n ε →
    AnyKey (F.scheme Γ Cipher.Dg).toVerifier (beside E (.random fun _ => unif _)) (F.truth.hashed _) (unif _) fun e k => b e k + e.work (n * k) * ε
/-- Soundness on a running transcript. -/
def runErr (nv : ℕ) (e : Effort) (m : ℕ) : ℝ := e.work ((m + 2) * nv) / 2 ^ 128
/-- **Uniqueness.** With digests, the first digest or the salt names the statement. -/
def ToldKept : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) t (R : Direct RG t) Γ C d c b z co sa y₀, Whole E →
  R.Exact C (Size.dm d + 1) → Runs Γ d c b z → let L := R.form Γ C d c z co sa
  (∀ e, let D := R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀
    Kept R.toRow E D.F D.Γ (D.scheme.hashed _).toVerifier (rom E Pt.law) (runErr (nv L.S L.R))) ∧
  (z.binds ∨ sa.Room (2 ^ 256) → let D := R.told Γ C d c z co sa (digests (S := L.S) L.R L.X) id rfl y₀
    Kept R.toRow E D.F D.Γ (D.scheme.hashed _).toVerifier (rom E Pt.law) (leanErr (nv L.S L.R)))
/-- The same with each ending that refuses Δ = 0. -/
def EndedKept : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) t (R : Direct RG t) Γ C d c b z co sa μ e y₀, Whole E →
  R.Exact C (Size.dm d + 1) → Runs Γ d c b z → let L := R.form Γ C d c z co sa; let D := R.ended Γ C d c z co sa μ e y₀
  ¬ μ matches .one .. → μ.Ok (S := L.S) L.R → Kept R.toRow E D.F D.Γ (D.scheme.hashed _).toVerifier (rom E Pt.law) (runErr (nv L.S L.R))

/-- A gap costs the work, with the prover's np calls for each request, times the chance that all counters fail. -/
def gapErr (L : LeanForm) (e : Effort) (n : ℕ) : ℝ := e.work (n * np L.S L.R L.z + 1) * stuck L.G L.z
/-- **Correctness.** With digests it also holds against any number of calls. -/
def ToldCorrect : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (E : Env G RG) t (R : Direct RG t) Γ C d c z co sa y₀,
  Quantum.Tabled E all → R.Exact C (Size.dm d + 1) → R.Opens → Γ.Exact → let L := R.form Γ C d c z co sa; let W := R.outer (rom E Pt.law)
  (∀ e, Served ((R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀).scheme.hashed _) W (gapErr L)) ∧
  let S := (R.told Γ C d c z co sa (digests (S := L.S) L.R L.X) id rfl y₀).scheme.hashed _
  Served S W (gapErr L) ∧ Correct S W (card z.D * stuck Γ z)
/-- The same with each ending that refuses Δ = 0. All counters fail with the chance that the simulator gives up. -/
def EndedCorrect : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (E : Env G RG) t (R : Direct RG t) Γ C d c z co sa μ e y₀,
  Quantum.Tabled E all → R.Exact C (Size.dm d + 1) → R.Opens → Γ.Exact → ¬ μ matches .one .. →
  let L := R.form Γ C d c z co sa; let D := R.ended Γ C d c z co sa μ e y₀
  Served (D.scheme.hashed _) (R.outer (rom E Pt.law)) fun e n => e.work (n * np L.S L.R z + 1) * D.M.stuck

/-- B makes n requests and, in q slots and l layers, one test for a call of the proof's hashes. With h' classical calls, it makes
one marked hash or request for a call. -/
def Lifted {W K : Type} (F : Frame RG V W K) (B : F.keyed.tested.Player Prop) (o : G → Bool) (q l h h' n : ℕ) : Prop := ∀ pk,
  Law.Calls asks (B pk) n ∧ Counted F.keyed.tested.mark tests 1 q l h (B pk) ∧ Counted F.keyed.tested.mark (hashes o) 1 q l h' (B pk)
/-- **The reductions of QuantumSecret and NamedSecret lift,** where reading a key costs r marked hashes and an input w. The schemes
are cases of the theorems on frames. -/
def RowsLift : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] t (R : Direct RG t) Γ C d c z co y₀ o r w,
  R.Exact C (Size.dm d + 1) → R.Opens → R.Costs o r w →
  (∀ sa H dg n₀, let D := R.told Γ C d c z co sa H dg n₀ y₀
    D.Ok ∧ ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) →
      Sends Sum.isLeft A n → Lifted D.F (D.reduce μ A) o q l h (r + (1 + w) * n + h) n) ∧
  (co.Unkeyed → let N := R.named Γ C d c z co y₀
    (R.whole Γ C d c z co y₀).Ok ∧ (∀ k, (∀ pk x, Law.Calls all (R.point pk x) k) → N.Ok Pt.law k ∧ (w ≤ 1 →
      ∀ μ (A : (N.outputs Cipher.Dg).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
        Lifted (R.frame _) (N.reduce μ A) o q l h (2 * r + (1 + w) * n + h) n)))
end Vrf.Symmetric.Rows
