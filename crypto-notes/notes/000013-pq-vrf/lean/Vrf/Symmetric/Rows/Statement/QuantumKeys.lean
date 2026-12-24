import Vrf.Symmetric.Rows.Statement.Quantum
import Vrf.Qrom.Statement.Played
import Vrf.Symmetric.Statement.NamedQuantum
/-! # The schemes of the quantum theorems: uniqueness and names -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype AsconVrf
open Common hiding right
open Nizk (rom)

/-- As Priced, for a transcript that runs. The points of its hashes are longer than a digest. -/
structure Runs (Γ : Gadget) (d c b : ℕ) (s : Sizes) : Prop where
  (set : (Γ.τ, b, c) ∈ Count.sets) (depth : ∀ i, Γ.n i + 1 = Count.depth Γ.τ b i) (lead : ∀ i, Γ.lead i) (exact : Γ.Exact)
  (field : card Γ.K = 2 ^ 128) (points : 2 ^ 256 ≤ card s.D) (degree : 2 ≤ d) (ground : d * s.num * 2 ^ 128 ≤ s.den * 2 ^ b)
/-- **Uniqueness and unbiasability under any key,** with a running transcript, any salt and any coins, if the key binds at ε. -/
def RunningAnyKey : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (Γ : Gadget) d c b z co o n ε, Whole E →
  ∀ t (R : Direct RG t) C sa e y₀, R.Exact C (Size.dm d + 1) → Runs Γ d c b z → R.Binds E o n ε → let L := R.form Γ C d c z co sa
    AnyKey ((R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀).scheme.hashed Cipher.Dg).toVerifier (R.outer (rom E Pt.law))
      ((R.frame _).truth.hashed _) (unif _) fun e m => e.work ((m + 2) * nv L.S L.R) / 2 ^ 128 + e.work (n * m) * ε

section
variable {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (Γ : Gadget) (C : Circuit Γ.K R.St (128 + t)) (d c : ℕ) (z : Sizes)
  (co : Coins z.Key z.Sent) (y₀ : R.Val)
abbrev Direct.whole : Told RG (Pt.Ans (R := C.rel) (X := (R.lean Γ C d c z co 0).X)) :=
  let L := R.lean Γ C d c z co 0; let say : L.R.Say := ((), fun _ _ => ())
  .unkeyed L.faker (L.tells (digests (S := L.S) _ _) L.faker) (R.frame _) (Vole.Outer.fixed (S := L.S) L.R say).hiding say id (R.offset · ≠ 0) y₀
/-- The proof of Direct.hashed. -/
@[reducible] def Direct.named : (R.whole Γ C d c z co y₀).Named :=
  { P := _, rel := _, Γ := R.leanSystem Γ C d c z co, prove := fun _ => (R.leanSystem Γ C d c z co).prove, J := hashedSubjects, rc := dress }
end
/-- **The VRF whose hashes see (pk, x, y),** where coins have no key and a point makes k calls. LeanSalted gives QHides for fresh coins. -/
def NamedSecret : Prop := ∀ (G : Type) (RG : G → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] (t : ℕ) (R : Direct RG t) Γ C d c z co y₀
  (E : Env G RG) one ε ω η (ρ : ℝ) k, R.Exact C (Size.dm d + 1) → R.Opens → Quantum.Tabled E all → 0 ≤ ρ → Spread η ρ → co.Unkeyed →
  (∀ pk x, Law.Calls all (R.point pk x) k) → let N := R.named Γ C d c z co y₀; let L := R.lean Γ C d c z co 0
  N.scheme.hashed Cipher.Dg = R.hashed Γ C d c z co ∧ (L.QHides (digests (S := L.S) _ _) id rfl one ε →
  ∀ μ (A : (N.outputs Cipher.Dg).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
  let W := work q l h
  (N.simulator _ ω η).Still (fun _ => μ) (max (k + 1) 3) ∧ (N.simulator _ ω η).delta (Normal.world (rom E Pt.law) _ μ) (fun _ => μ) A ≤
    ε L.faker.stuck W n (work q l (h + n + 1)) + R.zero E + (R.frame _).keyed.telling (rom E Pt.law) ω η (N.reduce μ A) + √(W * ρ))
end Vrf.Symmetric.Rows
