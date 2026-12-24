import Vrf.Transparency.Statement.Even
import Vrf.Math.Ascon.Main
/-! # The assumptions on Ascon's mode, for an ideal permutation (proofs.md, list of assumptions)

`E_k(h) = P(h + inn k) + out k` with additive `inn` and `out` and a uniform permutation `P`. With 128-bit keys both maps are
one to one. With 136-bit keys `inn` is, and `out` reads 128 bits. Attackers are classical, call `P` in both directions, and
may call any other oracles that do not read `P`. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Fintype
variable {B K Q α : Type} {A : Q → Type}

section
variable [AddCommGroup B] [AddCommGroup K]
def keyed (inn out : K →+ B) (P : Equiv.Perm B) (k : K) : Equiv.Perm B :=
  ((Equiv.addRight (inn k)).trans P).trans (Equiv.addRight (out k))
/-- A program with its calls to the permutation answered by `P`. -/
def fixing (P : Equiv.Perm B) (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) α) : Prog Q A α :=
  D.via fun | .inl z => pure (both P z) | .inr c => call c
/-- The mean over a uniform permutation. -/
def ideally [Fintype B] (f : Equiv.Perm B → ℝ) : ℝ := ∑ P, f P / card (Equiv.Perm B)
end

/-- The sizes: blocks of 320 bits, and keys of `κ` bits of which `out` reads 128. -/
structure Sized (κ : ℕ) {B K : Type} [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K] (inn out : K →+ B) : Prop where
  (block : card B = 2 ^ 320) (key : card K = 2 ^ κ) (inj : Function.Injective inn) (image : Nat.card out.range = 2 ^ 128)

/-- The page's maps on Ascon's state: `(0, k1, k2, 0, 0)`, `Λ(0, 0, 0, k1, k2)`, and `(k1, 0, k3, 0, k2)` with a byte `k3`. -/
def inShort : Ascon.Key (ZMod 2) →+ Ascon.State (ZMod 2) := .mk' (Ascon.put 1) fun _ _ => by
  funext i; simp only [Ascon.put, Pi.add_apply]; split_ifs <;> simp
def outShort : Ascon.Key (ZMod 2) →+ Ascon.State (ZMod 2) := .mk' (fun k => Ascon.lin (Ascon.put 3 k)) fun _ _ => by
  rw [← Ascon.lin_add]; congr 1; funext i; simp only [Ascon.put, Pi.add_apply]; split_ifs <;> simp
def inLong : Ascon.Key (ZMod 2) × (Fin 8 → ZMod 2) →+ Ascon.State (ZMod 2) :=
  .mk' (fun k => ![k.1.1, 0, fun j => if h : j.val < 8 then k.2 ⟨j.val, h⟩ else 0, 0, k.1.2]) fun _ _ => by
    funext i j; fin_cases i <;> simp; split_ifs <;> simp
/-- They have these sizes, also when states are read as elements of a field or of any group, and they give Ascon's function. -/
def AsconSized : Prop :=
  (∀ (B : Type) [AddCommGroup B] [Fintype B] (e : Ascon.State (ZMod 2) ≃+ B),
    Sized 128 (e.toAddMonoidHom.comp inShort) (e.toAddMonoidHom.comp outShort) ∧
    Sized 136 (e.toAddMonoidHom.comp inLong) (e.toAddMonoidHom.comp (outShort.comp (.fst _ _)))) ∧
  ∀ k h, keyed inShort outShort Ascon.P k h = Ascon.F k h

/-- **Binding,** at any point `h` that the attacker names, and so at a hashed one. Two more calls check the answer. -/
def Binding : Prop := ∀ (B K Q : Type) (A : Q → Type) [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K]
    (inn out : K →+ B) (E : Env Q A) (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) (B × K × K)) (q : ℕ),
  Function.Injective inn → Law.Calls Sum.isLeft D q → q + 2 < card B →
  let ε := ideally fun P => E.Pr ((fun r => r.2.1 ≠ r.2.2 ∧ keyed inn out P r.2.1 r.1 = keyed inn out P r.2.2 r.1) <$> fixing P D)
  ε ≤ Nat.card out.ker * (q + 2).choose 2 / (card B - (q + 2)) ∧
  (q + 2 ≤ 2 ^ 319 → (Sized 128 inn out → ε ≤ (q + 2) ^ 2 / 2 ^ 320) ∧ (Sized 136 inn out → ε ≤ (q + 2) ^ 2 / 2 ^ 312))

/-- The anchored directory's cipher over `P`. -/
def cipher {F Sh : Type} [Field F] [AddCommGroup Sh] [AddCommGroup K] (inn out : K →+ F) (cut : F → K) (short : F →+ Sh)
    (P : Equiv.Perm F) : Anchored.Cipher K F Sh := ⟨keyed inn out P, cut, P, short⟩
/-- **Few keys.** For all but a small share of the permutations, no public key has more than `m` keys. -/
def Few : Prop := ∀ (F K Sh : Type) [Field F] [AddCommGroup K] [AddCommGroup Sh] [Fintype F] [Fintype K] (inn out : K →+ F)
    (cut : F → K) (short : F →+ Sh), Function.Injective inn →
  let ε (m : ℕ) := mass (unif (Equiv.Perm F)) {P | ¬ (cipher inn out cut short P).Few m}
  (∀ m, ε m ≤ card F ^ 2 * (card K).choose (m + 1) / (card F).descFactorial (m + 1)) ∧
  (Sized 128 inn out → ε 4 ≤ 1 / 2 ^ 326) ∧ (Sized 136 inn out → ε 4 ≤ 1 / 2 ^ 286)
/-- **Sums.** For all but a small share of the permutations, the assumption holds for all sets of at most `n` links at once. The
share comes from the `t`-th moment of the chance of a zero sum. With shares of 160 bits, `ε_s = 2^-159` serves. -/
def Sums : Prop := ∀ (F K Sh : Type) [Field F] [AddCommGroup K] [AddCommGroup Sh] [Fintype F] [Fintype K] (inn out : K →+ F)
    (cut : F → K) (short : F →+ Sh),
  let share (n : ℕ) (ε : ℝ) := mass (unif (Equiv.Perm F)) {P | ¬ (cipher inn out cut short P).Sums n ε}
  (∀ (n t : ℕ) (ε : ℝ), 0 < ε → t * n < card F → share n ε ≤
    (card F ^ 3 + 1) ^ n * (((t * n : ℕ) / card F + Nat.card short.ker / (card F - (t * n : ℕ))) / ε) ^ t) ∧
  (card F = 2 ^ 320 → Nat.card short.ker = 2 ^ 160 → share (2 ^ 40) (1 / 2 ^ 159) ≤ 1 / 2 ^ 2 ^ 40)

/-- **No assumption on sums.** The challenge is a uniform affine map `l ↦ M l + b` over F_2 from links to a field `W`, and `G` is
the inverse of the image, with `0⁻¹ = 0`. -/
def InverseSums : Prop := ∀ (L W : Type) [AddCommGroup L] [Module (ZMod 2) L] [Field W] [Algebra (ZMod 2) W] [Fintype W]
    [Fintype (L →ₗ[ZMod 2] W)] (T : Finset L) (n : ℕ), T.Nonempty → T.card ≤ n →
  let ε := mass (unif ((L →ₗ[ZMod 2] W) × W)) {γ | ∑ l ∈ T, (γ.1 l + γ.2)⁻¹ = 0}
  ε ≤ (3 * n - 2) / card W ∧ (card W = 2 ^ 176 → n ≤ 2 ^ 40 → ε < 1 / 2 ^ 134)
end Vrf.Transparency.Ideal
