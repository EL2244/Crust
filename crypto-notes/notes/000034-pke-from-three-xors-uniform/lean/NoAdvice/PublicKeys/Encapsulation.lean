import NoAdvice.PublicKeys.Encapsulation.FromObfuscator
import NoAdvice.PublicKeys.Encryption.IdealGame

/-! # Key encapsulation at every scale

Key generation draws the public string of the compressing obfuscator, and puts it into the public key. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst
namespace NoAdvice
open Fast Pke Pke.Keys Pke.IndependentFactors Unif

/-- An encapsulation on strings of B bits, whose keys also carry a public string of w bits. Its session keys serve for
messages of t bits and tags of J bits. -/
abbrev StringKem (w B t J : ℕ) : Type :=
  Puncturable (V w × V B) (V w × V B) (V B) (V B) (V w × F2 × V B) (SessionKey t J)

/-- There is one encapsulation for every scale m and all lengths t and J, which runs in time polynomial in 2^m, t and J.
If t + J ≤ 2^m, it works in every context that satisfies the assumption. -/
def GivesEncapsulation (Hyp : Assumption) : Prop :=
  ∃ (w B : (Σ _ : ℕ, ℕ × ℕ) → ℕ) (E : ∀ p, StringKem (w p) (B p) p.2.1 p.2.2),
    PTime (ext (budget id) fun _ => ℕ × ℕ) w ∧ PTime (ext (budget id) fun _ => ℕ × ℕ) B ∧
    Puncturable.Runs (ext (budget id) fun _ => ℕ × ℕ) E ∧
    ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → Σ _ : ℕ, ℕ × ℕ),
      (PTree e' fun x => ext (budget id) _ (ψ x)) →
      (∀ x, (ψ x).2.1 + (ψ x).2.2 ≤ 2 ^ (ψ x).1) → (Hyp e' fun x => (ψ x).1) → Puncturable.Works e' fun x => E (ψ x)

/-- **Key encapsulation from a compressing obfuscator with a public string.** There is a polynomial c such that every
setup that supplies a secure generator, and a secure obfuscator that saves the factor c, gives an encapsulation. This is
the first half of the proof of Theorem 8.2(a). -/
theorem givesEncapsulation {α : Type} {e small : α → Unif.Tree} {l n : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}
    (le : PTree e small) (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) (few : PBound e fun a => 2 ^ l a) :
    ∃ c, PBound (ext small fun _ => ℕ × ℕ) c ∧ ∀ {s r b M : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)} {X : Setup e}
      {Hyp : Assumption}, UObf e O M → X.Supplies Hyp G O M c → GivesEncapsulation Hyp := by
  obtain ⟨c, hc, build⟩ := Encapsulation.exists_puncturable (small := ext small fun _ => ℕ × ℕ) (G := fun p => G p.1)
    (Ks := fun p => SessionKey p.2.1 p.2.2) hl.weaken hn.weaken (by ptime) (by ptime)
  refine ⟨c, hc, fun {s r b M O X Hyp} hO supplies => ?_⟩
  obtain ⟨N, hN, build⟩ := build (e := ext e fun _ => ℕ × ℕ) (le.ext_map (φ := fun a => a) _) (few.pull _ ptree_ext)
    (uObf_pull hO _ ptree_ext)
  -- A public string that passes the test selects the parameter φ of the obfuscator.
  have hw : PTime (ext (budget id) fun _ => ℕ × ℕ) fun p => X.w p.1 := X.length.weaken
  have forget : PTree (ext (ext (budget id) fun _ => ℕ × ℕ) fun p => V (X.w p.1))
    fun q => ext (budget id) (fun m => V (X.w m)) ⟨q.1.1, q.2⟩ := ptree_ext.ext_map fun m => V (X.w m)
  let φ (q : {q : Σ p : Σ _ : ℕ, ℕ × ℕ, V (X.w p.1) // X.passes ⟨q.1.1, q.2⟩}) : Σ _ : α, ℕ × ℕ :=
    ⟨X.select ⟨_, q.2⟩, q.1.1.2⟩
  have hφ : PTree (sub (ext (ext (budget id) fun _ => ℕ × ℕ) fun p => V (X.w p.1)) fun q => X.passes ⟨q.1.1, q.2⟩)
      fun q => ext e _ (φ q) := by
    refine PTree.node ?_ PTree.self.fst.snd
    exact X.time.pull (fun q : {q : Σ p : Σ _ : ℕ, ℕ × ℕ, V (X.w p.1) // X.passes ⟨q.1.1, q.2⟩} => ⟨_, q.2⟩)
      (forget.pull _ ptree_sub)
  -- One length B serves all these strings, and for the other strings the scheme outputs zeros.
  obtain ⟨B, hB, long⟩ := exists_common_length hw (hN.pull φ hφ)
  obtain ⟨E₀, runs, works⟩ := build φ hφ hB.weaken.restrict long
  obtain ⟨E, runs, same⟩ : ∃ E : ∀ p, V (X.w p.1) → Puncturable.OnStrings (B p) (SessionKey p.2.1 p.2.2),
      (Puncturable.Runs (ext (ext (budget id) fun _ => ℕ × ℕ) fun p => V (X.w p.1)) fun q => E q.1 q.2) ∧
      ∀ q, E₀ q = E q.1.1 q.1.2 := by
    obtain ⟨E, runs, same⟩ := runs.exists_extension (α := Σ p : Σ _ : ℕ, ℕ × ℕ, V (X.w p.1))
      (Ω := fun q => V (B q.1)) (PK := fun q => V (B q.1)) (R := fun q => V (B q.1)) (C := fun q => V (B q.1))
      (L := fun q => F2 × V (B q.1)) (K := fun q => SessionKey q.1.2.1 q.1.2.2) (X.test.pull _ forget) (by ptime)
    exact ⟨fun p y => E ⟨p, y⟩, runs, fun q => (same q).symm⟩
  refine ⟨fun p => X.w p.1, B, fun p => .publish (E p), hw, hB, runs.publish, fun {γ _ e'} ψ hψ fits hyp => ?_⟩
  -- Nearly all strings are good, and for these the scheme works.
  obtain ⟨rare, generator, obfuscator⟩ := supplies.secure (fun x => (ψ x).1) hψ.fst hyp
  have good := works (e' := sub (ext e' fun x => V (X.w (ψ x).1)) fun p => X.good ⟨(ψ p.1).1, p.2⟩)
    (fun p => ⟨⟨ψ p.1.1, p.1.2⟩, X.good_passes p.2⟩) ((hψ.ext_map fun p => V (X.w p.1)).pull _ ptree_sub)
    (fun p => supplies.saves _ p.2 _ (fits _)) generator obfuscator
  simp only [same] at good
  exact Puncturable.Works.publish (fun x => E (ψ x)) good rare (by have := hw.pull ψ hψ; ptime)

end NoAdvice
