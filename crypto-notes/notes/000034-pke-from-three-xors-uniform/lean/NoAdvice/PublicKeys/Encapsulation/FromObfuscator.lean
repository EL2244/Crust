import NoAdvice.PublicKeys.Encapsulation.Chain
import NoAdvice.PublicKeys.PathHiding

/-! # Key encapsulation from a compressing obfuscator

The chain needs three generators, which come from stretching one, and encodings of its two programs that can be
simulated along a path. A path-hiding encoding of the punctured program is its own simulator. This is the claim on
encryption in Proposition 20.6(b). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst
namespace NoAdvice.Encapsulation
open Fast Pke Pke.Keys Pke.Path Pke.IndependentFactors Unif

theorem simulated_pull {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {St Out R E : α → Type} {d : α → ℕ}
    [∀ a, Coded (St a)] [∀ a, Coded (Out a)] [∀ a, Coded (R a)] [∀ a, Coded (E a)]
    {B : ∀ a, Simulated (St a) (Out a) (R a) (E a) (d a)} (h : Simulated.Computed e B) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : Simulated.Computed e' fun a => B (φ a) :=
  ⟨⟨ptime_along h.enc φ hφ, ptime_along h.read φ hφ⟩, ptime_along h.sim φ hφ⟩

variable {α : Type} {small : α → Unif.Tree} {l n : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}
  (hl : PTime small l) (hn : PTime small n) (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2)
include hl hn time

/-- An obfuscator that saves a certain polynomial factor c gives an encoding of the program P that can be simulated
along any path. -/
theorem exists_simulated {St Out : α → Type} {d : α → ℕ}
    [∀ a, Bits (St a)] [∀ a, Coded (St a)] [∀ a, Coded (Idx (St a))] [∀ a, AddCommGroup (St a)] [∀ a, LinearBits (St a)]
    [∀ a, Bits (Out a)] [∀ a, Coded (Out a)] [∀ a, Coded (Idx (Out a))] [∀ a, AddCommGroup (Out a)]
    [∀ a, LinearBits (Out a)] {P : ∀ a, Program (St a) (Out a)} (hP : Program.Computed small P) (hd : PTime small d)
    (hSt : PSpace small St) (hOut : PSpace small Out) :
    ∃ c, PBound small c ∧ ∀ {e : α → Unif.Tree} (_ : PTree e small) (_ : PBound e fun a => 2 ^ l a) {s r b M : α → ℕ}
      {O : ∀ a, Obf (l a) (s a) (r a) (b a)} (_ : UObf e O M),
      ∃ (r' b' : α → ℕ) (B : ∀ a, Simulated (St a) (Out a) (V (r' a)) (V (b' a)) (d a)),
        PTime e r' ∧ PTime e b' ∧ Simulated.Computed e B ∧ (∀ a, Saves (O a) (M a) (c a) → (B a).Correct (P a) 0) ∧
        ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
          (∀ x, Saves (O (ψ x)) (M (ψ x)) (c (ψ x))) → (LooksUniform e' fun x => G (ψ x)) →
          (HidesCircuits e' fun x => O (ψ x)) → Simulates e' (fun x => B (ψ x)) fun x => P (ψ x) := by
  have zero : PTime small fun a => (0 : St a) := by have := hSt.pAdd; ptime
  have zero' : PTime small fun a => (0 : Out a) := by have := hOut.pAdd; ptime
  have punctured := hP.punctured zero zero' hd
  obtain ⟨c, hc, encode⟩ := PathHiding.exists_encoding (St := fun a => Path.Cut (St a) (Out a) (d a)) hl hn time
    (by ptime) hOut hd punctured
  refine ⟨c, hc, fun {e} le few s r b M O hO => ?_⟩
  obtain ⟨r', b', B, hr', hb', hB, correct, hides⟩ := encode le few hO
  refine ⟨r', b', fun a => (B a).simulated, hr', hb', hB.simulated (zero.pull id le) (zero'.pull id le) (hd.pull id le),
    fun a saves => (correct a saves).simulated, fun {γ _ e'} ψ hψ saves generator obfuscator => ?_⟩
  have down := le.pull ψ hψ
  have := zero.pull ψ down
  have := zero'.pull ψ down
  have := hd.pull ψ down
  have leaving := ptime_along (hP.leaving hSt.bounded hd) ψ down
  have value := ptime_along (hP.value hSt.bounded hd) ψ down
  dsimp only at leaving value
  -- A root and its punctured form differ only along the path.
  have same := Secure.pull (e' := ext e' fun x => St (ψ x) × V (d (ψ x))) (hides ψ hψ saves generator obfuscator)
    fun p => ⟨⟨p.1, whole p.2.1, Path.cut p.2.2 ((P (ψ p.1)).leaving p.2.1 p.2.2) ((P (ψ p.1)).value p.2.1 p.2.2),
      p.2.2⟩, (P (ψ p.1)).agreeOff_cut p.2.1 p.2.2⟩
  exact same

variable {Ks : α → Type} [∀ a, Bits (Ks a)] [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))]
  [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)] [∀ a, Finite (Ks a)] (hKs : PSpace small Ks)
include hKs

/-- So it gives the parts of the chain, with session keys in Ks. They are secure wherever the generator G and the
obfuscator are. -/
theorem exists_parts :
    ∃ c, PBound small c ∧ ∀ {e : α → Unif.Tree} (_ : PTree e small) (_ : PBound e fun a => 2 ^ l a) {s r b M : α → ℕ}
      {O : ∀ a, Obf (l a) (s a) (r a) (b a)} (_ : UObf e O M),
      ∃ (r₀ b₀ r₁ b₁ : α → ℕ)
        (S : ∀ a, Parts (n a) (3 * n a) (n a + 1) (Ks a) (V (r₀ a)) (V (b₀ a)) (V (r₁ a)) (V (b₁ a))),
        PTime e r₀ ∧ PTime e b₀ ∧ PTime e r₁ ∧ PTime e b₁ ∧ Parts.Computed e S ∧
        ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
          (∀ x, Saves (O (ψ x)) (M (ψ x)) (c (ψ x))) → (LooksUniform e' fun x => G (ψ x)) →
          (HidesCircuits e' fun x => O (ψ x)) → SecureParts e' fun x => S (ψ x) := by
  obtain ⟨double, hdouble, double_secure⟩ := Generator.exists_stretch (Y := fun a => F2 → V (n a)) hn time (by ptime)
  obtain ⟨leaf, hleaf, leaf_secure⟩ :=
    Generator.exists_stretch (Y := fun a => Path.Tag (3 * n a) (n a + 1) (Ks a) × V (n a + 1)) hn time (by ptime)
  obtain ⟨long, hlong, long_secure⟩ :=
    Generator.exists_stretch (Y := fun a => Path.Hidden (n a) (3 * n a) (n a + 1) (Ks a)) hn time (by ptime)
  let H (a) : Path.Generators (n a) (3 * n a) (n a + 1) (Ks a) := ⟨double a, leaf a, long a⟩
  have hH : Generators.Computed small H := ⟨hn, by ptime, by ptime, hKs, hdouble, hleaf, hlong⟩
  obtain ⟨c₀, hc₀, head⟩ :=
    exists_simulated (d := fun a => (3 * n a + 1) * (n a + 1)) hl hn time hH.head (by ptime) (by ptime) (by ptime)
  obtain ⟨c₁, hc₁, link⟩ :=
    exists_simulated (d := fun a => 3 * n a * (n a + 1)) hl hn time hH.link (by ptime) (by ptime) (by ptime)
  refine ⟨_, hc₀.add hc₁, fun {e} le few s r b M O hO => ?_⟩
  obtain ⟨r₀, b₀, B₀, hr₀, hb₀, h₀, correct₀, simulates₀⟩ := head le few hO
  obtain ⟨r₁, b₁, B₁, hr₁, hb₁, h₁, correct₁, simulates₁⟩ := link le few hO
  refine ⟨r₀, b₀, r₁, b₁, fun a => ⟨H a, B₀ a, B₁ a⟩, hr₀, hb₀, hr₁, hb₁, ⟨hH.pull id le, h₀, h₁⟩,
    fun {γ _ e'} ψ hψ saves generator obfuscator => ?_⟩
  have saves₀ (x) := (saves x).mono (Nat.le_add_right ..)
  have saves₁ (x) := (saves x).mono (Nat.le_add_left ..)
  have down := le.pull ψ hψ
  have := hr₀.pull ψ hψ
  have := hr₁.pull ψ hψ
  exact {
    computed := ⟨hH.pull ψ down, simulated_pull h₀ ψ hψ, simulated_pull h₁ ψ hψ⟩
    coins := ⟨by ptime, by ptime⟩
    correct x := ⟨correct₀ _ (saves₀ x), correct₁ _ (saves₁ x)⟩
    lengths _ := ⟨le_rfl, Nat.lt_succ_self _⟩
    seed := Generator.negligible_seed generator (hn.pull ψ down) (ptime_along time ψ down)
    double := double_secure ψ down generator
    leaf := leaf_secure ψ down generator
    long := long_secure ψ down generator
    head := simulates₀ ψ hψ saves₀ generator obfuscator
    link := simulates₁ ψ hψ saves₁ generator obfuscator }

/-- **Key encapsulation from a compressing obfuscator,** on strings of any length B from a polynomial N on. The length
may depend on further parameters β, so that it can be chosen after a public string. -/
theorem exists_puncturable :
    ∃ c, PBound small c ∧ ∀ {e : α → Unif.Tree} (_ : PTree e small) (_ : PBound e fun a => 2 ^ l a) {s r b M : α → ℕ}
      {O : ∀ a, Obf (l a) (s a) (r a) (b a)} (_ : UObf e O M),
      ∃ N, PBound e N ∧ ∀ {β : Type} {e₁ : β → Unif.Tree} (φ : β → α) {B : β → ℕ},
        (PTree e₁ fun x => e (φ x)) → PTime e₁ B → (∀ x, N (φ x) ≤ B x) →
        ∃ E : ∀ x, Puncturable.OnStrings (B x) (Ks (φ x)),
          Puncturable.Runs e₁ E ∧ ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → β),
            (PTree e' fun x => e₁ (ψ x)) →
            (∀ x, Saves (O (φ (ψ x))) (M (φ (ψ x))) (c (φ (ψ x)))) → (LooksUniform e' fun x => G (φ (ψ x))) →
            (HidesCircuits e' fun x => O (φ (ψ x))) → Puncturable.Works e' fun x => E (ψ x) := by
  obtain ⟨c, hc, build⟩ := exists_parts hl hn time hKs
  refine ⟨c, hc, fun {e} le few s r b M O hO => ?_⟩
  obtain ⟨r₀, b₀, r₁, b₁, S, _, _, _, _, hS, secure⟩ := build le few hO
  have := hS.seed
  have := hS.session
  have hΩ : PSpace e fun a =>
    KeyChain (n a) (3 * n a) × Rest (n a) (3 * n a) (n a + 1) (Ks a) (V (r₀ a)) (V (r₁ a)) := by ptime
  have hPK : PSpace e fun a => Path.Key (3 * n a) (V (b₀ a)) (V (b₁ a)) := by ptime
  have hR : PSpace e fun a => V (3 * n a + 1) := by ptime
  have hC : PSpace e fun a => Path.Blocks (3 * n a + 1) (n a + 1) := by ptime
  have hL : PSpace e fun a =>
    Path.Blocks (3 * n a + 1) (n a + 1) × (Fin ((3 * n a + 1) * (n a + 1)) → V (n a)) := by ptime
  have total := ((((PTime.len hΩ.idx).addNat (.len hPK.idx)).addNat (.len hR.idx)).addNat (.len hC.idx)).addNat
    (.len hL.idx)
  refine ⟨_, total.pbound, fun {β e₁} φ B hφ hB room => ?_⟩
  beta_reduce at room
  obtain ⟨E, runs, works⟩ := ((runs_ofParts hS).pull φ hφ).exists_onStrings (B := B)
    (exists_writing (hΩ.pull φ hφ) hB fun x => by have := room x; omega)
    (exists_writing (hPK.pull φ hφ) hB fun x => by have := room x; omega)
    (exists_writing (hR.pull φ hφ) hB fun x => by have := room x; omega)
    (exists_writing (hC.pull φ hφ) hB fun x => by have := room x; omega)
    (exists_writing (hL.pull φ hφ) hB fun x => by have := room x; omega)
    (by have := (hS.session.pull φ hφ).pAdd; ptime)
  exact ⟨E, runs, fun ψ hψ saves generator obfuscator =>
    works ψ hψ (secure _ (hφ.pull ψ hψ) saves generator obfuscator).works⟩

end NoAdvice.Encapsulation
