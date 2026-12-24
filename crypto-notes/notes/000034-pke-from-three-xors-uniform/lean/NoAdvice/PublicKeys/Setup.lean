import NoAdvice.PublicKeys.Notions
import NoAdvice.PublicKeys.Reduction
import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies

/-! # Drawing the public string

The compressing obfuscator at the scale m needs a public random string. It is defined if the string passes a test, and
it works if the string is good, which nearly all strings are. The schemes draw the string themselves. Since their
lengths may depend on it, they pad everything to a common length. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif

/-- An assumption is a statement about a context and about the scale m of each of its parameters. -/
abbrev Assumption : Type 1 := ∀ ⦃γ : Type⦄ [HasInput γ], (γ → Unif.Tree) → (γ → ℕ) → Prop

variable {α : Type} {e : α → Unif.Tree}

/-- At each scale m, a random string of `w m` bits selects a parameter, in time 2^O(m). -/
structure Setup (e : α → Unif.Tree) : Type where
  w : ℕ → ℕ
  /-- The strings that select a parameter. An algorithm decides this. -/
  passes : (Σ m, V (w m)) → Prop
  /-- The strings that select a useful one. Nobody has to decide this. -/
  good : (Σ m, V (w m)) → Prop
  select : {p // passes p} → α
  good_passes : ∀ {p}, good p → passes p
  length : PTime (budget id) w
  test : PDec (ext (budget id) fun m => V (w m)) passes
  time : PTree (sub (ext (budget id) fun m => V (w m)) passes) fun p => e (select p)
  rare : ∃ m₀, ∀ m ≥ m₀, ((unif (V (w m))).pr fun y => ¬good ⟨m, y⟩) ≤ 1 / 2 ^ 2 ^ m

/-- Good strings select an obfuscator that saves the factor c, which may depend on two further numbers up to 2^m. Under
the assumption, bad strings are negligible, and the selected generator and obfuscator are secure. -/
structure Setup.Supplies (X : Setup e) (Hyp : Assumption) {n l s r b : α → ℕ} (G : ∀ a, V (n a) → V (n a) × F2)
    (O : ∀ a, Obf (l a) (s a) (r a) (b a)) (M : α → ℕ) (c : (Σ _ : α, ℕ × ℕ) → ℕ) : Prop where
  saves : ∀ p (good : X.good p) (z : ℕ × ℕ), z.1 + z.2 ≤ 2 ^ p.1 →
    Saves (O (X.select ⟨p, X.good_passes good⟩)) (M (X.select ⟨p, X.good_passes good⟩))
      (c ⟨X.select ⟨p, X.good_passes good⟩, z⟩)
  secure : ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (m : γ → ℕ), (PTree e' fun x => budget id (m x)) → Hyp e' m →
    (Negligible e' fun x => (unif (V (X.w (m x)))).pr fun y => ¬X.good ⟨m x, y⟩) ∧
    (LooksUniform (sub (ext e' fun x => V (X.w (m x))) fun p => X.good ⟨m p.1, p.2⟩)
      fun p => G (X.select ⟨⟨m p.1.1, p.1.2⟩, X.good_passes p.2⟩)) ∧
    HidesCircuits (sub (ext e' fun x => V (X.w (m x))) fun p => X.good ⟨m p.1, p.2⟩)
      fun p => O (X.select ⟨⟨m p.1.1, p.1.2⟩, X.good_passes p.2⟩)

theorem uObf_pull {α' : Type} {e' : α' → Unif.Tree} {l s r b M : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)}
    (h : UObf e O M) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UObf e' (fun a => O (φ a)) fun a => M (φ a) :=
  ⟨h.inputs.pull φ hφ, h.gates.pull φ hφ, h.coins.pull φ hφ, h.text.pull φ hφ,
    h.maker.elim fun _ h => ⟨_, h.1.pull φ hφ, fun a => h.2 (φ a)⟩, ptime_along h.eval φ hφ⟩

/-- A polynomial length, defined where the test passes, has a computed bound that does not depend on the string. -/
theorem exists_common_length {w : α → ℕ} {Q : (Σ a, V (w a)) → Prop} {N : {p // Q p} → ℕ} (hw : PTime e w)
    (h : PBound (sub (ext e fun a => V (w a)) Q) N) : ∃ B : α → ℕ, PTime e B ∧ ∀ p, N p ≤ B p.1.1 := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨b, hb, le⟩ := (((PBound.size (e := ext e fun a => V (w a))).add (.const 1)).pow i).exists_forall_le
    (PSpace.cube hw).bounded
  obtain ⟨B, hB, le'⟩ := hb.exists_ptime
  exact ⟨B, hB, fun p => (hi p).trans ((le p.1).trans (le' _))⟩

/-- A map that is computed where the test passes is extended by 0. -/
theorem ptime_or_zero {Q : α → Prop} [DecidablePred Q] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    [∀ a, Zero (Y a)] (f : ∀ a : {a // Q a}, X a.1 → Y a.1) (hQ : PDec e Q)
    (hf : PTime (ext (sub e Q) fun a => X a.1) fun p => f p.1 p.2) (zero : PTime e fun a => (0 : Y a) := by ptime) :
    ∃ g : ∀ a, X a → Y a, PTime (ext e X) (fun p => g p.1 p.2) ∧ (∀ a h, g a = f ⟨a, h⟩) ∧
      ∀ a, ¬Q a → g a = fun _ => 0 :=
  ⟨fun a x => if h : Q a then f ⟨a, h⟩ x else 0,
    .dite hQ.weaken (hf.pull (fun p : {p : Σ a, X a // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self) zero.weaken.restrict,
    fun _ h => funext fun _ => dite_eq_left h, fun _ h => funext fun _ => dite_eq_right h⟩

/-- A space is written into the strings of any length that is large enough. -/
theorem exists_writing {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] [∀ a, Finite (X a)] {B : α → ℕ} (hX : PSpace e X) (hB : PTime e B)
    (le : ∀ a, len (X a) ≤ B a) : ∃ (write : ∀ a, X a → V (B a)) (read : ∀ a, V (B a) → X a),
      PTime (ext e X) (fun p => write p.1 p.2) ∧ PTime (ext e fun a => V (B a)) (fun p => read p.1 p.2) ∧
      (∀ a x, read a (write a x) = x) ∧ ∀ a, law (read a) = unif _ := by
  obtain ⟨φ, -, _, _⟩ := hX.exists_uRenaming fun _ => rfl
  have := PTime.len hX.idx
  refine ⟨fun a x => prefixOf _ (List.ofFn (φ a x)), fun a y => (φ a).symm (prefixOf _ (List.ofFn y)),
    by unfold prefixOf; ptime, by unfold prefixOf; ptime, fun a x => (Equiv.symm_apply_eq _).2 (funext fun i => ?_),
    fun a => (law_comp (law_prefixOf (le a)) _).trans (law_bijective (φ a).symm.bijective)⟩
  simp [prefixOf, i.2.trans_le (le a)]

end NoAdvice
