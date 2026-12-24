import ThreeXors.IndependentFactors.RunningTime.ListingSmallSubcubes
import ThreeXors.IndependentFactors.RunningTime.RootCodesAndSupports
import ThreeXors.PublicKeys.Obfuscation.ObfuscatorsWithPublicString
import ThreeXors.PublicKeys.Obfuscation.ThresholdProgram

/-! # From a compressing obfuscator to any number of inputs

Theorem 14.10 and Proposition 14.11 together. A perfectly correct compressing obfuscator and a pseudorandom generator
give a perfectly correct polynomial-time obfuscator for any number l of inputs
(`obfuscation_of_compressing_obfuscator`). The obfuscation is the path-hiding encoding of the threshold program
(`ofEnc`), and the advantage grows by a factor 2^l. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Pke.Keys Pke.IndependentFactors Pke.Path Pke.Obf Unif

/-- The threshold program for descriptions with `l` inputs, `s` gates and `s` outputs. -/
abbrev thr (l s : ℕ) : Program (Threshold (V (4 * (l + s + s) ^ 2)) l) (V s) :=
  Threshold.program fun (c : V (4 * (l + s + s) ^ 2)) (x : V l) =>
    Notions.Description.run (n := l) (s := s) (m := s) c x

/-- One step of the threshold program takes polynomial time. -/
theorem ptime_threshold_next {α : Type} {e : α → Unif.Tree} {k l : α → ℕ} {Out : α → Type} (hk : PTime e k)
    (hl : PTime e l) (run : ∀ a, V (k a) → V (l a) → Out a) :
    PTime (ext e fun a => Threshold (V (k a)) (l a) × F2) fun p => (Threshold.program (run p.1)).next p.2.1 p.2.2 := by
  have z₁ : PTime e fun a => (0 : V (k a)) := by ptime
  have z₂ : PTime e fun a => (0 : V (l a)) := by ptime
  have z₃ : PTime e fun a => (0 : F2) := .const _
  unfold Threshold.program Threshold.normal Threshold.plain
  ptime

/-- The threshold program runs in polynomial time, since descriptions are evaluated in polynomial time. -/
theorem thr_computed {α : Type} {e : α → Unif.Tree} {l s : α → ℕ} (hl : PTime e l) (hs : PTime e s) :
    Program.Computed e fun a => thr (l a) (s a) :=
  ⟨ptime_threshold_next (Out := fun a => V (s a)) (by ptime) hl fun a c x =>
      Notions.Description.run (n := l a) (s := s a) (m := s a) c x,
    Kdm.ptime_run hs.weaken hs.weaken PTime.var.fst PTime.var.snd.snd.snd⟩

/-- The obfuscator of Proposition 14.11. It encodes the state that runs the description at every leaf, and evaluates by
reading a leaf. -/
def ofEnc {l s r b : ℕ} (B : Encoding (Threshold (V (4 * (l + s + s) ^ 2)) l) (V s) (V r) (V b) l) : Obf l s r b :=
  ⟨fun p => B.enc (Threshold.plain p.1 0) p.2, fun p => B.read p.1 p.2⟩

/-- The obfuscator is perfectly correct if the encoding is. -/
theorem ofEnc_errs {l s r b : ℕ} {B : Encoding (Threshold (V (4 * (l + s + s) ^ 2)) l) (V s) (V r) (V b) l}
    (correct : B.Correct (thr l s) 0) : (ofEnc B).Errs 0 := fun c x j => by
  refine (Law.pr_mono _ fun ρ ne => ⟨x, fun e => ne ?_⟩).trans (correct (Threshold.plain c 0))
  rw [Threshold.value_plain] at e
  exact congrFun e j

/-- The obfuscator is secure, with a loss 2^l, if the encoding is path hiding. -/
theorem ofEnc_hides {l s r b S : ℕ} {ε : ℝ} {B : Encoding (Threshold (V (4 * (l + s + s) ^ 2)) l) (V s) (V r) (V b) l}
    (hides : B.Hiding (thr l s) S ε) : (ofEnc B).Hides S (2 ^ l * ε) :=
  fun _ _ same => Threshold.indist_plain hides same

/-- The obfuscator runs in polynomial time if the encoding does. Its common random string is empty. -/
theorem uPub_ofEnc {α : Type} {e : α → Unif.Tree} {l s r b : α → ℕ}
    (hl : PTime e l) (hs : PTime e s) (hr : PTime e r) (hb : PTime e b)
    {B : ∀ a, Encoding (Threshold (V (4 * (l a + s a + s a) ^ 2)) (l a)) (V (s a)) (V (r a)) (V (b a)) (l a)}
    (h : Encoding.Computed e B) : UPub e fun a (_ : V 0) => ofEnc (B a) := by
  have hk : PTime e fun a => 4 * (l a + s a + s a) ^ 2 := by ptime
  have z₁ : PTime e fun a => (0 : V (4 * (l a + s a + s a) ^ 2)) := .lam (.fin hk) (.const _)
  have z₂ : PTime e fun a => (0 : V (l a)) := .lam (.fin hl) (.const _)
  refine ⟨hl, hs, .const 0, hr, hb, ?_, ?_⟩
  · have state : PTime (ext e fun a => V 0 × V (4 * (l a + s a + s a) ^ 2) × V (r a)) fun q =>
        ((Threshold.plain q.2.2.1 0 : Threshold (V (4 * (l q.1 + s q.1 + s q.1) ^ 2)) (l q.1)), q.2.2.2) :=
      (PTime.var.snd.fst.pair (z₁.weaken.pair (z₂.weaken.pair z₂.weaken))).pair PTime.var.snd.snd
    exact h.enc.substAlong
      (f := fun a (p : Threshold (V (4 * (l a + s a + s a) ^ 2)) (l a) × V (r a)) => (B a).enc p.1 p.2)
      _ ptree_ext state
  · exact h.read.substAlong (f := fun a (p : V (b a) × V (l a)) => (B a).read p.1 p.2) _ ptree_ext PTime.var.snd

variable {α : Type} {small : α → Unif.Tree} {l n l' s' : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

/-- There is a polynomial `c` such that a perfectly correct obfuscator for `c` gates that is `c` times smaller than its
truth table gives an obfuscator for `l'` inputs and `s'` gates. The loss in advantage is 2^l' times a polynomial `Z`. -/
theorem obfuscation_of_compressing_obfuscator (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) (hl' : PTime small l') (hs' : PTime small s') :
    ∃ c, PBound small c ∧ ∀ {α' : Type} {e : α' → Unif.Tree} (φ : α' → α) (_ : PTree e fun a => small (φ a))
      (_ : PBound e fun a => 2 ^ l (φ a)) {s r b M : α' → ℕ} {O : ∀ a, Obf (l (φ a)) (s a) (r a) (b a)}
      (_ : UObf e O M),
      ∃ Z, PBound e Z ∧ ExistsUPub e (fun a => l' (φ a)) (fun a => s' (φ a)) fun a _ _ _ O' =>
        c (φ a) ≤ s a → c (φ a) * M a ≤ 2 ^ l (φ a) → (O a).Errs 0 →
        ∀ S S' ε, Pseudorandom S ε (G (φ a)) → (O a).Hides S ε → (S' + 1) * Z a ≤ S →
          Good O' S' (2 ^ l' (φ a) * (Z a * ε)) 0 := by
  -- Encode the threshold program, by Theorem 14.10.
  have hk : PTime small fun a => 4 * (l' a + s' a + s' a) ^ 2 := by ptime
  obtain ⟨c, hc, encode⟩ := exists_ptime_path_hiding_encoding hl hn time
    ((PSpace.cube hk).prod ((PSpace.cube hk).prod ((PSpace.cube hl').prod (.cube hl'))))
    (.cube hs') hl' (thr_computed hl' hs')
  refine ⟨c, hc, fun φ hφ few s r b M O hO => ?_⟩
  obtain ⟨r', b', B, hr, hb, hB, X, hX, good⟩ := encode φ hφ few hO
  -- Its encoding is an obfuscator, by Proposition 14.11.
  refine ⟨X, hX, _, _, _, _, uPub_ofEnc (hl'.pull φ hφ) (hs'.pull φ hφ) hr hb hB,
    fun a large room errs S S' ε step hides size => good_of_all fun _ => ?_⟩
  obtain ⟨correct, hid⟩ := good a large room errs
  exact ⟨ofEnc_errs correct, ofEnc_hides (hid S S' ε step hides size)⟩

end Pke.Schemes
