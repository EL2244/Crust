import NoAdvice.Method.FastTime
import NoAdvice.PublicKeys.Setup

/-! # An obfuscator that draws its own public string

So far an obfuscator depends on a public string. It is defined if the string passes a test, and it is correct and secure
if the string is good. To do without a setup, the obfuscator draws the string and writes it in front of its output. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif
open scoped ContextFirst Fast

variable {α : Type} {e : α → Unif.Tree} {l s : α → ℕ}

/-- The obfuscator runs in polynomial time. -/
structure RunsObf {r b : α → ℕ} (e : α → Unif.Tree) (O : ∀ a, Obf (l a) (s a) (r a) (b a)) : Prop where
  coins : PTime e r
  text : PTime e b
  obf : PTime (ext e fun a => Desc (l a) (s a) × V (r a)) fun p => (O p.1).obf p.2
  eval : PTime (ext e fun a => V (b a) × V (l a)) fun p => (O p.1).eval p.2

theorem RunsObf.pull {α' : Type} {e' : α' → Unif.Tree} {r b : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)}
    (h : RunsObf e O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : RunsObf e' fun a => O (φ a) :=
  ⟨h.coins.pull φ hφ, h.text.pull φ hφ, ptime_along h.obf φ hφ, ptime_along h.eval φ hφ⟩

/-- With the coins ρ, the obfuscation of some circuit gives a wrong value somewhere. -/
def ErrsWith {l s r b : ℕ} (O : Obf l s r b) (ρ : V r) : Prop :=
  ∃ c x, O.eval (O.obf (c, ρ), x) ≠ Notions.Description.run (n := l) (s := s) (m := s) c x

namespace Obfuscation

/-- The obfuscator O with its coins and its output padded to the length L. -/
def padded {l s r b : ℕ} (L : ℕ) (O : Obf l s r b) : Obf l s L L where
  obf x := prefixOf L (List.ofFn (O.obf (x.1, prefixOf r (List.ofFn x.2))))
  eval x := O.eval (prefixOf b (List.ofFn x.1), x.2)

theorem padded_correct {l s r b L : ℕ} {O : Obf l s r b} (h : O.Errs 0) (le : b ≤ L) (ρ : V L) :
    ¬ErrsWith (padded L O) ρ := fun ⟨c, x, wrong⟩ => wrong (by
  simp only [padded, prefixOf_prefixOf le]
  exact funext (h.eq c _ x))

theorem law_padded {l s r b L : ℕ} (O : Obf l s r b) (le : r ≤ L) (c : Desc l s) :
    (law fun ρ => (padded L O).obf (c, ρ)) = (law fun ρ => O.obf (c, ρ)).map fun t => prefixOf L (List.ofFn t) :=
  law_comp (law_prefixOf le) fun ρ => prefixOf L (List.ofFn (O.obf (c, ρ)))

/-- Draw a string y, and output it together with the obfuscation by `O y`. -/
def drawing {l s w r b : ℕ} (O : V w → Obf l s r b) : Obf l s (w + r) (w + b) where
  obf x := Fin.append (Pke.left x.2) ((O (Pke.left x.2)).obf (x.1, Pke.right x.2))
  eval x := (O (Pke.left x.1)).eval (Pke.right x.1, x.2)

/-- It errs only if the string is bad. -/
theorem drawing_errs {l s w r b : ℕ} {O : V w → Obf l s r b} {good : V w → Prop}
    (h : ∀ y, good y → ∀ ρ, ¬ErrsWith (O y) ρ) :
    (unif _).pr (ErrsWith (drawing O)) ≤ (unif (V w)).pr fun y => ¬good y := by
  rw [← pr_of_unif (f := (Pke.left : V (w + r) → _)) (law_restrict (Fin.castAdd_injective ..))]
  exact Law.pr_mono _ fun ρ ⟨c, x, wrong⟩ good =>
    h _ good (Pke.right ρ) ⟨c, x, by simpa only [drawing, left_append, right_append] using wrong⟩

theorem law_drawing {l s w r b : ℕ} (O : V w → Obf l s r b) (c : Desc l s) : (law fun ρ => (drawing O).obf (c, ρ)) =
    (unif (V w)).bind fun y => (law fun ρ => (O y).obf (c, ρ)).map (Fin.append y) :=
  (law_equiv (Fin.appendEquiv w r).symm fun q => Fin.append q.1 ((O q.1).obf (c, q.2))).trans (law_prod _)

variable {w : α → ℕ} {Q good : (Σ a, V (w a)) → Prop}

/-- The reduction draws the string too. It does not have to check that the string is good. -/
theorem drawing_hides [HasInput α] {r b : α → ℕ} {O : ∀ a, V (w a) → Obf (l a) (s a) (r a) (b a)}
    (h : HidesCircuits (sub (ext e fun a => V (w a)) good) fun p => O p.1.1 p.1.2)
    (rare : Negligible e fun a => (unif (V (w a))).pr fun y => ¬good ⟨a, y⟩) (hw : PTime e w) (hb : PTime e b) :
    HidesCircuits e fun a => drawing (O a) := by
  refine Secure.congr (Secure.bind_unless (Ξ := fun p => V (w p.1.1))
    (μ := fun p y => (law fun ρ => (O p.1.1 y).obf (p.1.2.1, ρ)).map (Fin.append y))
    (ν := fun p y => (law fun ρ => (O p.1.1 y).obf (p.1.2.2, ρ)).map (Fin.append y))
    (fun q => good ⟨q.1.1.1, q.2⟩) rare.weaken.restrict ?_) (fun _ => law_drawing ..) fun _ => law_drawing ..
  exact Secure.through h (fun q => ⟨⟨⟨⟨q.1.1.1.1, q.1.2⟩, q.2⟩, q.1.1.1.2⟩, q.1.1.2⟩) (fun q => Fin.append q.1.2)
    (fun _ => rfl) (fun _ => rfl) ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)

/-- **No setup is needed.** An obfuscator with a public string gives one without. It errs only if its string is bad, and
it is secure wherever bad strings are negligible and the obfuscators for the good ones are secure. -/
theorem exists_without_setup {r b : {p // Q p} → ℕ} {O : ∀ p : {p // Q p}, Obf (l p.1.1) (s p.1.1) (r p) (b p)}
    (runs : RunsObf (sub (ext e fun a => V (w a)) Q) O) (hw : PTime e w) (hs : PTime e s)
    (test : PDec (ext e fun a => V (w a)) Q) (passes : ∀ {p}, good p → Q p) :
    ∃ (r' b' : α → ℕ) (O' : ∀ a, Obf (l a) (s a) (r' a) (b' a)), RunsObf e O' ∧
      (∀ a, (∀ y (ok : good ⟨a, y⟩), (O ⟨⟨a, y⟩, passes ok⟩).Errs 0) →
        (unif _).pr (ErrsWith (O' a)) ≤ (unif (V (w a))).pr fun y => ¬good ⟨a, y⟩) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (Negligible e' fun x => (unif (V (w (ψ x)))).pr fun y => ¬good ⟨ψ x, y⟩) →
        (HidesCircuits (sub (ext e' fun x => V (w (ψ x))) fun p => good ⟨ψ p.1, p.2⟩)
          fun p => O ⟨⟨ψ p.1.1, p.1.2⟩, passes p.2⟩) → HidesCircuits e' fun x => O' (ψ x) := by
  classical
  obtain ⟨hr, hb, _, _⟩ := runs
  obtain ⟨L, hL, long⟩ := exists_common_length hw (hr.addNat hb).pbound
  -- Pad to the common length L, and output zeros if the test fails.
  obtain ⟨obf, hobf, obf_eq, -⟩ := ptime_or_zero (X := fun p => Desc (l p.1) (s p.1) × V (L p.1))
    (Y := fun p => V (L p.1)) (fun p => (padded (L p.1.1) (O p)).obf) test (by unfold padded prefixOf; ptime)
  obtain ⟨eval, heval, eval_eq, -⟩ := ptime_or_zero (X := fun p => V (L p.1) × V (l p.1))
    (Y := fun p => V (s p.1)) (fun p => (padded (L p.1.1) (O p)).eval) test (by unfold padded prefixOf; ptime)
  let O' (a) (y : V (w a)) : Obf (l a) (s a) (L a) (L a) := ⟨obf ⟨a, y⟩, eval ⟨a, y⟩⟩
  have eq (a y) (pass : Q ⟨a, y⟩) : O' a y = padded (L a) (O ⟨⟨a, y⟩, pass⟩) :=
    congrArg₂ Obf.mk (obf_eq _ pass) (eval_eq _ pass)
  refine ⟨_, _, fun a => drawing (O' a),
    ⟨hw.addNat hL, hw.addNat hL, by unfold drawing O' Pke.left Pke.right; ptime,
      by unfold drawing O' Pke.left Pke.right; ptime⟩,
    fun a correct => drawing_errs fun y ok => ?_, fun {γ _ e'} ψ hψ rare hides => ?_⟩
  · rw [eq a y (passes ok)]
    exact padded_correct (correct _ ok) ((Nat.le_add_left ..).trans (long ⟨_, passes ok⟩))
  have same (a y) (pass : Q ⟨a, y⟩) (c) : (law fun ρ => (O' a y).obf (c, ρ)) =
      (law fun ρ => (O ⟨⟨a, y⟩, pass⟩).obf (c, ρ)).map fun t => prefixOf (L a) (List.ofFn t) := by
    rw [eq a y pass]
    exact law_padded _ ((Nat.le_add_right ..).trans (long ⟨_, pass⟩)) c
  have length := hL.pull ψ hψ
  have : PTime (sub (ext e' fun x => V (w (ψ x))) fun p => good ⟨ψ p.1, p.2⟩)
    fun p => b ⟨⟨ψ p.1.1, p.1.2⟩, passes p.2⟩ := hb.pull _ ((hψ.ext_map fun a => V (w a)).pull _ ptree_sub)
  have hidden : HidesCircuits (sub (ext e' fun x => V (w (ψ x))) fun p => good ⟨ψ p.1, p.2⟩)
      fun p => O' (ψ p.1.1) p.1.2 :=
    Secure.congr (Secure.map hides (fun q t => prefixOf (L (ψ q.1.1.1.1)) (List.ofFn t)) (by unfold prefixOf; ptime))
      (fun _ => same ..) fun _ => same ..
  exact drawing_hides (O := fun x => O' (ψ x)) hidden rare (hw.pull ψ hψ) length

end Obfuscation
end NoAdvice
