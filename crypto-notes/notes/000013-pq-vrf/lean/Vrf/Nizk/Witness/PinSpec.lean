import Vrf.Nizk.Witness.Spec
import Vrf.Nizk.Statement.Sum
/-! # Statements that fix each game and each count -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common Vrf.Nizk.System
section
variable {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (E : Env (G ⊕ Z) (Two RG V))
/-- Which requests are served, in both worlds. -/
def RequestsAt : Prop := ∀ s w s' w', let two : Asker RG V S W P _ := call (Ask.prove s w) >>= fun _ => call (Ask.prove s' w')
  (¬ rel s w → Γ.real (RG := RG) (call (Ask.prove s w)) = pure none ∧ Γ.forget (RG := RG) (call (Ask.prove s w)) = pure (none, [])) ∧
  (rel s w → rel s' w' → if Γ.once ∧ Γ.same s s' ∧ (s, w) ≠ (s', w') then
    Γ.real two = (fun _ => none) <$> own (Γ.prove s w) ∧ Γ.forget two = (fun _ => (none, [(s, w)])) <$> call (Try.simulate s) else
    Γ.real two = (own (Γ.prove s w) >>= fun _ => own (Γ.prove s' w')) ∧
    Γ.forget two = call (Try.simulate s) >>= fun _ => (·, [(s', w'), (s, w)]) <$> call (Try.simulate s'))
/-- Which checks count. -/
def ChecksAt : Prop := ∀ s s' (π : P), let A := accepting Γ
  let sim : Trier RG V S W P K _ := call (Try.simulate s'); let check (s : S) : Trier RG V S W P K _ := call (Try.check s π)
  (Γ.same s' s → Γ.simSound E (sim >>= fun _ => check s) = 0 ∧ Γ.simExt E (sim >>= fun _ => check s) = 0) ∧
  ((¬ ∃ w, rel s w) → (¬ Γ.same s' s → A.simSound E (sim >>= fun _ => check s) = 1 ∧ A.simExt E (sim >>= fun _ => check s) = 1) ∧
    A.simSound E (check s >>= fun _ => sim) = 1 ∧ A.simExt E (check s >>= fun _ => sim) = 1 ∧
    A.simSound E (check s >>= fun _ => check s') = 1 ∧ A.simExt E (check s >>= fun _ => check s') = 1) ∧
  ((∃ w, rel s w) → A.simSound E (check s) = 0 ∧ A.sound E (pure (s, π)) = 0) ∧
  (refusing Γ).simExt E (check s) = 0 ∧ (refusing Γ).simSound E (check s) = 0 ∧ (refusing Γ).sound E (pure (s, π)) = 0 ∧
  (∀ w, ¬ rel s w → Γ.incomplete E (pure (s, w)) = 0) ∧ ∀ B, Γ.zk E (Not <$> B) = Γ.zk E B
/-- Each kind of call is counted once, and other calls and the guesses are free. -/
def CountsAt : Prop := ∀ (g : G) (z : Z) (_ : RG g) (_ : V z) (s : S) (w : W) (π : P),
  let A : Asker RG V S W P _ := call (Ask.other g) >>= fun _ => call (Ask.hash z) >>= fun _ => call (Ask.prove s w)
  let X : Trier RG V S W P K _ := call (Try.other g) >>= fun _ => call Try.guesses >>= fun _ => call (Try.hash z) >>=
    fun _ => call (Try.simulate s) >>= fun _ => call (Try.check s π)
  let B : World RG V _ := call (Sum.inl g) >>= fun a => (a, ·) <$> call (Sum.inr z)
  (∀ q n, A.Fits q n ↔ 1 ≤ q ∧ 1 ≤ n) ∧ (∀ q n m, X.Fits q n m ↔ 1 ≤ q ∧ 1 ≤ n ∧ 1 ≤ m) ∧ ∀ (E : Env G RG) ν,
    (∀ ε, (Γ.Sound ν ε → ∀ f, Γ.sound (rom E ν) (f <$> B) ≤ ε 1) ∧ (Γ.Complete ν ε → ∀ f, Γ.incomplete (rom E ν) (f <$> B) ≤ ε 1)) ∧
    (∀ ε, Γ.Hides ν ε → ∀ f, Γ.slack (rom E ν) (f <$> A) ≤ ε 1 1) ∧
    ∀ ε, (Γ.SimSound ν ε → Γ.simSound (rom E ν) X ≤ ε 1 1 1) ∧ (Γ.Extracts ν ε → Γ.simExt (rom E ν) X ≤ ε 1 1 1)
/-- The simulator keeps its state, and the guesses read the last one. -/
def StateAt : Prop := ∀ watch, (∀ s s', (fun r => (r.1, r.2.sim)) <$> Γ.ideal (RG := RG) watch (call (Try.simulate s) >>= fun _ =>
    call (Try.simulate s')) = own (Γ.simulate s Γ.start >>= fun r => Γ.simulate s' r.2)) ∧
  ∀ X : Trier RG V S W P K Unit, Prod.fst <$> Γ.ideal watch (X >>= fun _ => call Try.guesses) =
    (fun r => r.2.asked.flatMap (Γ.guess r.2.sim)) <$> Γ.ideal watch X
end
def Pins : Prop := ∀ (G S W Z P K : Type) (RG : G → Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K)
  (E : Env (G ⊕ Z) (Two RG V)), RequestsAt (RG := RG) Γ ∧ ChecksAt Γ E ∧ CountsAt (RG := RG) Γ ∧ StateAt (RG := RG) Γ

/-- A system that accepts all. Queries are witnesses, the extractor returns the newest query in its list, and a query is a
guess for the statement `s₀`. The verifier asks `v`, the simulator asks `u`, and `p` programs all points. -/
def reader {S W : Type} (rel : S → W → Prop) (s₀ : S) (v u : Option W) (p : Bool) : System rel (fun _ : W => Unit) Unit W where
  prove _ _ := pure none
  verify _ _ := (fun _ => true) <$> v.elim (pure ()) call
  once := False
  σ := Unit
  start := ()
  set _ _ := if p then some () else none
  simulate _ _ := (fun _ => (none, ())) <$> u.elim (pure ()) call
  secret := id
  guess _ x := [(s₀, x.1)]
  extract L _ _ := L.head?.map (·.1)
/-- What the extractor reads, and what counts as a guess. -/
def Lists : Prop := ∀ (G S W : Type) (RG : G → Type) (rel : S → W → Prop) (E : Env (G ⊕ W) (Two RG fun _ => Unit)) s s' w w',
  rel s w → rel s' w → s' ≠ s → w' ≠ w → let R := reader rel s; let T := Trier RG (fun _ : W => Unit) S W Unit W; let A := Asker RG (fun _ : W => Unit) S W Unit
  let check : T _ := call (Try.check s ()); let hash : T _ := call (Try.hash w)
  let sim : T _ := call (Try.simulate s'); let guesses : T _ := call Try.guesses
  let prove (s : S) : A (Option Unit) := call (Ask.prove s w); let ask (w : W) : A Unit := call (Ask.hash w)
  (R none none false).simExt E check = 1 ∧ (R none none false).simExt E (hash >>= fun _ => check) = 0 ∧
  (R (some w) none false).simExt E check = 0 ∧ (R none (some w) false).simExt E (sim >>= fun _ => check) = 0 ∧
  (R none none false).simExt E (hash >>= fun _ => sim >>= fun _ => check) = 0 ∧
  (R none none true).simExt E (hash >>= fun _ => check) = 1 ∧
  (R none none false).ext E (pure (s, ())) = 1 ∧ (R none none false).ext E ((fun _ => (s, ())) <$> call (Sum.inr w)) = 0 ∧
  (∀ p, Leaves (·.1 = [(s, w)]) ((R none none p).ideal true (hash >>= fun _ => guesses)) ∧
    Leaves (·.1 = [(s, w)]) ((R (some w) none p).ideal true (check >>= fun _ => guesses)) ∧
    Leaves (·.1 = []) ((R none (some w) p).ideal true (sim >>= fun _ => guesses)) ∧
    Leaves (·.1 = []) ((R none none p).ideal false (hash >>= fun _ => guesses)) ∧
    Leaves (·.1 = (true, none)) ((R (some w) none p).ideal false check)) ∧
  (∀ B ∈ [prove s >>= fun _ => ask w, ask w >>= fun _ => (fun _ => ()) <$> prove s],
    (R none none false).hit E B = 1 ∧ (R none none false).slack E ((fun _ => False) <$> B) = -1) ∧
  ∀ B ∈ [ask w, prove s' >>= fun _ => ask w, prove s >>= fun _ => ask w'],
    (R none none false).hit E B = 0 ∧ (R none none false).slack E ((fun _ => False) <$> B) = 0
/-- Each clause of `Lawful` can fail. -/
def Unlawful : Prop := ∀ (S W : Type) (rel : S → W → Prop) (s : S) (w : W) t np nv ns, let R := reader rel s
  ((R (some w) (some w) false).Lawful t np nv ns ↔ 1 ≤ t ∧ 1 ≤ nv ∧ 1 ≤ ns) ∧ ¬ (R none none true).Lawful t np nv ns ∧
  ¬ (tag rel Unit).Lawful t 0 nv ns ∧
  ¬ Lawful (rel := rel) { R none none false with verify := fun _ _ => sample (unif Bool) } t np nv ns ∧
  ¬ Lawful (rel := rel) { R none none false with same := fun _ _ => False } t np nv ns
def Inhabits : Prop := ∀ (G S W Z P K α : Type) (RG : G → Type) (V : Z → Type) (rel : S → W → Prop) [Nonempty α] [Nonempty K],
  Nonempty (World RG V α) ∧ Nonempty (Asker RG V S W P α) ∧ Nonempty (Trier RG V S W P K α) ∧ Nonempty (System rel V P K) ∧
  (∀ Γ : System rel V P K, Nonempty Γ.State) ∧ Nonempty (Hom rel rel) ∧ Nonempty (Into V V) ∧
  ((∀ g, Nonempty (RG g)) → Nonempty (Env G RG))
end Vrf.Nizk.Witness
