import Vrf.Nizk.Witness.Linear
import Vrf.Nizk.Proof.Inline
import Vrf.Nizk.Statement.Sum
/-! # Statements that fix the hosts of the game hops and the systems built from others -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common Vrf.Nizk.System
section
variable {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
/-- Which answers are good, what is noted, what the strict host refuses, and which calls the marks count. -/
def HopsAt : Prop := ∀ (s s' : S) (π π' : P) (g : G) (z : Z) (w : W) (L : List S) (y : Option W) (o : G → Bool),
  let T := Trier RG V S W P K
  let check : T _ := call (Try.check s π); let check' : T _ := call (Try.check s' π'); let sim : T _ := call (Try.simulate s')
  (Γ.Good L s (false, y) ∧ (Γ.Good L s (true, y) ↔ (∃ x ∈ L, Γ.same x s) ∨ ∃ w ∈ y, rel s w)) ∧
  noted (check >>= fun _ => sim >>= fun _ => check') =
    (check >>= fun r => sim >>= fun _ => (fun r' => (r', [((s', π'), r'), ((s, π), r)])) <$> check') ∧
  Γ.strict check = (fun r => if Γ.Good [] s r then r else (false, none)) <$> check ∧
  Γ.strict (sim >>= fun _ => check) = (sim >>= fun _ => (fun r => if Γ.Good [s'] s r then r else (false, none)) <$> check) ∧
  (checks [(s, π), (s', π')] : T _) = (check >>= fun r => (fun r' => [r, r']) <$> check') ∧
  (Γ.verdicts [(s, π), (s', π')] : World RG V _) = (own (Γ.verify s π) >>= fun r => (fun r' => [r, r']) <$> own (Γ.verify s' π')) ∧
  [Ask.other g, .hash z, .prove s w].map (fun c => (c.others o, c.oracle o)) = [(o g, o g), (false, true), (false, false)] ∧
  [Try.other g, .hash z, .simulate s, .check s π, .guesses].map (fun c => (c.others o, c.oracle o)) =
    [(o g, o g), (false, true), (false, false), (false, false), (false, false)] ∧
  Trier.Quiet (call (Try.other g) >>= fun _ => call (Try.hash z) >>= fun _ => sim >>= fun _ => check : T _) ∧
  ¬ Trier.Quiet (call Try.guesses : T _)
/-- The verifier on a list, run through queries or as checks, with its counts. -/
def ListsAt : Prop := ∀ l : List (S × P), (own (Γ.verifyAll l) : World RG V _) = Γ.verdicts l ∧
  (checks l : Trier RG V S W P K _).Fits 0 0 l.length ∧ Γ.real (Ask.own (Γ.verifyAll l)) = Γ.verdicts (RG := RG) l ∧
  ∀ t np nv ns, Γ.Lawful t np nv ns → (Ask.own (Γ.verifyAll l) : Asker RG V S W P _).Fits (nv * l.length) 0
/-- A system that is pulled back, or placed among more oracles, runs the code of Γ and keeps its rules. -/
def MovedAt : Prop :=
  (∀ (S' W' K' : Type) (rel' : S' → W' → Prop) (φ : Hom rel' rel) (key : W' → K') cut, let Γ' := Γ.comap φ key cut
    Γ'.once = Γ.once ∧ Γ'.secret = key ∧ (∀ s s', Γ'.same s s' ↔ Γ.same (φ.f s) (φ.f s')) ∧
    (∀ s w, Γ'.prove s w = Γ.prove (φ.f s) (φ.wit s w)) ∧ (∀ s, Γ'.verify s = Γ.verify (φ.f s) ∧ Γ'.simulate s = Γ.simulate (φ.f s)) ∧
    (∀ u z x, x ∈ Γ'.guess u z ↔ ∃ y ∈ Γ.guess u z, φ.back y.1 = some x.1 ∧ cut x.1 y.2 = x.2) ∧
    ∀ L s π w, Γ'.extract L s π = some w ↔ ∃ y ∈ Γ.extract L (φ.f s) π, rel (φ.f s) y ∧ φ.fro s y = w) ∧
  ∀ (Z' : Type) (V' : Z' → Type) (ι : Into V V'), let Γ' := Γ.along ι
    Γ'.once = Γ.once ∧ Γ'.secret = Γ.secret ∧ Γ'.same = Γ.same ∧
    (∀ s w, Γ'.prove s w = ι.up (Γ.prove s w)) ∧ (∀ s π, Γ'.verify s π = ι.up (Γ.verify s π)) ∧
    (∀ s u, Γ'.simulate s u = ι.up (Γ.simulate s u)) ∧ (∀ z, ι.up (call z) = ι.m z <$> call (ι.e z)) ∧ ∀ u L,
      (∀ z v, Γ'.guess u ⟨ι.e z, v⟩ = Γ.guess u ⟨z, ι.m z v⟩ ∧ ι.log (⟨ι.e z, v⟩ :: L) = ⟨z, ι.m z v⟩ :: ι.log L) ∧
      (∀ (y : ι.Rest) v, Γ'.guess u ⟨y, v⟩ = [] ∧ ι.log (⟨y, v⟩ :: L) = ι.log L) ∧ Γ'.extract L = Γ.extract (ι.log L)
/-- The extractor that ignores the queries and searches for a witness. -/
def searching : System rel V P K := { Γ with extract := fun _ s _ => solve rel s }
end
def Hops : Prop := ∀ (G S W Z P K : Type) (RG : G → Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K),
  HopsAt (RG := RG) Γ ∧ ListsAt (RG := RG) Γ
/-- Side by side, each part runs its own code. One part that allows one witness only imposes the rule on all. -/
def Parts : Prop := ∀ (I : Type) (S W Z P K : I → Type) (V : (i : I) → Z i → Type) (rel : (i : I) → S i → W i → Prop)
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) i s, ((pi Γ).once ↔ ∃ i, (Γ i).once) ∧
  (∀ s', (pi Γ).same ⟨i, s⟩ ⟨i, s'⟩ ↔ (Γ i).same s s') ∧ (∀ j s', j ≠ i → ¬ (pi Γ).same ⟨i, s⟩ ⟨j, s'⟩) ∧
  (∀ w, (pi Γ).prove ⟨i, s⟩ ⟨i, w⟩ = Option.map (Sigma.mk i) <$> (part V i).up ((Γ i).prove s w) ∧
    (pi Γ).secret ⟨i, w⟩ = ⟨i, (Γ i).secret w⟩) ∧
  (∀ π L, (pi Γ).verify ⟨i, s⟩ ⟨i, π⟩ = (part V i).up ((Γ i).verify s π) ∧
    (pi Γ).extract L ⟨i, s⟩ ⟨i, π⟩ = ((Γ i).extract ((part V i).log L) s π).map (Sigma.mk i)) ∧
  (∀ j π, j ≠ i → (pi Γ).verify ⟨i, s⟩ ⟨j, π⟩ = pure false) ∧
  (∀ u, Prod.fst <$> (pi Γ).simulate ⟨i, s⟩ u = (·.1.map (Sigma.mk i)) <$> (part V i).up ((Γ i).simulate s (u i))) ∧
  ∀ u z v, (pi Γ).guess u ⟨⟨i, z⟩, v⟩ = ((Γ i).guess (u i) ⟨z, v⟩).map fun g => (⟨i, g.1⟩, ⟨i, g.2⟩)
def Built : Prop := (∀ (S W Z P K : Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K), MovedAt Γ) ∧ Parts
/-- With an extractor that searches, extraction says no more than soundness beside simulated proofs. -/
def Search : Prop := ∀ (G S W Z P K α : Type) (RG : G → Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K)
  (E : Env (G ⊕ Z) (Two RG V)) (X : Trier RG V S W P K α), (searching Γ).simExt E (blind X) = (searching Γ).simSound E X

theorem hops : Hops := fun G S W Z P K RG V rel Γ => ⟨fun s s' π π' g z w L y o => by
  refine ⟨⟨nofun, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    fun h => nomatch h.1⟩
  · simp [Good, Fresh, imp_iff_not_or]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [verdicts], fun l => ⟨Γ.own_verifyAll l, .checks l, by simp [real, real_own, own_verifyAll],
    fun _ _ _ _ h => Ask.own_fits (h.verifyAll l)⟩⟩
theorem entry_e {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ι : Into V V') (z v) : ι.entry ⟨ι.e z, v⟩ = some ⟨z, ι.m z v⟩ := by
  have h : ∃ x, ι.e x = ι.e z := ⟨z, rfl⟩
  have k : ∀ x : {x // ι.e x = ι.e z}, (⟨x.1, ι.at' x v⟩ : Σ z, V z) = ⟨z, ι.m z v⟩ := fun ⟨x, e⟩ => by
    obtain rfl := ι.inj e; rfl
  simp only [Into.entry, Into.split, dif_pos h, Sum.getLeft?_inl, Option.map_some, k]
theorem entry_rest {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ι : Into V V') (y : ι.Rest) (v) : ι.entry ⟨y, v⟩ = none := by
  have h : ¬ ∃ x, ι.e x = y := fun ⟨x, e⟩ => y.2 x e
  simp only [Into.entry, Into.split, dif_neg h, Sum.getLeft?_inr, Option.map_none]
theorem built : Built := by
  refine ⟨fun S W Z P K V rel Γ => ⟨fun S' W' K' rel' φ key cut => ⟨rfl, rfl, fun _ _ => .rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun u z x => ?_,
    fun L s π w => ?_⟩, fun Z' V' ι => ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun z => via_call _ _, fun u L =>
      ⟨fun z v => ?_, fun y v => ?_, rfl⟩⟩⟩, fun I S W Z P K V rel Γ i s => ⟨.rfl, fun s' => ?_, fun j s' n => ?_, fun w => ⟨?_, rfl⟩,
      fun π L => ?_, fun j π n => ?_, fun u => Functor.map_map .., fun _ _ _ => rfl⟩⟩
  · obtain ⟨a, b⟩ := x
    simp [comap, Hom.list]
  · simp [comap, Hom.out, Option.bind_eq_some_iff]
  · simp [along, Into.log, entry_e]
  · simp [along, Into.log, entry_rest]
  · simp [System.pi, pick]
  · simp [System.pi, pick, n.symm]
  · simp [System.pi, pick]
  · simp [System.pi, pick]
  · simp [System.pi, pick, n]
theorem search : Search := fun G S W Z P K α RG V rel Γ E X => by
  rw [simSound, ← watch_lied, simExt]
  refine congrArg E.Pr (map_congr_leaves (leaves_serve (Inv := fun t : (searching Γ).State => t.failed = t.lied)
    (fun c t h => ?_) _ rfl) fun _ h => h)
  have k := (searching Γ).step (RG := RG) true c t
  cases c with
  | other g => exact leaves_mono k fun _ k => k ▸ h
  | hash z => exact leaves_mono k fun _ k => k.2.2.2.1 ▸ k.2.2.1 ▸ h
  | simulate s => exact leaves_mono k fun _ k => k.2.2.2 ▸ k.2.2.1 ▸ h
  | check s π => exact Hop.leaves_map _ fun _ => congrArg₂ Or h (congrArg (_ ∧ ¬ ·) (propext solve_iff))
  | guesses => exact h
end Vrf.Nizk.Witness
