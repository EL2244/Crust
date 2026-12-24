import Vrf.Transparency.Quantum.Statement.Tested
import Vrf.Transparency.Statement.Joined
/-! # Several shapes of statement against quantum queries

The system is `joined A`, with hashes of its own for each shape. The adversary against one shape runs the others itself. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Function
variable {S W I G α : Type} {rel : S → W → Prop} {RG : G → Type}

/-- A simulator for each shape. -/
abbrev Testers (A : I → Piece rel) := (i : I) → Tester (A i).St W (A i).P (A i).V
/-- A statement of no listed shape gets no proof. -/
def Testers.orIdle {A : I → Piece rel} (T : Testers A) : Testers (orIdle A)
  | some i => T i
  | none => ⟨Unit, (), fun _ u => pure (none, u), fun _ _ => none, fun _ _ _ => none⟩
section
variable (A : I → Piece rel) (T : Testers A) (at' : S → Σ i, (A i).St)
abbrev Hash (A : I → Piece rel) := All fun i => (A i).V
/-- Each shape keeps its own state. A guess counts for the statement that the shape serves. -/
def Testers.pi : Tester S W (Σ i, (A i).P) (Hash A) where
  σ := (i : I) → (T i).σ
  start i := (T i).start
  simulate s u := (fun r => (r.1.map (Sigma.mk _), update u _ r.2)) <$> (part _ (at' s).1).up ((T _).simulate (at' s).2 (u _))
  guess u z := ((T z.1).guess (u z.1) z.2).bind fun x =>
    if at' ((A z.1).claim x.1) = ⟨z.1, x.1⟩ then some ((A z.1).claim x.1, ((A z.1).turn x.1).symm x.2) else none
  set u right z := (T z.1).set (u z.1) right z.2
variable (wit : S → Option W) (i : I)
/-- The witnesses for the shape `i`. -/
def witAt (t : (A i).St) : Option W := if at' ((A i).claim t) = ⟨i, t⟩ then (wit ((A i).claim t)).map ((A i).turn t) else none
abbrev Rest (RG : G → Type) := Two RG (Into.Rest.Val (part (fun i => (A i).V) i))
/-- Code on all hashes, run by the adversary against the shape `i`. -/
def through (p : Prog _ (Hash A) α) : Asker (Rest A i RG) (A i).V (A i).St Unit (A i).P α :=
  p.via ((part _ i).hash (fun z => call (Ask.hash z)) fun y => call (Ask.other (Sum.inr y)))
/-- The shapes in `J` are simulated, requests for the shape `i` are passed on, and the other shapes are proved. -/
def asks (J : Finset I) : (c : Ask G (Σ i, (A i).Z) S Unit) → (T.pi A at').σ × List S →
    Asker (Rest A i RG) (A i).V (A i).St Unit (A i).P (c.Reply RG (Hash A) (Σ i, (A i).P) × (T.pi A at').σ × List S)
  | .other g, u => (·, u) <$> call (Ask.other (Sum.inl g))
  | .hash z, u => (·, u) <$> through A i (if z.1 ∈ J then
      (T.pi A at').answer u.1 (((T.pi A at').guess u.1 z).any fun x => x.1 ∈ u.2 ∧ wit x.1 = some x.2) z else call z)
  | .prove s _, u => (wit s).elim (pure (none, u)) fun w => match pick i (at' s) with
    | some t => (fun π => (π.map (Sigma.mk i), u.1, s :: u.2)) <$> call (Ask.prove t ())
    | none => if (at' s).1 ∈ J then (fun r => (r.1, r.2, s :: u.2)) <$> through A i ((T.pi A at').simulate s u.1) else
      (fun π => (π.map (Sigma.mk _), u.1, s :: u.2)) <$> through A i ((part _ _).up ((A _).Γ.prove (at' s).2 ((A _).turn (at' s).2 w)))
/-- Against hiding of the shape `i`. -/
def against (J : Finset I) (B : Asker RG (Hash A) S Unit (Σ i, (A i).P) α) : Asker (Rest A i RG) (A i).V (A i).St Unit (A i).P α :=
  Prod.fst <$> B.serve (asks A T at' wit i J) ((T.pi A at').start, [])
/-- Against soundness of the shape `i`: the claim if it has that shape, and else `d`. -/
def claimant (d : (A i).St × (A i).P) (B : World RG (Hash A) (S × Σ i, (A i).P)) : World (Rest A i RG) (A i).V ((A i).St × (A i).P) :=
  (part _ i).world ((fun x => (((pick i (at' x.1)).bind fun t => (pick i x.2).map (t, ·))).getD d) <$> B)
/-- The hashes of the other shapes are random, beside the side world. -/
abbrev around (E : Env G RG) := beside (beside E (.random fun y : (part (fun i => (A i).V) i).Rest => (A y.1.1).law y.1.2)) (.random (A i).law)
end
/-- The simulator of the joined system. -/
def joinedTester (A : I → Piece rel) (T : Testers A) := T.orIdle.pi (orIdle A) (place A)

/-- **The errors add up,** each at the adversary against its shape. The earlier shapes are simulated, and the later ones are real. -/
def JoinAdds : Prop := ∀ (S W I G : Type) [Fintype I] [LinearOrder (Option I)] (rel : S → W → Prop) (RG : G → Type) (A : I → Piece rel)
  (T : Testers A) (E : Env G RG), let E' := beside E (.random (joinedLaw A))
  (∀ wit B, gap (joined A) (joinedTester A T) E' wit B ≤ ∑ i, gap (A i).Γ (T i) (around (orIdle A) (some i) E)
    (witAt (orIdle A) (place A) wit (some i)) (against (orIdle A) T.orIdle (place A) wit (some i) {j | j < some i} B)) ∧
  ∀ B (d : (i : I) → (A i).St × (A i).P), (joined A).sound E' B ≤ ∑ i, (A i).Γ.sound (around (orIdle A) (some i) E) (claimant (orIdle A) (place A) (some i) (d i) B)
/-- These adversaries keep the counts. Their calls to the hashes of other shapes do not count. -/
def JoinLifts : Prop := ∀ (S W I G α : Type) (rel : S → W → Prop) (RG : G → Type) (A : I → Piece rel) (T : Testers A) at' i q d h,
  (∀ g, Nonempty (RG g)) → (∀ i z, Nonempty ((A i).V z)) →
  (∀ wit J (B : Asker RG _ S Unit _ α) n, Vole.Plays 1 q d h n B → Vole.Plays 1 q d h n (against A T at' wit i J B)) ∧
  ∀ a x (B : World RG _ _), Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
    Counted (Sum.elim (Sum.elim a Qrom.all) Qrom.all) Sum.isRight 1 q d h (claimant A at' i x B)
/-- So the bounds pass to the joined system, on finitely many points. -/
def Joins : Prop := ∀ (S W I : Type) [Fintype I] (rel : S → W → Prop) (A : I → Piece rel) (T : Testers A),
  (∀ i, Finite (A i).Z ∧ ∀ z, Finite ((A i).V z)) →
  (∀ ε : I → ℕ → ℕ → ℕ → ℝ, (∀ i q d h, 0 ≤ ε i q d h) → (∀ i, Sound (A i).Γ (.random (A i).law) (ε i)) →
    Sound (joined A) (.random (joinedLaw A)) fun q d h => ∑ i, ε i q d h) ∧
  (∀ ε : I → ℕ → ℕ → ℕ → ℕ → ℝ, (∀ i, Hides (A i).Γ (T i) (.random (A i).law) false (ε i)) →
    ∀ keep, Hides (joined A) (joinedTester A T) (.random (joinedLaw A)) keep fun q d h n => ∑ i, ε i q d h n) ∧
  ∀ np nv ns, (∀ i, Lawful (A i).Γ (T i) np nv ns) → Lawful (joined A) (joinedTester A T) np nv ns
end Vrf.Transparency.Post
