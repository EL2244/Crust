import Vrf.Transparency.Quantum.Statement.Hidden
import Vrf.Transparency.Quantum.Statement.Join
import Vrf.Transparency.Quantum.Statement.Links
import Vrf.Transparency.Quantum.Statement.TreeHash
/-! # Pins for the reductions against quantum queries, on all attackers -/
noncomputable section
namespace Vrf.Transparency.Post.Reductions
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom
section
open Labelling
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ} (L : Labelling R U Y Key Pub)
  {rel : S → Key × Key → Prop} (T : Tester S (Key × Key) P V)
/-- Pin: the distinguisher for a generation runs the front on its back, and gives the verdict. -/
theorem teller_pin (two : Bool) (t : ℕ) :
    (∀ F : Front R X U Y Key Pub V P S N α, Post.teller L T two t F =
      Prod.fst <$> F.serve (Post.back L T two t) (⟨fun _ => none, fun _ => none, fun _ => [], []⟩, T.start, [])) ∧
    (∀ (s : Held X Y Key Pub N) j k, (isKey t s j k : Prober _ (Hashes R X U V) X Y Key Pub Bool) =
      match s.keys j with
      | some k₀ => pure (k₀.1 = k)
      | none => if s.fakes j = none ∧ j = t then call (Sum.inr k) else pure false) ∧
    Post.back (X := X) (N := N) L T two t = fun
      | .pass (.inl c), s => (·, s) <$> call (Sum.inl (Tell.pass (Sum.inl c)))
      | .pass (.inr z), s => do
          let right ← ((T.guess s.2.1 z).bind fun x => (s.2.2.find? (·.1 = x.1)).map (x.2, ·.2)).elim (pure false) fun x =>
            if x.2.1 = x.2.2 then (x.1.1 = x.1.2 && ·) <$> isKey t s.1 x.2.1 x.1.1
            else do pure ((← isKey t s.1 x.2.1 x.1.1) && (← isKey t s.1 x.2.2 x.1.2))
          (·, s) <$> (T.answer s.2.1 right z).via fun z => call (Sum.inl (Tell.pass (Sum.inr z)))
      | .pub j late, (s, u) => match source two t j late with
        | .real => (fun k => (k.2, { s with keys := Function.update s.keys j (some k) }, u)) <$>
            (L.key j (s.keys j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
        | .ideal => (fun p => (p, { s with fakes := Function.update s.fakes j (some p) }, u)) <$>
            (L.keyless j (s.fakes j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
        | .oracle => (·, s, u) <$> call (Sum.inl Tell.pub)
      | .label j late x, (s, u) => match source two t j late with
        | .real => do
          let k ← (L.key j (s.keys j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
          let a : U ← call (Sum.inl (Tell.pass (Sum.inl (Sum.inr x)))); pure (L.label k.1 k.2 a, s, u)
        | .ideal => do
          let p ← (L.keyless j (s.fakes j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
          (fun r => (r.1, { s with tables := Function.update s.tables j r.2 }, u)) <$> L.draw p x (s.tables j)
        | .oracle => (·, s, u) <$> call (Sum.inl (Tell.label x))
      | .key j, s => pure (if two ∧ j = t then none else (s.1.keys j).map (·.1), s)
      | .prove σ j j' _, s => (fun r => (r.1, s.1, r.2, s.2.2 ++ [(σ, j, j')])) <$>
          (T.simulate σ s.2.1).via fun z => call (Sum.inl (Tell.pass (Sum.inr z))) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, by funext c s; rcases c with (_ | _) | _ | _ | _ | _ <;> rfl⟩
/-- Pin: the adversaries against hiding and binding run the real back, and read only the statements that were proved. -/
theorem asker_pin (Γ : System rel V P K) (pubs : S → List Pub) (keep : Bool) (F : Front R X U Y Key Pub V P S N Prop) :
    asker L pubs F = (fun r => r.1.1 ∧ ∀ p ∈ r.1.2.flatMap pubs, ¬ Double L.opens p) <$> (noting F).serve (askBack L) (fun _ => none) ∧
    namer L Γ pubs keep F = (·.2.flatMap pubs) <$> L.real Γ (stored keep (noting F)) ∧
    noting F = F.serve (fun
      | .prove s j j' late, l => (·, s :: l) <$> call (Back.prove s j j' late)
      | c, l => (·, l) <$> call c) [] ∧
    stored false F = F ∧ stored true F = Prod.fst <$> F.serve (fun
        | .prove s j j' late, l => (l.find? fun y => y.1 = s).elim
            ((fun π => (π, (s, π) :: l)) <$> call (Back.prove s j j' late)) fun y => pure (y.2, l)
        | c, l => (·, l) <$> call c) ([] : List (S × Option P)) ∧
    askBack (X := X) (V := V) (P := P) (S := S) (N := N) L = fun
      | .pass (.inl c), s => (·, s) <$> call (Ask.other c)
      | .pass (.inr z), s => (·, s) <$> call (Ask.hash z)
      | .pub j _, s => (fun k => (k.2, Function.update s j (some k))) <$> (L.key j (s j)).via fun g => call (Ask.other (Sum.inl g))
      | .label j _ x, s => do
          let k ← (L.key j (s j)).via fun g => call (Ask.other (Sum.inl g)); let u : U ← call (Ask.other (Sum.inr x))
          pure (L.label k.1 k.2 u, s)
      | .key j, s => pure ((s j).map (·.1), s)
      | .prove σ .., s => (·, s) <$> call (Ask.prove σ ()) :=
  ⟨rfl, rfl, rfl, rfl, rfl, by funext c s; rcases c with (_ | _) | _ | _ | _ | _ <;> rfl⟩
end
section
open Alternating Anchored
variable {X Key S F Sh C Sd Z P : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} [Fintype F] [Fintype Key] [Nonempty Key]
  [Fintype S] [Nonempty S] (c : Cipher Key F Sh) (T : Tester (Anchored.Says S F Sh) (Key × Key) P V)
/-- Pin: the distinguisher on entry keys sets the values that it is given into entries, and gives the verdict. -/
theorem sealer_pin (keep : Bool) (A : Server X Key S F Sh C P Sd V N Prop) :
    Post.sealer c T keep A = (
      let low q s := left (R' := fun _ : Pk S F × F => Option (Fin 4 → F)) (settled c T keep q s)
      Prod.fst <$> A.serve (fun
        | .inl q, s => (fun r => (r.1, r.2, s.2)) <$> low q s.1
        | .inr (j, late, hid, p, y), s => if late ∧ hid ∧ (p, y) ∉ s.2 then do
            let r ← (do pure (← points p y, ← firstPoint p y) : Below X Key S F Sh C P Sd V N _).serve low s.1
            let v : Option (Fin 4 → F) ← call (Sum.inr (p, y))
            pure ((c.cut 0, Fin.cons r.1.2 r.1.1, v.getD 0), r.2, (p, y) :: s.2)
          else (fun r => (r.1, r.2, (p, y) :: s.2)) <$> (do sealAt c j late p y (← points p y)).serve low s.1)
        (([], ⟨fun _ => none, fun _ => none, fun _ => [], []⟩, T.start, []), [])) ∧
    ∀ (q : Transparency.Back (All X S F C P Sd Z) (Arg X S F Sd) (Anchored.Says S F Sh) N) s, settled c T keep q s = (
      let L := Anchored.labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((storing keep q s.1).serve (Post.back L T false N) s.2).via (R' := All.Ans X S F C P Sd V) fun
        | .inl (.pass x) => call x | .inl .pub => left (left (L.fake 0)) | .inl (.label _) => pure 0 | .inr _ => pure false) :=
  ⟨rfl, fun _ _ => rfl⟩
/-- Pin: one call of a front that stores its proofs. -/
theorem storing_pin {G X U Y Key Pub Z P S : Type} {R : G → Type} {V : Z → Type} {N : ℕ} (keep : Bool) :
    storing (X := X) (U := U) (Y := Y) (Key := Key) (Pub := Pub) (P := P) (S := S) (R := R) (V := V) (N := N) keep = fun
      | .prove s j j' late, l => (l.find? fun y => keep ∧ y.1 = s).elim
          ((fun π => (π, (s, π) :: l)) <$> call (Transparency.Back.prove s j j' late)) fun y => pure (y.2, l)
      | c, l => (·, l) <$> call c := by
  funext c l; cases c <;> rfl
end
/-- Pin: the step from tests to none checks a key against the public key, and gives the verdict. -/
theorem opened_pin {G X U Y Key Pub Z : Type} {R : G → Type} {V : Z → Type} (L : Labelling R U Y Key Pub)
    (D : Prober _ (Hashes R X U V) X Y Key Pub Prop) : opened L D = Prod.fst <$> D.serve (fun
      | .inl (.pass c), s => (·, s) <$> call (Tell.pass c)
      | .inl .pub, _ => (fun p => (p, some p)) <$> call Tell.pub
      | .inl (.label x), _ => do let p : Pub ← call Tell.pub; (·, some p) <$> call (Tell.label x)
      | .inr k, s => pure (s.any (L.opens · k), s)) none := rfl
/-- Pin: the reduction for the AES form asks its cipher for the public key and the labels, and passes tests on. -/
theorem ciphered_pin {X Z Key S B : Type} {V : Z → Type} [AddCommGroup B] [Fintype S] [Nonempty S] (p : Block.Padding X B)
    (D : Prober _ (Hashes (fun _ : S => B) X B V) X B Key (Block.Pub S B) Prop) : ciphered p D = (
      let pub (a : Option (Block.Pub S B)) :
          Prog (((S ⊕ X) ⊕ Z) ⊕ B ⊕ Key) (Two (Hashes (fun _ : S => B) X B V) (Two (fun _ => B) fun _ => Bool)) (Block.Pub S B) :=
        a.elim (do
          let s ← sample (unif S); let β : B ← call (Sum.inl (Sum.inl (Sum.inl s)))
          let c₀ : B ← call (Sum.inr (Sum.inl (p.r₀ + β))); let c₁ : B ← call (Sum.inr (Sum.inl (p.r₁ + β)))
          pure ⟨s, c₀, c₁, β⟩) pure
      Prod.fst <$> D.serve (fun
        | .inl (.pass c), a => (·, a) <$> call (Sum.inl c)
        | .inl .pub, a => (fun r => (r, some r)) <$> pub a
        | .inl (.label x), a => do let r ← pub a; let y : B ← call (Sum.inr (Sum.inl (p.pad x + r.β))); pure (y, some r)
        | .inr k, a => (·, a) <$> if a.isSome then call (Sum.inr (Sum.inr k)) else pure false) none) := by
  refine congrArg (Prod.fst <$> D.serve · none) (funext fun c => funext fun a => ?_); rcases c with (_ | _ | _) | _ <;> rfl
/-- Pin: the reductions of the audit read the server's output alone. -/
theorem output_pin {G S W Z P α Br : Type} {RG : G → Type} {V : Z → Type} (B : World RG V α) :
    (∀ (rel : S → W → Prop) d (l : α → List (S × P)),
      liar rel d l B = (fun a => ((l a).find? fun x => ¬ ∃ w, rel x.1 w).getD d) <$> B) ∧
    ∀ (suspects : α → List Br) holds, collider suspects holds B = (fun a => (suspects a).find? holds) <$> B :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
/-- Pin: the finder of collisions runs the server, and names two of the points that it hashed. -/
theorem pairFinder_pin {N X Q α : Type} {A : Q → Type} (zero : N) (x₀ : X) (f : α → Prog X (fun _ => N) (List (X × N)))
    (B : Prog (X ⊕ Q) (Two (fun _ => N) A) α) : pairFinder zero x₀ f B = B >>= (fun o => pair zero x₀ <$> left (f o)) ∧
    ∀ l, pair zero x₀ l = (x₀, x₀) ∨ (pair zero x₀ l).1 ∈ l.map (·.1) ∧ (pair zero x₀ l).2 ∈ l.map (·.1) :=
  ⟨rfl, fun l => by
    unfold pair; split
    · next h => exact .inr ⟨List.mem_map_of_mem h.choose_spec.1, List.mem_map_of_mem h.choose_spec.2.1⟩
    · exact .inl rfl⟩
section
open Function
variable {S W I G α : Type} {rel : S → W → Prop} {RG : G → Type} (A : I → Piece rel) (T : Testers A) (at' : S → Σ i, (A i).St)
  (wit : S → Option W) (i : I)
/-- Pin: the adversaries against one shape run the other shapes, and pass on the verdict or the claim. -/
theorem shape_pin (J : Finset I) :
    (∀ B : Asker RG (Hash A) S Unit (Σ i, (A i).P) α,
      against A T at' wit i J B = Prod.fst <$> B.serve (asks A T at' wit i J) ((T.pi A at').start, [])) ∧
    (∀ d (B : World RG (Hash A) (S × Σ i, (A i).P)), claimant A at' i d B =
      (part _ i).world ((fun x => (((pick i (at' x.1)).bind fun t => (pick i x.2).map (t, ·))).getD d) <$> B)) ∧
    (∀ p : Prog _ (Hash A) α, through (RG := RG) A i p =
      p.via ((part _ i).hash (fun z => call (Ask.hash z)) fun y => call (Ask.other (Sum.inr y)))) ∧
    (∀ t, witAt A at' wit i t = if at' ((A i).claim t) = ⟨i, t⟩ then (wit ((A i).claim t)).map ((A i).turn t) else none) ∧
    asks (RG := RG) A T at' wit i J = fun
      | .other g, u => (·, u) <$> call (Ask.other (Sum.inl g))
      | .hash z, u => (·, u) <$> through A i (if z.1 ∈ J then
          (T.pi A at').answer u.1 (((T.pi A at').guess u.1 z).any fun x => x.1 ∈ u.2 ∧ wit x.1 = some x.2) z else call z)
      | .prove s _, u => (wit s).elim (pure (none, u)) fun w => match pick i (at' s) with
        | some t => (fun π => (π.map (Sigma.mk i), u.1, s :: u.2)) <$> call (Ask.prove t ())
        | none => if (at' s).1 ∈ J then (fun r => (r.1, r.2, s :: u.2)) <$> through A i ((T.pi A at').simulate s u.1) else
          (fun π => (π.map (Sigma.mk _), u.1, s :: u.2)) <$> through A i ((part _ _).up ((A _).Γ.prove (at' s).2 ((A _).turn (at' s).2 w))) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, by funext c u; cases c <;> rfl⟩
end
end Vrf.Transparency.Post.Reductions
