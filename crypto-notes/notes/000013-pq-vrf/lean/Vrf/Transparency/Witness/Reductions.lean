import Vrf.Transparency.Statement.Intruder
import Vrf.Transparency.Statement.Even
import Vrf.Transparency.Statement.HiddenMany
import Vrf.Transparency.Statement.Known
/-! # Pins for the reductions of Theorems 2 to 4, on all attackers: what they pass on, and what they answer at the end -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Core
section
open Labelling
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K)
/-- Pin: the distinguisher for a generation gives the attacker's verdict, or tests the keys of listed guesses. -/
theorem teller_pin (read : K → Key × Key) (pubs : S → List Pub) (two : Bool) (t : ℕ) (F : Front R X U Y Key Pub V P S N Prop) :
    L.teller Γ read pubs two false t F = (·.1) <$> L.trial Γ two t F ∧
    L.teller Γ read pubs two true t F = (fun r => ∃ x ∈ r.2.2, ∃ p ∈ pubs x.1, p ∈ r.2.1 ∧
      (L.opens p (read x.2).1 ∨ L.opens p (read x.2).2)) <$> L.trial Γ two t F ∧
    L.trial Γ two t F = (
      let inner : Trier (Outer R X U Y Pub) V S (Key × Key) P K (Prop × Held X Y Key Pub N) :=
        (Prod.fst <$> Γ.ideal false (F.serve (L.back Γ two t) ⟨fun _ => none, fun _ => none, fun _ => [], []⟩)).via fun
          | .inl (.inl c) => call (Try.other c) | .inl (.inr s) => call (Try.simulate s) | .inr z => call (Try.hash z)
      let outer : Trier (Outer R X U Y Pub) V S (Key × Key) P K (Prop × List Pub × List (S × K)) := do
        let r ← inner
        let l ← call Try.guesses
        pure (r.1, r.2.marked, l)
      (Prod.fst <$> Γ.ideal true outer).via fun
        | .inl (.pass c) => call (Tell.pass (Sum.inl c)) | .inl .pub => call Tell.pub | .inl (.label x) => call (Tell.label x)
        | .inr z => call (Tell.pass (Sum.inr z))) := ⟨rfl, rfl, rfl⟩
/-- Pin: where each generation's key and labels come from. -/
theorem source_pin (t : ℕ) (j : Fin N) (late : Bool) :
    source false t j late = (if late ∧ j < t then .ideal else if late ∧ j = t then .oracle else .real) ∧
    source true t j late = (if late then .ideal else if j = t then .oracle else .real) ∧
    (∀ j s, L.key j s = s.elim (L.keygen j) pure) ∧ (∀ j s, L.keyless j s = s.elim (L.fake j) pure) ∧
    ∀ p : Prog G R α, (under p : Trier (Inner R X U Y Pub P S) V S (Key × Key) P K α) =
      p.via fun g => call (Try.other (Sum.inl (Tell.pass (Sum.inl g)))) := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
/-- Pin: the back of these distinguishers, call by call. -/
theorem back_pin (two : Bool) (t : ℕ) : L.back (X := X) (N := N) Γ two t = fun
      | .pass (.inl c), s => (·, s) <$> call (Try.other (Sum.inl (Tell.pass c)))
      | .pass (.inr z), s => (·, s) <$> call (Try.hash z)
      | .pub j late, s => do
          let r : Pub × Held X Y Key Pub N ← match source two t j late with
            | .real => (fun k => (k.2, { s with keys := Function.update s.keys j (some k) })) <$> under (L.key j (s.keys j))
            | .ideal => (fun p => (p, { s with fakes := Function.update s.fakes j (some p) })) <$> under (L.keyless j (s.fakes j))
            | .oracle => (·, s) <$> call (Try.other (Sum.inl Tell.pub))
          pure (r.1, if (if two then j = t ∧ !late else late) then { r.2 with marked := r.1 :: r.2.marked } else r.2)
      | .label j late x, s => match source two t j late with
        | .real => do
          let k ← under (L.key j (s.keys j)); let u : U ← call (Try.other (Sum.inl (Tell.pass (Sum.inr x))))
          pure (L.label k.1 k.2 u, s)
        | .ideal => do
          let p ← under (L.keyless j (s.fakes j))
          (fun r => (r.1, { s with tables := Function.update s.tables j r.2 })) <$> L.draw p x (s.tables j)
        | .oracle => (·, s) <$> call (Try.other (Sum.inl (Tell.label x)))
      | .key j, s => pure (if two ∧ j = t then none else (s.keys j).map (·.1), s)
      | .prove σ j j' late, s => (·, s) <$>
          if two ∧ late then call (Try.simulate σ)
          else if late ∨ two ∧ (j = t ∨ j' = t) then call (Try.other (Sum.inr σ))
          else match s.keys j, s.keys j' with
            | some k, some k' => (Γ.prove σ (k.1, k'.1)).via fun z => call (Try.hash z)
            | _, _ => pure none := by
  funext c s; rcases c with (_ | _) | _ | _ | _ | _ <;> rfl
/-- Pin: the world in which late generations are ideal, call by call. -/
theorem lateBack_pin : (L.lateBack (X := X) (N := N) Γ = fun
      | .pass c, s => (·, s) <$> System.plain (call c)
      | .pub j true, s => (fun p => (p, { s with fakes := Function.update s.fakes j (some p) })) <$>
          System.plain (left (left (L.keyless j (s.fakes j))))
      | .pub j false, s => (fun k => (k.2, { s with keys := Function.update s.keys j (some k) })) <$>
          System.plain (left (left (L.key j (s.keys j))))
      | .label j true x, s => do
          let p ← System.plain (left (left (L.keyless j (s.fakes j))))
          (fun r => (r.1, { s with tables := Function.update s.tables j r.2 })) <$> L.draw p x (s.tables j)
      | .label j false x, s => do
          let k ← System.plain (left (left (L.key j (s.keys j)))); let u : U ← call (Try.other (Sum.inr x))
          pure (L.label k.1 k.2 u, s)
      | .key j, s => pure ((s.keys j).map (·.1), s)
      | .prove σ _ _ true, s => (·, s) <$> call (Try.simulate σ)
      | .prove σ j j' false, s => (·, s) <$> match s.keys j, s.keys j' with
        | some k, some k' => System.plain (own (Γ.prove σ (k.1, k'.1)))
        | _, _ => pure none) ∧
    ∀ F : Front R X U Y Key Pub V P S N α,
      L.allIdeal Γ F = (·.1.1) <$> Γ.ideal false (F.serve (L.lateBack Γ) ⟨fun _ => none, fun _ => none, fun _ => [], []⟩) :=
  ⟨by funext c s; rcases c with _ | ⟨_, _ | _⟩ | ⟨_, _ | _, _⟩ | _ | ⟨_, _, _, _ | _⟩ <;> rfl, fun _ => rfl⟩
end
section
variable {X Z Key S F : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype S] [Nonempty S]
open Alternating in
/-- Pin: the reduction for the alternating VRF cuts hashes and labels from its pairs, and gives the distinguisher's verdict. -/
theorem alternating_pin (j : ℕ) (D : Teller (KeyHash S F) X F F (Pub S F) V Prop) : reduction j D = (do
      let s ← sample (unif S); let a ← sample (unif (Fˣ × F)); let z : F × F ← call (Sum.inr ())
      let row (x : X) (T : List (X × F × F)) : Prog _ (Two (Hashes (KeyHash S F) X F V) fun _ : Unit => F × F)
          ((F × F) × List (X × F × F)) := match T.find? (·.1 = x) with
        | some r => pure (r.2, T)
        | none => (fun w : F × F =>
            let r := if j.bodd then ((w.2 - a.2) / a.1, w.1) else ((w.1 - a.2) / a.1, w.2); (r, (x, r) :: T)) <$> call (Sum.inr ())
      Prod.fst <$> D.serve (fun
        | .pass (.inl (.inl (.inl t))), T => if t = (j.bodd, s) then pure (z.1, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl t))))
        | .pass (.inl (.inl (.inr t))), T =>
            if t = ((j.bodd, s), z.2) then pure (a, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))
        | .pass (.inl (.inr x)), T => (fun r => (r.1.1, r.2)) <$> row x T
        | .pass (.inr y), T => (·, T) <$> call (Sum.inl (Sum.inr y))
        | .pub, T => pure (⟨j.bodd, s, z.2, z.1, a.1, a.2⟩, T)
        | .label x, T => (fun r => (r.1.2, r.2)) <$> row x T) []) := rfl
open Anchored Alternating in
/-- Pin: so does the reduction for the anchored directory. -/
theorem anchored_pin {C Sd P : Type} (D : Teller (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F (Pub S F) V Prop) :
    (∀ (a : Fˣ × F) (w : F), hashAt (X := X) (S := S) (Sd := Sd) a w = fun | .name _ => .inl ((w - a.2) / (a.1 : F)) | _ => .inr w) ∧
    Anchored.reduction D = (do
      let s ← sample (unif S); let a ← sample (unif (Fˣ × F)); let z : F × F ← call (Sum.inr ())
      let row (x : Arg X S F Sd) (T : List (Arg X S F Sd × (F ⊕ F) × F)) :
          Prog _ (Two (All.Ans X S F C P Sd V) fun _ : Unit => F × F) (((F ⊕ F) × F) × List (Arg X S F Sd × (F ⊕ F) × F)) :=
        match T.find? (·.1 = x) with
        | some r => pure (r.2, T)
        | none => (fun w : F × F => ((hashAt a w.1 x, w.2), (x, hashAt a w.1 x, w.2) :: T)) <$> call (Sum.inr ())
      Prod.fst <$> D.serve (fun
        | .pass (.inl (.inl (.inl (.inl t)))), T =>
            if t = (false, s) then pure (z.1, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl t)))))
        | .pass (.inl (.inl (.inl (.inr t)))), T =>
            if t = ((false, s), z.2) then pure (a, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))))
        | .pass (.inl (.inl (.inr t))), T => (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))
        | .pass (.inl (.inr x)), T => (fun r => (r.1.1, r.2)) <$> row x T
        | .pass (.inr y), T => (·, T) <$> call (Sum.inl (Sum.inr y))
        | .pub, T => pure (⟨false, s, z.2, z.1, a.1, a.2⟩, T)
        | .label x, T => (fun r => (r.1.2, r.2)) <$> row x T) []) :=
  ⟨fun _ _ => by funext x; cases x <;> rfl, congrArg _ <| funext fun _ => congrArg _ <| funext fun _ => congrArg _ <| funext fun _ => by
    refine congrArg (Prod.fst <$> D.serve · []) (funext fun c => funext fun T => ?_)
    rcases c with ((((_ | _) | _) | _) | _) | _ | _ <;> first | rfl | (dsimp only; cases List.find? _ T <;> rfl)⟩
omit [Fintype F] in
open Alternating in
/-- Pin: the reduction with planted labels passes hashes on, starts one generation, and then answers from its reply. -/
theorem planter_pin (j m : ℕ) :
    (∀ D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop,
      planter j m D = (fun r => r.1 ∧ ∀ b, r.2 = .inr b → ¬ b.1.failed) <$> D.serve (plantHost j m) (.inl ([], []))) ∧
    (plantHost (X := X) (S := S) (F := F) (V := V) j m = fun
      | .pass c, .inl t => (fun r => (r, .inl (seeds c t.1, seen c r t.2))) <$> call (Sum.inl c)
      | c, .inl t => do let b ← begin j m t.1 t.2; (fun r => (r.1, .inr (b.1, r.2))) <$> b.1.answer c b.2
      | c, .inr b => (fun r => (r.1, .inr (b.1, r.2))) <$> b.1.answer c b.2) ∧
    (∀ (seeds : List S) (T : List ((X ⊕ F) × F)), (begin j m seeds T : Planter X S F V m _) = do
      let s ← sample (unif S)
      let U : Plant F m := (j.bodd, if h : (T.map (·.2)).toFinset.card ≤ m then ⟨_, h⟩ else ⟨∅, by simp⟩)
      let w : U.Reply (m + 1) ← call (Sum.inr U)
      let lab (u : F) : F := if h : u ∈ U.2.1 then w.2.1 ⟨u, h⟩ else 0
      pure (⟨⟨j.bodd, s, (w.2.2 0).2, (w.2.2 0).1, w.1.1, w.1.2⟩, lab, s ∈ seeds ∨ ∃ r ∈ T, ∃ r' ∈ T, r.1 ≠ r'.1 ∧ r.2 = r'.2⟩,
        fun x => (T.find? (·.1 = .inl x)).map fun r => (r.2, lab r.2), List.ofFn fun i : Fin m => w.2.2 i.succ)) ∧
    (∀ ω : Begun S F, ω.answer (X := X) (V := V) (m := m) = fun
      | .pass (.inl (.inl (.inl g))), t =>
          if g = (ω.pub.odd, ω.pub.seed) then pure (ω.pub.h, t) else (·, t) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl g))))
      | .pass (.inl (.inl (.inr g))), t => if g = ((ω.pub.odd, ω.pub.seed), ω.pub.c) then pure ((ω.pub.α, ω.pub.β), t) else
          (·, t) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr g))))
      | .pass (.inl (.inr x)), t => pure ((ω.row x t).1.1, (ω.row x t).2)
      | .pass (.inr z), t => (·, t) <$> call (Sum.inl (Sum.inr z))
      | .pub, t => pure (ω.pub, t)
      | .label x, t => pure ((ω.row x t).1.2, (ω.row x t).2)) ∧
    ∀ ω : Begun S F, ω.row (X := X) = fun
      | .inr u, t => ((u, ω.lab u), t.1, t.2.tail)
      | .inl x, t =>
        let w := t.2.headD 0
        let r := (t.1 x).getD (if ω.pub.odd then ((w.2 - ω.pub.β) / ω.pub.α, w.1) else ((w.1 - ω.pub.β) / ω.pub.α, w.2))
        (r, Function.update t.1 x (some r), t.2.tail) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ => rfl, fun _ => ?_, fun _ => ?_⟩ <;> funext c s
  · cases c <;> cases s <;> rfl
  · rcases c with (((_ | _) | _) | _) | _ | _ <;> rfl
  · cases c <;> rfl
end
open Block in
/-- Pin: the reduction for the AES form asks its cipher for the public key and the labels, and gives the verdict. -/
theorem block_pin {X Z S B : Type} {V : Z → Type} [AddCommGroup B] [Fintype S] [Nonempty S] (p : Padding X B)
    (D : Teller (fun _ : S => B) X B B (Pub S B) V Prop) : reduction p D = (
      let pub (a : Option (Pub S B)) : Prog (((S ⊕ X) ⊕ Z) ⊕ B) (Two (Hashes (fun _ : S => B) X B V) fun _ => B) (Pub S B) :=
        a.elim (do
          let s ← sample (unif S); let β : B ← call (Sum.inl (Sum.inl (Sum.inl s)))
          let c₀ : B ← call (Sum.inr (p.r₀ + β)); let c₁ : B ← call (Sum.inr (p.r₁ + β))
          pure ⟨s, c₀, c₁, β⟩) pure
      Prod.fst <$> D.serve (fun
        | .pass c, a => (·, a) <$> call (Sum.inl c)
        | .pub, a => (fun r => (r, some r)) <$> pub a
        | .label x, a => do let r ← pub a; let y : B ← call (Sum.inr (p.pad x + r.β)); pure (y, some r)) none) := by
  refine congrArg (Prod.fst <$> D.serve · none) (funext fun c => funext fun a => ?_); cases c <;> rfl
/-- Pin: the step to one key hands its pairs on at one call, and gives the verdict. -/
theorem oneOf_pin {Q Key F : Type} {A : Q → Type} {r : ℕ} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key]
    (f : Key → F → F) (i : ℕ) (D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop) : oneOf f i D = (do
      let w ← each r fun _ => call (Sum.inr ())
      Prod.fst <$> D.serve (fun
        | .inl c, j => (·, j) <$> call (Sum.inl c)
        | .inr _, j => (·, j + 1) <$> sample (if j < i then unif _ else if j = i then .pure w else newPairs f r)) 0) := rfl
section
open Anchored Alternating
variable {X Key S F Sh C Sd Z P K α : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} (c : Cipher Key F Sh)
/-- Pin: the distinguishers for hidden entries set their pairs into entries, and seal the others as the server does. -/
theorem planted_pin (T : Server X Key S F Sh C P Sd V N α) :
    (∀ (i : ℕ) (w : Fin 4 → F × F), Anchored.planted c i w T = (
      let pts (s : Option (Pk S F × F)) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) :=
        if s = some (p, y) then pure fun k => (w k).1 else points p y
      Prod.fst <$> T.serve (fun
        | .inl (.pass (.inl (.inl (.inr (.inl z))))), s => (·, s.1, z :: s.2.1, s.2.2) <$> pts s.2.2 z.1 z.2
        | .inl q, s => (·, s) <$> call q
        | .inr (j, late, hid, p, y), s =>
          let new := late ∧ hid ∧ (p, y) ∉ s.2.1
          (·, if new then s.1 + 1 else s.1, (p, y) :: s.2.1, if new ∧ s.1 = i then some (p, y) else s.2.2) <$>
          if new ∧ s.1 < i then do
            let h ← points p y; let h₀ ← firstPoint p y; let v ← sample (unif (Fin 4 → F))
            pure (c.cut 0, Fin.cons h₀ h, v)
          else if new ∧ s.1 = i then (fun h₀ => (c.cut 0, Fin.cons h₀ fun k => (w k).1, fun k => (w k).2)) <$> firstPoint p y
          else do sealAt c j late p y (← pts s.2.2 p y)) ((0 : ℕ), ([] : List (Pk S F × F)), none))) ∧
    ∀ ws : List (Fin 4 → F × F), plantedAll c ws T = (
      let pts (s : Pk S F × F → Option (Fin 4 → F)) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) :=
        (s (p, y)).elim (points p y) pure
      Prod.fst <$> T.serve (fun
        | .inl (.pass (.inl (.inl (.inr (.inl z))))), s => (·, s.1, z :: s.2.1, s.2.2) <$> pts s.2.2 z.1 z.2
        | .inl q, s => (·, s) <$> call q
        | .inr (j, late, hid, p, y), s =>
          match (if late ∧ hid ∧ (p, y) ∉ s.2.1 then s.1 else []) with
          | w :: ws => (fun h₀ => ((c.cut 0, Fin.cons h₀ fun k => (w k).1, fun k => (w k).2), ws, (p, y) :: s.2.1,
              fun z => if z = (p, y) then some fun k => (w k).1 else s.2.2 z)) <$> firstPoint p y
          | [] => do (·, s.1, (p, y) :: s.2.1, s.2.2) <$> sealAt c j late p y (← pts s.2.2 p y))
        (ws, ([] : List (Pk S F × F)), fun _ : Pk S F × F => (none : Option (Fin 4 → F)))) := ⟨fun _ _ => rfl, fun _ => rfl⟩
/-- Pin: they take their pairs first, and give the attacker's verdict. -/
theorem sealer_pin [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (Γ : System (c.rel (S := S)) V P K) (i : ℕ)
    (T : Server X Key S F Sh C P Sd V N Prop) :
    sealer c Γ i T = (each 4 (fun _ => call (Sum.inr ())) >>= fun w => left ((Anchored.labelling c.E).allIdeal Γ (Anchored.planted c i w T))) ∧
    sealerAll c Γ i T = ((List.replicate i ()).mapM (fun _ => call (Sum.inr ())) >>= fun ws =>
      left ((Anchored.labelling c.E).allIdeal Γ (plantedAll c ws T))) := ⟨rfl, rfl⟩
end
section
variable {G X Y S W Z P K α Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
/-- Pin: the finder runs the server once, checks its proofs, and picks from the list. -/
theorem finder_pin (B : World RG V α) (l : α → List (S × P)) (suspects : α → List W → List Br) (holds : Br → Prop) :
    finder Γ B l suspects holds = (fun r => (suspects r.1.1 (r.1.2.filterMap (·.2))).find? holds) <$>
      Γ.ideal true (System.plain B >>= fun a => (a, ·) <$> checks (l a)) := rfl
/-- Pin: so does the finder that extracts before the challenge. -/
theorem earlyFinder_pin (pok : X → List (S × P)) (B : World (Two RG fun _ : X => Y) V α) (l : α → List (S × P))
    (suspects : α → List W → List Br) (holds : Br → Prop) :
    earlyFinder Γ pok B l suspects holds =
      (fun r => (suspects r.1.1.1 ((r.1.2 ++ r.1.1.2.flatMap (·.2.1)).filterMap (·.2))).find? holds) <$>
        Γ.ideal true (B.serve (early pok) [] >>= fun a => (a, ·) <$> checks (l a.1)) ∧
    early (RG := RG) (Y := Y) (V := V) (W := W) (K := K) pok = fun
      | .inl (.inl g), N => (·, N) <$> call (Try.other (Sum.inl g))
      | .inl (.inr x), N => do
        let ρ ← (N.find? (·.1 = x)).elim (checks (pok x)) fun e => pure e.2.1
        let γ : Y ← call (Try.other (Sum.inr x))
        pure (γ, (x, ρ, γ) :: N)
      | .inr z, N => (·, N) <$> call (Try.hash z) :=
  ⟨rfl, by funext c s; rcases c with (_ | _) | _ <;> rfl⟩
end
end Vrf.Transparency.Witness
