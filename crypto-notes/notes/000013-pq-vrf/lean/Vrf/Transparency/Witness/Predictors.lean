import Vrf.Transparency.Statement.CascadeSimulator
import Vrf.Transparency.Statement.Simulator
import Vrf.Transparency.Statement.Salted
/-! # Pins for the predictors and simulators of sections 4 and 5 and the finder of Lemma 2, on all attackers -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Vrf.Core Quantum
open Common hiding right
section
open Cascade
variable {Q J : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} (asked : Bool) (tag : Fin N → S.PK → J) (μ : PMF S.In)
/-- Pin: a point of the attacker's call of the hash is handed on as a guess, and nothing else is. -/
theorem relay_pin (k : Fin N → S.PK) (t : Fin N) :
    (∀ c s, telling asked tag μ k c s = (match c with
      | .hash z => right (call (R := fun _ => Unit) z) >>= fun _ => left (simulator asked tag μ k (.hash z) s)
      | c => left (simulator asked tag μ k c s))) ∧
    relay (J := J) asked t = fun
      | .inl (.inl c), s => left ((Scheme.stands (users S N asked) t c s).via fun c => Prod.fst <$> ((One S asked).hands 0).host c ())
      | .inl (.inr z), s => (·, s) <$> right (call (R := fun _ => S.In) z)
      | .inr z, s => (·, s) <$> z.2.2.elim (pure ()) fun v =>
          left (right (call (R := (One S asked).guessing.Reply) (.act (.inr ((0, z.2.1), v))))) :=
  ⟨fun c _ => by cases c <;> rfl, by funext c s; rcases c with (_ | _) | _ <;> rfl⟩
/-- Pin: both predictors run the attacker once, and guess only at its calls of the hash. -/
theorem predictors_pin [NeZero N] (b : Bool) (A : Attacker S N J) (t : Fin N) :
    predictor asked tag μ b A t = (Scheme.embeds (users S N asked) t fun r : Prop × Books S.In (Cell S J) N =>
      r.2.hashed.filterMap fun z => z.2.2.map ((0, z.2.1), ·)).run (fun k => aside (fun _ => μ)
        (((A k).serve (front asked tag k b) ⟨0, [], [], [], [], [], none, [], []⟩).via (back asked tag μ k true))) ∧
    (∀ k e, back asked tag μ k true (.inr e) = sample μ) ∧
    foreteller asked tag μ A t = fun pk => (do
      let y ← left (Scheme.seat (users S N asked) t pk)
      aside (fun _ => μ) ((fun _ => ()) <$> (((A y.1).serve leaks ⟨0, [], [], [], []⟩).serve (telling asked tag μ y.1)
        ([], fun _ => none)).serve (relay asked t) y.2)) :=
  ⟨rfl, fun _ _ => rfl, rfl⟩
/-- Pin: the server that the first predictor runs. Only the attacker's calls of the hash enter the list of guesses. -/
theorem front_pin (k : Fin N → S.PK) (b : Bool) : front asked tag k b = (fun
      | .pass c, t => (·, t) <$> left (left (left (call c)))
      | .hash z, t => (·, { t with hashed := z :: t.hashed }) <$> left (right (call (R := fun _ => S.In) z))
      | .insert x, t => if x ∈ t.barred ∨ x ∈ t.named then pure (none, t) else
          (fun l => (some (last x l), { t with labels := t.labels ++ [last x l], named := x :: t.named })) <$>
            left (chain asked tag k none x (t.gen + 1))
      | .lookup x a, t => if x ∈ t.barred then pure (none, t) else
          (fun l => (some l, { t with looked := x :: t.looked })) <$> left (chain asked tag k (some a) x (t.gen + 1))
      | .rotate a, t => if h : t.gen.val + 1 < N then
          (fun l => (some l, { t with gen := ⟨_, h⟩, labels := l.map (·.1), looked := [] })) <$>
            left (t.labels.mapM (step asked tag k (some a) ⟨_, h⟩)) else pure (none, t)
      | .steal j, t => if j ≤ t.gen ∧ ∀ g ∈ t.first, j < g then
          (·, { t with stolen := j :: t.stolen }) <$> left (ask asked (.act (.corrupt j))) else pure (none, t)
      | .challenge x₀ x₁, t =>
          if t.gen ∈ t.stolen ∨ ∃ x ∈ [x₀, x₁], x ∈ t.barred ∨ x ∈ t.looked ∨ x ∈ t.named then pure (none, t) else do
          let x := if b then x₁ else x₀
          let u := last x (← left (chain asked tag k none x t.gen))
          let y ← right (call (R := fun _ => S.In) (t.gen, u))
          pure (some y, { t with labels := t.labels ++ [y], barred := x₀ :: x₁ :: t.barred, first := t.first.or (some t.gen),
                                 hidden := (t.gen, u) :: t.hidden })) := by
  funext c t; cases c <;> rfl
/-- Pin: the simulator of the cascade, call by call, and what it programs. -/
theorem simulator_pin (k : Fin N → S.PK) :
    (∀ {α} (set : Cell S J → Option S.In) (p : Prog _ (Below S N asked J) α), patched asked set p =
      p.via fun | .inl c => call (Sum.inl c) | .inr z => (set z).elim (call (Sum.inr z)) pure) ∧
    (∀ (set : Cell S J → Option S.In) (r : S.In × Fin N × S.In), learn asked tag k set r = (do
      let u := last r.1 (← patched asked set (chain asked tag k none r.1 r.2.1))
      (fun v => Function.update set (tag r.2.1 (k r.2.1), u, v) (some r.2.2)) <$> ask asked (.output (r.2.1, u)))) ∧
    simulator asked tag μ k = (fun
      | .pass c, s => (·, s) <$> left (left (call c))
      | .hash z, s => (·, s) <$> patched asked s.2 (right (call (R := fun _ => S.In) z))
      | .insert g told, s => (fun y => (y, s.1 ++ [y], s.2)) <$>
          told.elim (sample μ) fun x => last x <$> patched asked s.2 (chain asked tag k none x (g + 1))
      | .lookup g x a news, s => do
          let set ← news.foldlM (learn asked tag k) s.2
          (·, s.1, set) <$> patched asked set (chain asked tag k (some a) x (g + 1))
      | .rotate g a, s => (fun l => (l, l.map (·.1), s.2)) <$> patched asked s.2 (s.1.mapM (step asked tag k (some a) g))
      | .steal j news, s => do
          let set ← news.foldlM (learn asked tag k) s.2
          (·, s.1, set) <$> ask asked (.act (.corrupt j))) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by funext c s; cases c <;> rfl⟩
end
open Salted Function in
/-- Pin: the simulator for pointers, call by call, and what it programs. -/
theorem salted_pin {X Salt C Y D : Type} [Fintype Salt] [Nonempty Salt] (ρ : PMF D) (μ : PMF Y) :
    (∀ o : X → List (Salt × C × Y × D), forced o = fun
      | .inl (.inl (a, x, i, c)) => (o x)[i]?.bind fun r => if r.1 = a ∧ r.2.1 = c then some r.2.2.2 else none
      | .inl (.inr (a, x, i)) => (o x)[i]?.bind fun r => if r.1 = a then (o x)[i + 1]?.map (·.2.2.1) else none
      | .inr x => (o x)[0]?.map (·.2.2.1)) ∧
    (∀ (o : X → List (Salt × C × Y × D)) z, programmed o z = (forced o z).elim (call z) pure) ∧
    simulator (X := X) (Salt := Salt) (C := C) ρ μ = (fun
      | .hash z, o => (·, o) <$> programmed o (.inl z)
      | .put told, o => do
        let y ← told.elim (sample μ) fun x => Salted.label (programmed o) x ((o x).map fun r => (r.1, r.2.1))
        (fun d => ((y, d), o)) <$> sample ρ
      | .lookup x news, o => do
        let o := update o x (o x ++ (← news.mapM fun r => (·, r) <$> sample (unif Salt)))
        (fun y => ((y, (o x).map fun r => (r.1, r.2.1)), o)) <$> Salted.label (programmed o) x []) :=
  ⟨fun _ => by funext z; rcases z with (_ | _) | _ <;> rfl, fun _ _ => rfl, by funext c s; cases c <;> rfl⟩
/-- Pin: the finder of Lemma 2 names the two keys that the simulator gave. -/
theorem theft_pin {Q Z : Type} {R : Q → Type} {V : Z → Type} {S : Theft.Labelling R V} (A : Theft.Server S) (x : Bool → S.X) :
    A.finder x = A.look x >>= fun r => A.insert (x false) r.2.2 >>= fun s =>
      A.steal (x false) s.2 >>= fun k => A.steal (x true) s.2 >>= fun k' => pure (r.2.1.1, k, k') := rfl
end Vrf.Transparency.Witness
