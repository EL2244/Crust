import Vrf.Symmetric.Many.Statement.Delta
import Common.Hops.Proof.LawVia
/-! # The reductions do not search

The games count calls and not time, so a reduction that searches all keys would make its bound empty. The reductions read neither
the test of a key, nor the function, nor the relation, and their last words come from the attacker's calls. -/
noncomputable section
namespace Vrf.Symmetric.Pins
open Classical Common Vrf.Core Function
variable {G Z W P K : Type} {RG : G → Type} {V : Z → Type}

/-- The frame with another maker of keys, offset, test of keys, function and witness. -/
@[reducible] def other (F : Frame RG V W K) (keygen : Nizk.World RG V (F.PK × F.Key)) (offset : F.Key → K)
    (opens : F.PK → F.D → F.Key → Prop) (fn : F.Key → F.H → F.Val) (w : F.Key → W) : Frame RG V W K :=
  { F with keygen, offset, opens, fn, witness := fun _ k => pure (w k)
           plain := ⟨F.plain.1, F.plain.2.1, F.plain.2.2.1, fun _ _ => trivial⟩ }
/-- The proof for another relation, with another prover, verifier, secret and extractor. -/
@[reducible] def changed {S : Type} {rel : S → W → Prop} (Γ : Nizk.System rel V P K) (rel' : S → W → Prop)
    (prove : S → W → Prog Z V (Option P)) (verify : S → P → Prog Z V Bool) (secret : W → K) (extract : Nizk.Log V → S → P → Option W) :
    Nizk.System rel' V P K :=
  { Γ with prove, verify, secret, extract }
/-- The code of each reduction and simulator is the same for all of these. -/
def Blind : Prop := EachNamed fun {_ _ _ _ _ _ _ _} F _ _ _ _ _ Γ' Γ J rc =>
  ∀ kg δ o f w r p v s x r' p' v' s' x' T once y₀ (Y : Type) (μ : PMF Y) m,
  let F₂ := other F kg δ o f w; let Γ₂ := changed Γ r p v s x; let Γ₂' := changed Γ' r' p' v' s' x'
  (∀ A, F₂.reduction Γ₂' Γ₂ J rc T once y₀ μ A = F.reduction Γ' Γ J rc T once y₀ μ A) ∧
  (∀ A, F₂.listed Γ₂' Γ₂ J rc once T y₀ μ A = F.listed Γ' Γ J rc once T y₀ μ A) ∧
  (∀ A, F₂.told' Γ₂' Γ₂ J rc once y₀ μ A = F.told' Γ' Γ J rc once y₀ μ A) ∧
  (∀ A, Many.reduction F₂ m Γ₂ Γ₂' J rc T once y₀ μ A = Many.reduction F m Γ Γ' J rc T once y₀ μ A) ∧
  (∀ A, Many.listed F₂ m Γ₂' Γ₂ J rc once T y₀ μ A = Many.listed F m Γ' Γ J rc once T y₀ μ A) ∧
  (∀ A, Many.told F₂ m Γ₂' Γ₂ J rc once y₀ μ A = Many.told F m Γ' Γ J rc once y₀ μ A) ∧
  ∀ ω η, (let M₂ := F₂.simulator Γ₂' Γ₂ J rc once Y ω η; let M := F.simulator Γ' Γ J rc once Y ω η
      M₂.start = M.start ∧ M₂.oracle = M.oracle ∧ M₂.act = M.act) ∧
    let M₂ := Many.simulator F₂ m Γ₂' Γ₂ J rc once Y ω η; let M := Many.simulator F m Γ' Γ J rc once Y ω η
    M₂.start = M.start ∧ M₂.oracle = M.oracle ∧ M₂.act = M.act
theorem runs {I J Q α β : Type} {R : Q → Type} {c c' : Quantum.Code I R α J RG β} {p p'} (h : c = c') (e : p = p') : c.run p = c'.run p' :=
  h ▸ e ▸ rfl
theorem blind : Blind := fun _ _ _ _ _ _ _ _ F _ _ _ _ _ Γ' Γ J rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T once y₀ Y μ m => by
  intro F₂ Γ₂ Γ₂'
  have a₁ : F₂.lister Γ₂ T once y₀ = F.lister Γ T once y₀ :=
    congrArg (Quantum.Code.mk _ _ · _) (funext fun c => by rcases c with (_ | _) | _ | (_ | _) | _ <;> rfl)
  have a₂ : F₂.renamer Γ₂' Γ₂ J rc = F.renamer Γ' Γ J rc :=
    congrArg (Quantum.Code.mk _ _ · _) (funext fun c => by rcases c with _ | _ | (_ | _) | _ <;> rfl)
  have a₃ : F₂.teller Γ₂' Γ₂ J rc once y₀ = F.teller Γ' Γ J rc once y₀ :=
    congrArg (Quantum.Code.mk _ _ · _) (funext fun c => by rcases c with _ | _ | (_ | _) | _ <;> rfl)
  have a₄ : F₂.spy Γ₂' μ = F.spy Γ' μ :=
    congrArg (Layer.mk _ _ _ _ _ · _) (funext fun c => by rcases c with (_ | _) | (_ | (_ | _) | _) | _ <;> rfl)
  have a₅ : F₂.holder Γ₂' μ = F.holder Γ' μ :=
    congrArg (Layer.mk _ _ _ _ _ · _) (funext fun c => by rcases c with (_ | _) | _ | (_ | _) | _ <;> rfl)
  have b₁ : Many.lister F₂ m Γ₂ T once y₀ = Many.lister F m Γ T once y₀ :=
    congrArg (Quantum.Code.mk _ _ · _) (funext fun c => by rcases c with (_ | _) | _ | (_ | _) | _ <;> rfl)
  have b₂ : Many.renamer F₂ m Γ₂ Γ₂' J rc = Many.renamer F m Γ Γ' J rc :=
    congrArg (Quantum.Code.mk _ _ · _) (funext fun c => by rcases c with _ | _ | (_ | _) | _ <;> rfl)
  have b₃ : Many.teller F₂ m Γ₂' Γ₂ J rc once y₀ = Many.teller F m Γ' Γ J rc once y₀ :=
    congrArg (Quantum.Code.mk _ _ · _) (funext fun c => by rcases c with _ | _ | (_ | _) | _ <;> rfl)
  have b₄ : Many.spy F₂ m Γ₂' μ = Many.spy F m Γ' μ :=
    congrArg (Layer.mk _ _ _ _ _ · _) (funext fun c => by rcases c with (_ | _) | (_ | (_ | _) | _) | _ <;> rfl)
  have b₅ : Many.keeper F₂ m Γ₂' μ = Many.keeper F m Γ' μ :=
    congrArg (Layer.mk _ _ _ _ _ · _) (funext fun c => by rcases c with (_ | _) | _ | (_ | _) | _ <;> rfl)
  refine ⟨fun A => runs a₁ (runs a₂ (congrArg (Layer.run · A) a₄)),
    fun A => runs a₁ (runs a₂ (congrArg (fun L k => Prod.snd <$> Layer.run L A k) a₅)), fun A => runs a₃ (congrArg (Layer.run · A) a₅),
    fun A => runs b₁ (runs b₂ (congrArg (Layer.run · A) b₄)),
    fun A => runs b₁ (runs b₂ (congrArg (fun L k => Prod.snd <$> Layer.run L A k) b₅)), fun A => runs b₃ (congrArg (Layer.run · A) b₅),
    fun _ _ => ⟨⟨rfl, funext fun c => ?_, funext fun c => ?_⟩, rfl, funext fun c => ?_, funext fun c => ?_⟩⟩ <;> cases c <;> rfl
/-- The lister starts with an empty log, writes down each query with its answer, passes a guess on and lists the guesses in its log.
The teller ends with the attacker's word. -/
def Words : Prop := EachNamed fun {_ _ _ _ _ _ _ _} F _ _ _ _ _ Γ' Γ J rc => ∀ T once y₀ m,
  (let L := F.lister Γ T once y₀; (∀ pk, Leaves (·.2.2.2.2 = (Γ.start, [])) (L.first pk)) ∧
    (∀ z s, T.salted z = [] → L.host (.inl (.inr z)) s =
      (fun v => (v, s.1, s.2.1, s.2.2.1, s.2.2.2.1, ⟨z, v⟩ :: s.2.2.2.2)) <$> left (Nizk.own (Γ.patched s.2.2.2.1 z))) ∧
    (∀ g s, L.host (.inr (.act (.inr g))) s = (·, s) <$> right (call (R := F.keyed.values.guessing.Reply) (.act (.inr g)))) ∧
    ∀ s, L.last [] s = pure ((s.2.2.2.2.flatMap (Γ.guess s.2.2.2.1)).map Prod.snd)) ∧
  (let L := Many.lister F m Γ T once y₀; (∀ pk, Leaves (·.2.2.2.2 = (Γ.start, [])) (L.first pk)) ∧
    (∀ z s, T.salted z = [] → L.host (.inl (.inr z)) s =
      (fun v => (v, s.1, s.2.1, s.2.2.1, s.2.2.2.1, ⟨z, v⟩ :: s.2.2.2.2)) <$> left (Nizk.own (Γ.patched s.2.2.2.1 z))) ∧
    (∀ g s, L.host (.inr (.act (.inr g))) s = (·, s) <$> right (call (R := (Many.keys F m).values.guessing.Reply) (.act (.inr g)))) ∧
    ∀ s, L.last [] s = pure ((s.2.2.2.2.flatMap (Γ.guess s.2.2.2.1)).filterMap fun g => (holder s.1 g.1.pk).map (·, g.2))) ∧
  (∀ w s, (F.teller Γ' Γ J rc once y₀).last w s = pure w.1) ∧ ∀ w s, (Many.teller F m Γ' Γ J rc once y₀).last w s = pure w.1
theorem words : Words := fun _ _ _ _ _ _ _ _ F _ _ _ _ _ Γ' Γ J rc T once y₀ m => by
  refine ⟨⟨fun pk => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl, fun z s e => ?_, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨fun pk => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl, fun z s e => ?_, fun _ _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [Frame.lister, e, List.foldr_nil, pure_bind, Frame.query, left, Hop.via_map, Functor.map_map]
  · simp only [Many.lister, e, List.foldr_nil, pure_bind, Frame.query, left, Hop.via_map, Functor.map_map]
end Vrf.Symmetric.Pins
