import TensorIsomorphism.Basic.Efficiency
import TensorIsomorphism.Definitions.Walk

/-!
# Alice and Bob run in polynomial time

The maps of an efficient ladder become rules for `polytime`, which then follows the definition of the walk. Only Bob's
route needs an argument of its own, because it is a recursion in which the type of the state changes.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography

variable {γ γ' : Type} {e : γ → Tree} {e' : γ' → Tree}

/-! ## Strategies -/

section
variable {j : γ → ℕ} {β : γ → Type} [∀ c, Coded (β c)]

@[ptime] theorem ptime_stop (hj : PTime e j) : PTime e fun c => Strategy.stop (j c) :=
  ((PTime.const false).pair hj).some
@[ptime] theorem ptime_relay (hj : PTime e j) : PTime e fun c => Strategy.relay (j c) :=
  ((PTime.const true).pair hj).some

/-- The tactic finds this rule by its name when it meets a match on a strategy. -/
theorem Strategy.ptimeCases {f : ∀ c, Strategy → β c} {s : γ → Strategy} (hs : PTime e s)
    (stop : PTime (ext e fun _ => ℕ) fun p => f p.1 (.stop p.2))
    (relay : PTime (ext e fun _ => ℕ) fun p => f p.1 (.relay p.2))
    (read : PTime e fun c => f c .read) : PTime e fun c => f c (s c) := by
  let code : Strategy → Option (Bool × ℕ) :=
    fun | .stop j => some (false, j) | .relay j => some (true, j) | .read => none
  have hcode : PTime e fun c => code (s c) := PTree.congr hs fun c => by dsimp only; cases s c <;> rfl
  refine (hcode.optionElim (f := fun c p => cond p.1 (f c (.relay p.2)) (f c (.stop p.2))) read (by ptime)).congr
    fun c => ?_
  cases s c <;> rfl

@[ptime] theorem pApprox_randomStrategy (hj : PTime e j) : PApprox e fun c => randomStrategy (j c) := by
  have tickets : PUniform e fun c => Option (Fin (j c - 1) × Fin 4) := pUniform_of_listed (by polytime)
  unfold randomStrategy
  polytime

end

namespace Ladder

/-! ## The maps of the ladder -/

/-- The ladder `𝓛 c` is a member of an efficient family, and its parameters can be computed from `e c`. -/
def Computed (e : γ → Tree) (𝓛 : γ → Ladder) : Prop :=
  ∃ (α : Type) (_ : Coded α) (family : α → Ladder) (a : γ → α),
    IsEfficient family ∧ PTime e a ∧ 𝓛 = fun c => family (a c)

theorem IsEfficient.computed {α : Type} [Coded α] {𝓛 : α → Ladder} (h : IsEfficient 𝓛) : Computed enc 𝓛 :=
  ⟨α, _, 𝓛, fun a => a, h, .self, rfl⟩

namespace Computed
variable {𝓛 : γ → Ladder} {j : γ → ℕ} {x : ∀ c, (𝓛 c).X (j c)} {g : ∀ c, (𝓛 c).G (j c)} {w : ∀ c, (𝓛 c).W (j c)}
  {ρ : ∀ c, ((𝓛 c).move (j c)).Coins} {u : ∀ c, ((𝓛 c).move (j c)).Child}

theorem pull (h : Computed e 𝓛) (φ : γ' → γ) (hφ : PTree e' fun c => e (φ c)) : Computed e' fun c => 𝓛 (φ c) := by
  obtain ⟨α, _, family, a, h, ha, rfl⟩ := h
  exact ⟨α, _, family, _, h, ha.pull φ hφ, rfl⟩

@[ptime] theorem length : Computed e 𝓛 → PTime e fun c => (𝓛 c).L := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩; exact h.length.call ha

@[ptime] theorem top : Computed e 𝓛 → PApprox e fun c => (𝓛 c).top := by
  rintro ⟨_, _, _, a, h, ha, rfl⟩; exact (nearlySamplable_iff.1 h.top).pull a ha

theorem short : Computed e 𝓛 → PTime e j → Bounded e fun c => (𝓛 c).X (j c) ⊕ (𝓛 c).G (j c) ⊕ (𝓛 c).W (j c) := by
  rintro ⟨_, _, _, a, h, ha, rfl⟩ hj; exact (short_iff.1 h.short).pull (fun c => (a c, j c)) (ha.pair hj)

private theorem summands {β β' : γ → Type} [∀ c, Coded (β c)] [∀ c, Coded (β' c)] (h : Bounded e fun c => β c ⊕ β' c) :
    Bounded e β ∧ Bounded e β' :=
  let ⟨b, hb, le⟩ := h
  ⟨⟨b, hb, fun c x => le_trans (Nat.le_succ_of_le (Nat.le_add_left ..)) (le c (.inl x))⟩,
    ⟨b, hb, fun c x => le_trans (Nat.le_succ_of_le (Nat.le_add_left ..)) (le c (.inr x))⟩⟩

@[ptime] theorem short_objects (h : Computed e 𝓛) (hj : PTime e j) : Bounded e fun c => (𝓛 c).X (j c) :=
  (summands (h.short hj)).1

@[ptime] theorem short_masks (h : Computed e 𝓛) (hj : PTime e j) : Bounded e fun c => (𝓛 c).G (j c) :=
  (summands (summands (h.short hj)).2).1

@[ptime] theorem short_witnesses (h : Computed e 𝓛) (hj : PTime e j) : Bounded e fun c => (𝓛 c).W (j c) :=
  (summands (summands (h.short hj)).2).2

@[ptime] theorem short_coins : Computed e 𝓛 → PTime e j → Bounded e fun c => ((𝓛 c).move (j c)).Coins := by
  rintro ⟨_, _, _, a, h, ha, rfl⟩ hj; exact (short_iff.1 h.moves.short).pull (fun c => (a c, j c)) (ha.pair hj)

@[ptime] theorem children : Computed e 𝓛 → PTime e j → Listed e fun c => ((𝓛 c).move (j c)).Child := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj; exact h.moves.children.call (ha.pair hj)

@[ptime] theorem blank_object : Computed e 𝓛 → PTime e j → PTime e fun c => (default : (𝓛 c).X (j c)) := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj; exact h.blank.call (ha.pair hj)

@[ptime] theorem blank_coins : Computed e 𝓛 → PTime e j → PTime e fun c => (default : ((𝓛 c).move (j c)).Coins) := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj; exact h.moves.blank.call (ha.pair hj)

@[ptime] theorem objects : Computed e 𝓛 → PTime e j → PApprox e fun c => (𝓛 c).μ (j c) := by
  rintro ⟨_, _, _, a, h, ha, rfl⟩ hj; exact (nearlySamplable_iff.1 h.objects).pull (fun c => (a c, j c)) (ha.pair hj)

@[ptime] theorem masks : Computed e 𝓛 → PTime e j → PUniform e fun c => (𝓛 c).G (j c) := by
  rintro ⟨_, _, _, a, h, ha, rfl⟩ hj
  exact ⟨_, _, (nearlySamplable_iff.1 h.masks).pull (fun c => (a c, j c)) (ha.pair hj)⟩

@[ptime] theorem coins : Computed e 𝓛 → PTime e j → PApprox e fun c => ((𝓛 c).move (j c)).coins := by
  rintro ⟨_, _, _, a, h, ha, rfl⟩ hj
  exact (nearlySamplable_iff.1 h.moves.coins).pull (fun c => (a c, j c)) (ha.pair hj)

@[ptime] theorem mask :
    Computed e 𝓛 → PTime e j → PTime e g → PTime e x → PTime e fun c => (𝓛 c).mask (j c) (g c) (x c) := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj hg hx; exact h.mask.call (ha.pair hj) (hg.pair hx)

@[ptime] theorem maskWitness :
    Computed e 𝓛 → PTime e j → PTime e g → PTime e w → PTime e fun c => (𝓛 c).maskWitness (j c) (g c) (w c) := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj hg hw; exact h.maskWitness.call (ha.pair hj) (hg.pair hw)

@[ptime] theorem child : Computed e 𝓛 → PTime e j → PTime e u → PTime e x → PTime e ρ →
    PTime e fun c => ((𝓛 c).move (j c)).child (u c) (x c) (ρ c) := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj hu hx hρ; exact h.moves.child.call (ha.pair hj) (hu.pair (hx.pair hρ))

@[ptime] theorem correct : Computed e 𝓛 → PTime e j → PTime e x → PTime e w → PTime e ρ →
    PTime e fun c => ((𝓛 c).move (j c)).correct (x c) (w c) (ρ c) := by
  rintro ⟨_, _, _, _, h, ha, rfl⟩ hj hx hw hρ; exact h.moves.correct.call (ha.pair hj) (hx.pair (hw.pair hρ))

@[ptime] theorem test : Computed e 𝓛 → PTime e j → PTime e x → PDec e fun c => (𝓛 c).Z (j c) (x c) := by
  rintro ⟨α, _, family, a, h, ha, rfl⟩ hj hx
  have input : PTime e fun c => (⟨(a c, j c), x c⟩ : Σ l : α × ℕ, (family l.1).X l.2) := PTree.node (ha.pair hj) hx
  exact h.test.call input

end Computed

/-! ## The parties -/

section
variable {𝓛 : γ → Ladder} {B : ∀ c, (𝓛 c).Bob} {ρ : ∀ c (j : (𝓛 c).Round), (𝓛 c).Coins j} {s : γ → Strategy}
  {replies : ∀ c (j : (𝓛 c).Round), (𝓛 c).Reply j} {t : ∀ c, List (𝓛 c).Message} {j : γ → ℕ} {r : ∀ c, (𝓛 c).Round}

private theorem ptime_route_succ (lt : ∀ c, j c + 1 < (𝓛 c).L) (h : Computed e 𝓛) (hB : PTime e B) (hρ : PTime e ρ)
    (hj : PTime e j) (before : PTime e fun c => (B c).route (ρ c) (j c) (Nat.lt_of_succ_lt (lt c))) :
    PTime e fun c => (B c).route (ρ c) (j c + 1) (lt c) := by
  simp only [Bob.route]
  polytime

@[ptime] theorem ptime_route {lt : ∀ c, j c < (𝓛 c).L} (h : Computed e 𝓛) (hB : PTime e B) (hρ : PTime e ρ)
    (hj : PTime e j) : PTime e fun c => (B c).route (ρ c) (j c) (lt c) := by
  let state (c i) : Option ((𝓛 c).X i × (𝓛 c).W i) := if h : i < (𝓛 c).L then some ((B c).route (ρ c) i h) else none
  have state_eq (c i) (le : i ≤ j c) : state c i = some ((B c).route (ρ c) i (le.trans_lt (lt c))) := dite_eq_left _
  obtain ⟨b, hb, short⟩ := Bounded.uniform (β := fun c i => Option ((𝓛 c).X i × (𝓛 c).W i)) (by polytime) hj.pbound
  have start : PTime e fun c => some (B c).start := by polytime
  refine .of_some ((PTime.trajectory (σ := state) hj (start.congr fun c => state_eq c 0 (Nat.zero_le _)) hb
    (fun c i le => short c i le _) ?_).congr fun c => (state_eq c _ le_rfl).symm)
  -- A step is given the parameters, the level and the state.
  let code (p : Σ c, Fin (j c)) : Tree := .node (.node (e p.1) (enc p.2)) (enc (state p.1 p.2))
  have given : PTree code code := .self
  have base : PTree code fun p => e p.1 := given.fst.fst
  have before : PTime code fun p => some ((B p.1).route (ρ p.1) p.2 (p.2.2.trans (lt p.1))) :=
    given.snd.congr fun p => congrArg enc (state_eq p.1 _ p.2.2.le).symm
  exact (ptime_route_succ (e := code) (j := fun p => p.2) (fun p => Nat.lt_of_le_of_lt p.2.2 (lt p.1)) (h.pull _ base)
    (hB.pull _ base) (hρ.pull _ base) given.fst.snd before.of_some).some.congr fun p => state_eq p.1 _ p.2.2

@[ptime] theorem ptime_correctAnswer (h : Computed e 𝓛) (hB : PTime e B) (he : PTime e replies) (hr : PTime e r) :
    PTime e fun c => (B c).correctAnswer (replies c) (r c) := by
  simp only [Bob.correctAnswer, Bob.choice]
  polytime

private theorem ptime_request_succ (lt : ∀ c, j c + 1 < (𝓛 c).L) (h : Computed e 𝓛) (hB : PTime e B) (hs : PTime e s)
    (he : PTime e replies) (hj : PTime e j) : PTime e fun c => (B c).request (s c) (replies c) ⟨j c + 1, lt c⟩ := by
  simp only [Bob.request]
  polytime

@[ptime] theorem ptime_request (h : Computed e 𝓛) (hB : PTime e B) (hs : PTime e s) (he : PTime e replies)
    (hr : PTime e r) : PTime e fun c => (B c).request (s c) (replies c) (r c) := by
  have same (c) (r' : (𝓛 c).Round) (eq : (r c).val = r') :=
    congrArg (fun r => enc ((B c).request (s c) (replies c) r)) (Fin.ext eq)
  have start : PTime e fun c => (B c).start.1 := by polytime
  have pred : PTime e fun c => (r c).val - 1 := by polytime
  refine (PDec.eq hr.finVal (.const 0)).branch (PTree.congr start.restrict fun c => same c ⟨0, (r c).pos⟩ c.2) ?_
  have lt (c : {c // (r c).val ≠ 0}) : (r c).val - 1 + 1 < (𝓛 c).L := by have := c.2; omega
  exact PTree.congr (ptime_request_succ lt (h.pull _ ptree_sub) hB.restrict hs.restrict he.restrict pred.restrict)
    fun c => same c ⟨_, lt c⟩ (Nat.succ_pred c.2).symm

@[ptime] theorem ptime_guess (h : Computed e 𝓛) (hB : PTime e B) (hs : PTime e s) (he : PTime e replies) :
    PTime e fun c => (B c).guess (s c) (replies c) := by
  unfold Bob.guess
  polytime

@[ptime] theorem ptime_requestIn (h : Computed e 𝓛) (ht : PTime e t) (hr : PTime e r) :
    PTime e fun c => requestIn (t c) (r c) := by
  unfold requestIn
  polytime

@[ptime] theorem ptime_replyIn (h : Computed e 𝓛) (ht : PTime e t) : PTime e fun c => replyIn (t c) := by
  unfold replyIn
  polytime

@[ptime] theorem ptime_bob_says {κ : γ → F2} (h : Computed e 𝓛) (hB : PTime e B) (hs : PTime e s) (hκ : PTime e κ)
    (ht : PTime e t) : PTime e fun c => (B c).says (s c) (κ c) (t c) := by
  unfold Bob.says
  polytime

@[ptime] theorem ptime_alice_says {A : ∀ c, (𝓛 c).Alice} {a : γ → F2} (h : Computed e 𝓛) (hA : PTime e A)
    (ha : PTime e a) (ht : PTime e t) : PTime e fun c => (A c).says (a c) (t c) := by
  unfold Alice.says Alice.reply
  polytime

@[ptime] theorem pApprox_alice (h : Computed e 𝓛) : PApprox e fun c => (𝓛 c).alice := by
  unfold alice
  polytime

@[ptime] theorem pApprox_bob (h : Computed e 𝓛) : PApprox e fun c => (𝓛 c).bob := by
  unfold bob
  polytime

@[ptime] theorem bounded_message (h : Computed e 𝓛) : Bounded e fun c => (𝓛 c).Message :=
  Bounded.of_codes (φ := fun c (m : (𝓛 c).Message) => (m.request, m.reply, m.last)) (by polytime) fun _ _ => rfl

@[ptime] theorem ptime_N (h : Computed e 𝓛) (hj : PTime e j) : PTime e fun c => (𝓛 c).N (j c) := by
  unfold N Λ
  polytime

end

theorem IsEfficient.runsInPolyTime {α : Type} [Coded α] {𝓛 : α → Ladder} (h : IsEfficient 𝓛) :
    WalkRunsInPolyTime 𝓛 := by
  have computed : Computed enc fun p : α × ℕ => 𝓛 p.1 := h.computed.pull _ PTree.self.fst
  constructor <;> (try dsimp only [walk]) <;> efficiently

end Ladder
end TensorIsomorphism
