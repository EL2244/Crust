import OneWayActions.Attack.Executions

/-!
# Exchanging one party between twins

Take twins in which Eve has missed no intersection query, and which do not clash. Exchange Bob's coins between them, together
with the entries that he has touched. Nobody notices: in each of the two new executions, Alice, Bob and Eve see what they saw
in one of the old ones. The new pair is as likely as the old one. This takes the place of the product form and of the density
argument in the paper's proof of Lemma 5.4.
-/

noncomputable section
namespace OneWayActions.Attack
open Cryptography Classical

variable {I C V : Type} [Entries I]

/-- The party `p` has the same coins in `y` as in `x`, and gets the same replies to the listed lookups. -/
structure Execution.Replays (y x : Execution I C) (p : Party) (lookups : List (Lookup I)) : Prop where
  coins : y.coins p = x.coins p
  reply : ∀ a ∈ lookups, y.table.reply a = x.table.reply a

theorem Execution.Replays.mono {y x : Execution I C} {p : Party} {l l' : List (Lookup I)} (h : y.Replays x p l')
    (sub : l ⊆ l') : y.Replays x p l :=
  ⟨h.coins, fun a mem => h.reply a (sub mem)⟩

/-- Every entry of `G` comes from `F` or from `F'`. -/
def IsMixture (G F F' : Table I) : Prop := ∀ i, G i = F i ∨ G i = F' i

/-- A moment in the attack: what Eve sees, and which lookups each party has made so far. -/
structure Stage (T : Target I C) (V : Type) where
  view : Execution I C → V
  asked : Party → Execution I C → List (Lookup I)
  asked_subset : ∀ p x, asked p x ⊆ T.lookups x
  /-- A party acts on its coins, on its replies and on what is public. -/
  asked_eq : ∀ {p x y}, view y = view x → y.Replays x p (asked p x) → asked p y = asked p x
  /-- Cut and paste: one can combine the parties from two executions with the same view. -/
  view_eq : ∀ {p x x' y}, view x' = view x → IsMixture y.table x.table x'.table →
    y.Replays x p (asked p x) → y.Replays x' (!p) (asked (!p) x') → view y = view x

namespace Stage
variable {T : Target I C} (S : Stage T V) (p : Party)

/-- The execution that has the party `p` from `x`, and the other party from `x'`. -/
def graft (x x' : Execution I C) : Execution I C where
  table i := if x.Touches (S.asked (!p) x) i ∨ x'.Touches (S.asked (!p) x') i then x'.table i else x.table i
  coins := Function.update x.coins (!p) (x'.coins (!p))

theorem isMixture_graft (x x' : Execution I C) : IsMixture (S.graft p x x').table x.table x'.table :=
  fun _ => (ite_eq_or_eq _ _ _).symm

theorem touches_lookups {p : Party} {x : Execution I C} {i : I} (touches : x.Touches (S.asked p x) i) :
    x.Touches (T.lookups x) i :=
  touches.imp fun _ h => ⟨S.asked_subset p x h.1, h.2⟩

variable [Finite C] [Nonempty C]

/-- If `p` makes the lookup `a`, that is an intersection query which Eve has missed. -/
def Missed (x : Execution I C) (a : Lookup I) : Prop :=
  ∃ i, a.Hits x.table i ∧ x.Touches (S.asked (!p) x) i ∧ ¬T.Known S.view (S.view x) i

/-- The paper's event `Good`: so far Eve has missed no intersection query. -/
def Good (x : Execution I C) : Prop := ∀ p, ∀ a ∈ S.asked p x, ¬S.Missed p x a

/-- Eve does not come to miss anything by seeing more. -/
theorem Good.mono {S S' : Stage T V} {x : Execution I C} (good : S.Good x) (same : ∀ p, S'.asked p x = S.asked p x)
    (sharper : ∀ y, S'.view y = S'.view x → S.view y = S.view x) : S'.Good x := by
  rintro p a mem ⟨i, hits, touches, unknown⟩
  rw [same] at mem touches
  exact good p a mem ⟨i, hits, touches, fun known => unknown (known.mono sharper)⟩

/-- The two executions are twins that do not clash. -/
structure Apart (x x' : Execution I C) : Prop where
  mem : x ∈ T.executions.support
  mem' : x' ∈ T.executions.support
  view : S.view x' = S.view x
  noClash : ¬T.Clash S.view x x'
  noClash' : ¬T.Clash S.view x' x

/-- Twins are apart, unless they clash in one of the two directions. -/
theorem pr_not_apart_le : ((twins T.executions S.view).pr fun x => ¬S.Apart x.1 x.2) ≤ 2 * T.clashRate S.view :=
  calc ((twins T.executions S.view).pr fun x => ¬S.Apart x.1 x.2)
      ≤ (twins T.executions S.view).pr fun x => T.Clash S.view x.1 x.2 ∨ T.Clash S.view x.2 x.1 := by
        refine Law.pr_mono_support _ fun x mem notApart => ?_
        obtain ⟨first, second, same⟩ := of_mem_support_twins mem
        by_contra neither
        exact notApart ⟨first, second, same, (not_or.1 neither).1, (not_or.1 neither).2⟩
    _ ≤ _ := Law.pr_or_le _ _ _
    _ = 2 * T.clashRate S.view := by rw [pr_twins_swap _ _ (T.Clash S.view), two_mul, Target.clashRate]

namespace Apart
variable {S p} {x x' : Execution I C} (apart : S.Apart x x')
include apart

theorem symm : S.Apart x' x := ⟨apart.mem', apart.mem, apart.view.symm, apart.noClash', apart.noClash⟩

/-- Twins agree on the entries that Eve knows. -/
theorem table_eq {i : I} (known : T.Known S.view (S.view x) i) : x'.table i = x.table i := by
  obtain ⟨y, only⟩ := known
  rw [only x apart.mem rfl, only x' apart.mem' apart.view]

/-- A lookup of `x` hits nothing new in a mixture of the two tables, since that would be a clash. So its reply stays the
same, provided that the mixture keeps the unknown entries that it hits in `x`. -/
theorem reply_eq {G : Table I} (mixture : IsMixture G x.table x'.table) {a : Lookup I} (mem : a ∈ T.lookups x)
    (keeps : ∀ i, a.Hits x.table i → ¬T.Known S.view (S.view x) i → G i = x.table i) : G.reply a = x.table.reply a := by
  refine reply_eq_iff.2 fun i hits => (mixture i).elim id fun other => ?_
  by_cases known : T.Known S.view (S.view x) i
  · exact other.trans (apart.table_eq known)
  refine keeps i (hits.elim (fun new => ?_) id) known
  cases a with
  | read j => exact new
  | invert y =>
    obtain ⟨encoding, rfl⟩ := new
    exact absurd ⟨i, apart.view ▸ known, .inr ⟨encoding, other ▸ mem⟩⟩ apart.noClash

/-- The party that stays notices nothing, unless it makes an intersection query that Eve has missed. -/
theorem reply_graft {a : Lookup I} (mem : a ∈ T.lookups x) (notMissed : ¬S.Missed p x a) :
    (S.graft p x x').table.reply a = x.table.reply a := by
  refine apart.reply_eq (S.isMixture_graft p x x') mem fun i hits unknown => ite_eq_right ?_
  rintro (touches | touches)
  · exact notMissed ⟨i, hits, touches, unknown⟩
  · exact apart.noClash ⟨i, apart.view ▸ unknown, .inl ⟨⟨a, mem, hits⟩, S.touches_lookups touches⟩⟩

theorem graft_replays_left (good : S.Good x) : (S.graft p x x').Replays x p (S.asked p x) :=
  ⟨by simp [graft], fun a mem => apart.reply_graft (S.asked_subset p x mem) (good p a mem)⟩

/-- The party that moves notices nothing, since it brings its entries along. -/
theorem graft_replays_right : (S.graft p x x').Replays x' (!p) (S.asked (!p) x') :=
  ⟨by simp [graft], fun a mem => apart.symm.reply_eq (fun i => (S.isMixture_graft p x x' i).symm)
    (S.asked_subset _ x' mem) fun _ hits _ => ite_eq_left (.inr ⟨a, mem, hits⟩)⟩

/-- Eve notices nothing. -/
theorem view_graft (good : S.Good x) : S.view (S.graft p x x') = S.view x :=
  S.view_eq apart.view (S.isMixture_graft p x x') (apart.graft_replays_left good) apart.graft_replays_right

/-- The party that moves touches the same entries as before. -/
theorem touches_graft (good : S.Good x) (i : I) :
    (S.graft p x x').Touches (S.asked (!p) (S.graft p x x')) i ↔ x'.Touches (S.asked (!p) x') i := by
  rw [S.asked_eq ((apart.view_graft good).trans apart.view.symm) apart.graft_replays_right]
  refine exists_congr fun a => and_congr_right fun mem => ?_
  have same := reply_eq_iff.1 (apart.graft_replays_right.reply a mem) i
  exact ⟨fun hits => (a.hits_congr (same (.inl hits))).1 hits, fun hits => (a.hits_congr (same (.inr hits))).2 hits⟩

/-- The new execution is a possible one. -/
theorem graft_mem : S.graft p x x' ∈ T.executions.support := by
  have first := apart.mem
  have second := apart.mem'
  rw [T.mem_support_executions, mem_support_redraw] at first second ⊢
  constructor <;> intro i hi <;> rcases S.isMixture_graft p x x' i with eq | eq <;> rw [eq]
  exacts [first.1 i hi, second.1 i hi, first.2 i hi, second.2 i hi]

/-- A second exchange undoes the first. -/
theorem graft_graft (good : S.Good x) (good' : S.Good x') : S.graft p (S.graft p x x') (S.graft p x' x) = x := by
  refine Execution.ext (funext fun i => ?_) (by simp [graft])
  rw [graft]
  simp only [apart.touches_graft good, apart.symm.touches_graft good']
  by_cases touches : x.Touches (S.asked (!p) x) i <;> by_cases touches' : x'.Touches (S.asked (!p) x') i <;>
    simp [graft, touches, touches']

end Apart

/-- **The exchange lemma.** No event is likelier for the exchanged pair than for twins. -/
theorem pr_exchange_le (E : Execution I C → Execution I C → Prop) :
    ((twins T.executions S.view).pr fun x =>
      (S.Apart x.1 x.2 ∧ S.Good x.1 ∧ S.Good x.2) ∧ E (S.graft p x.1 x.2) (S.graft p x.2 x.1)) ≤
    (twins T.executions S.view).pr fun x => E x.1 x.2 := by
  refine pr_and_comp_le_of_involutive (μ := twins T.executions S.view)
    (good := fun x => S.Apart x.1 x.2 ∧ S.Good x.1 ∧ S.Good x.2) (f := fun x => (S.graft p x.1 x.2, S.graft p x.2 x.1))
    ?_ fun x => E x.1 x.2
  rintro ⟨x, x'⟩ - ⟨apart, good, good'⟩
  dsimp only at apart good good' ⊢
  refine ⟨Prod.ext (apart.graft_graft good good') (apart.symm.graft_graft good' good), ?_⟩
  have same : S.view (S.graft p x' x) = S.view (S.graft p x x') := by
    rw [apart.view_graft good, apart.symm.view_graft good', apart.view]
  rw [mass_twins apart.graft_mem same, mass_twins apart.mem apart.view, apart.view_graft good,
    T.mass_executions apart.graft_mem apart.mem, T.mass_executions apart.symm.graft_mem apart.mem']

end Stage
end OneWayActions.Attack
