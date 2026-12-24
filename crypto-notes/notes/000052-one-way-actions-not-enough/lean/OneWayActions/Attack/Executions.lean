import OneWayActions.Attack.Twins
import OneWayActions.Tables.Luck
import OneWayActions.Models.QueryProtocols

/-!
# What Eve knows about an execution

Eve has some view of an execution of a protocol. The view is *light* if no lookup that she could make next is likely to find
anything: neither an entry that the parties use and she does not know, nor an encoding that is new to her. Then an execution
and its twin hardly ever have anything in common, beyond what she knows.
-/

noncomputable section
namespace OneWayActions.Attack
open Cryptography Classical

/-- All that an execution depends on. -/
@[ext] structure Execution (I C : Type) where
  table : Table I
  coins : Party → C

/-- The protocol under attack. Its table is `base`, with fresh strings in the entries `drawn`. -/
structure Target (I C : Type) where
  protocol : QueryProtocol (Lookup I) (I → Option (List Bool)) C
  drawn : Finset I
  base : Table I

variable {I C V V' : Type} [Entries I]

/-- One of the lookups hits the entry `i`. -/
def Execution.Touches (x : Execution I C) (lookups : List (Lookup I)) (i : I) : Prop := ∃ a ∈ lookups, a.Hits x.table i

/-- An entry that is touched and never read has been guessed. -/
theorem Execution.Touches.guesses {x : Execution I C} {lookups : List (Lookup I)} {i : I} (touches : x.Touches lookups i)
    (unread : .read i ∉ lookups) : IsEncoding i ∧ Guesses lookups i (x.table i) := by
  obtain ⟨j | y, mem, hits⟩ := touches
  · obtain rfl : i = j := hits
    exact absurd mem unread
  · obtain ⟨encoding, rfl⟩ := hits
    exact ⟨encoding, guesses_of_notMem mem unread⟩

namespace Target
variable (T : Target I C)

/-- The lookups of both parties, from the beginning to the end. -/
def lookups (x : Execution I C) : List (Lookup I) := (T.protocol.play x.coins).asked x.table.reply

/-- There are at most `n` of them. -/
def AtMost (n : ℕ) : Prop := ∀ x, (T.lookups x).length ≤ n

variable [Finite C] [Nonempty C]

/-- A random execution. -/
def executions : Law (Execution I C) := ((redraw T.drawn T.base).prod (unif (Party → C))).map fun x => ⟨x.1, x.2⟩

theorem mem_support_executions {x : Execution I C} :
    x ∈ T.executions.support ↔ x.table ∈ (redraw T.drawn T.base).support := by
  simp only [executions, Law.mem_support_map, Law.mem_support_prod, mem_support_unif, and_true]
  exact ⟨fun ⟨_, mem, eq⟩ => eq ▸ mem, fun mem => ⟨(x.table, x.coins), mem, rfl⟩⟩

/-- All the executions that can occur are equally likely. -/
theorem mass_executions {x y : Execution I C} (hx : x ∈ T.executions.support) (hy : y ∈ T.executions.support) :
    T.executions.mass x = T.executions.mass y := by
  have mass (z : Execution I C) :
      T.executions.mass z = (redraw T.drawn T.base).mass z.table * (unif (Party → C)).mass z.coins :=
    (Law.mass_map_of_injective ((redraw T.drawn T.base).prod (unif (Party → C)))
      (f := fun x => Execution.mk x.1 x.2) (fun _ _ eq => Prod.ext_iff.2 (Execution.mk.inj eq))
      (z.table, z.coins)).trans (Law.mass_prod _ _ _)
  rw [mass, mass, mass_redraw (T.mem_support_executions.1 hx), mass_redraw (T.mem_support_executions.1 hy), mass_unif',
    mass_unif']

/-- Luck is rare, also for an algorithm that is given the coins. -/
theorem pr_lucky_le {α : Type} (M : (Party → C) → TableAlg I α) {n : ℕ}
    (few : ∀ x : Execution I C, ((M x.coins).asked x.table.reply).length ≤ n) :
    (T.executions.pr fun x => Lucky T.drawn x.table ((M x.coins).asked x.table.reply)) ≤ n * density T.drawn := by
  rw [executions, Law.pr_map, Law.pr_prod']
  exact Law.ex_le_const _ fun coins => (OneWayActions.pr_lucky_le T.drawn T.base (M coins) n).trans'
    (Law.pr_mono _ fun F lucky => ⟨few ⟨F, coins⟩, lucky⟩)

/-! ## Views -/

variable (view : Execution I C → V)

/-- The view `v` determines what is in the entry `i`. -/
def Known (v : V) (i : I) : Prop := ∃ y, ∀ x ∈ T.executions.support, view x = v → x.table i = y

/-- The lookup `a` would show Eve an entry that the parties touch, or an encoding, that she does not know yet. -/
def Finds (a : Lookup I) (x : Execution I C) : Prop :=
  ∃ i, a.Hits x.table i ∧ ¬T.Known view (view x) i ∧ (a = .read i → x.Touches (T.lookups x) i)

/-- There is no heavy query: however Eve chooses her next lookup, it finds something with probability at most `γ`. -/
def IsLight (γ : ℝ) : Prop := ∀ next : V → Lookup I, (T.executions.pr fun x => T.Finds view (next (view x)) x) ≤ γ

/-- At an entry that Eve does not know, the parties in `x` touch what those in `x'` touch, or invert the encoding of `x'`. -/
def Clash (x x' : Execution I C) : Prop :=
  ∃ i, ¬T.Known view (view x') i ∧
    (x.Touches (T.lookups x) i ∧ x'.Touches (T.lookups x') i ∨ IsEncoding i ∧ .invert (x'.table i) ∈ T.lookups x)

/-- The probability that twins clash. -/
def clashRate : ℝ := (twins T.executions view).pr fun x => T.Clash view x.1 x.2

variable {T view}

theorem mem_drawn_of_not_known {v : V} {i : I} (unknown : ¬T.Known view v i) : i ∈ T.drawn := by
  by_contra fixed
  exact unknown ⟨T.base i, fun x mem _ => (mem_support_redraw.1 (T.mem_support_executions.1 mem)).2 i fixed⟩

/-- What is known stays known when the view gets sharper. -/
theorem Known.mono {view' : Execution I C → V'} {x : Execution I C} {i : I} (known : T.Known view (view x) i)
    (sharper : ∀ y, view' y = view' x → view y = view x) : T.Known view' (view' x) i :=
  known.imp fun _ h y mem same => h y mem (sharper y same)

/-- Barring luck, a clash means that a lookup from the first execution finds something in the second. -/
theorem Clash.lucky_or_finds {x x' : Execution I C} (clash : T.Clash view x x') :
    Lucky T.drawn x.table (T.lookups x) ∨ ∃ a ∈ T.lookups x, T.Finds view a x' := by
  obtain ⟨i, unknown, ⟨touches, touches'⟩ | ⟨encoding, inverts⟩⟩ := clash
  · by_cases read : .read i ∈ T.lookups x
    · exact .inr ⟨_, read, i, rfl, unknown, fun _ => touches'⟩
    · exact .inl ⟨i, mem_drawn_of_not_known unknown, touches.guesses read⟩
  · exact .inr ⟨_, inverts, i, ⟨encoding, rfl⟩, unknown, nofun⟩

/-- **With a light view, twins rarely clash.** Otherwise Eve could find something by making a lookup from a twin. -/
theorem IsLight.clashRate_le {γ : ℝ} {n : ℕ} (light : T.IsLight view γ) (few : T.AtMost n) :
    T.clashRate view ≤ n * (density T.drawn + γ) := by
  rw [mul_add]
  refine (Law.pr_le_add _ fun _ clash => Clash.lucky_or_finds clash).trans (add_le_add ?_ ?_)
  · exact (pr_twins_fst _ _ fun x : Execution I C => Lucky T.drawn x.table (T.lookups x)).trans_le
      (T.pr_lucky_le T.protocol.play few)
  obtain ⟨twin, best⟩ := exists_pr_twins_le_pr T.executions view fun x x' => ∃ a ∈ T.lookups x, T.Finds view a x'
  let next (k : ℕ) (v : V) : Lookup I := (T.lookups (twin v)).getD k (.invert [])
  calc _ ≤ _ := best
    _ ≤ T.executions.pr fun x => ∃ k ∈ Finset.range n, T.Finds view (next k (view x)) x := by
        refine Law.pr_mono _ fun x ⟨a, mem, finds⟩ => ?_
        obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem mem
        exact ⟨k, Finset.mem_range.2 (lt.trans_le (few _)), by simpa [next, lt] using finds⟩
    _ ≤ (Finset.range n).card * γ := Law.pr_exists_mem_le_card_mul _ _ fun k _ => light (next k)
    _ = n * γ := by rw [Finset.card_range]

end Target
end OneWayActions.Attack
