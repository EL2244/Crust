import ConcreteGap.Circuit.Session
import ConcreteGap.Extraction.Field
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# From a session to a protocol

Once both parties hold the key, the coins are numbered by their places in a list, and the session becomes a `Protocol`.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

/-- The place of a name in a list. -/
def placeOf (names : List Name) (c : Name) : ℕ := @List.idxOf _ instBEqOfDecidableEq c names

variable (names : List Name)

/-- The coins by name. -/
def named (x : Fin names.length → F2) (c : Name) : F2 := pad x (placeOf names c)

theorem getElem_placeOf {c : Name} (h : placeOf names c < names.length) : names[placeOf names c] = c :=
  @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ h

/-- A wire of a circuit with `s` gates and numbered coins. -/
def numbered (s : ℕ) (w : Wire Name) : Fin names.length ⊕ F2 ⊕ Fin s :=
  w.elim (fun c => if h : placeOf names c < names.length then .inl ⟨_, h⟩ else .inr (.inl 0))
    fun w => .inr (w.elim .inl fun g => if h : g < s then .inr ⟨g, h⟩ else .inl 0)

variable (gates : List (Step Name)) (owner : ℕ → Party) (key : Party → ℕ → Wire Name)

/-- The finished protocol. -/
abbrev finished : Protocol 128 where
  coins := names.length
  gates := gates.length
  circuit :=
    { op g := gates[g.1].1
      left g := numbered names _ (freeze g gates[g.1].2.1)
      right g := numbered names _ (freeze g gates[g.1].2.2)
      out k := numbered names _ (freeze gates.length (key k.1 k.2)) }
  owner v := Sum.elim (fun i : Fin names.length => names[i.1].1) (fun g : Fin gates.length => owner g) v

theorem numbered_elim {s : ℕ} (x : Fin names.length → F2) (v : Fin s → F2) (w : Wire Name) :
    (numbered names s w).elim x (Sum.elim id v) = carried (named names x) (pad v) w := by
  rcases w with c | _ | g
  · by_cases h : placeOf names c < names.length <;> simp [numbered, carried, named, pad, h]
  · rfl
  · by_cases h : g < s <;> simp [numbered, carried, pad, h]

/-- The gates of the finished protocol satisfy the equations of the session. -/
theorem solves_finished (x : Fin names.length → F2) :
    Solves gates (named names x) (pad ((finished names gates owner key).circuit.value x)) := fun g hg => by
  have earlier (v : Fin gates.length → F2) (w) :
      fetch (named names x) (pad fun i => if i < ⟨g, hg⟩ then v i else 0) g w = fetch (named names x) (pad v) g w := by
    rcases w with _ | _ | i
    · rfl
    · rfl
    · exact if_ctx_congr .rfl (fun h => by simp [pad_of_lt _ (h.trans hg), h]) fun _ => rfl
  rw [pad_of_lt _ hg, Gates.value]
  simp only [numbered_elim, carried_freeze, earlier]

/-- A wire that its user may use but does not own carries a bit that may be shown. -/
theorem MayUse.shown {R : Runs} {n : ℕ} {w : Wire Name} (v : (finished names gates owner key).Node)
    (may : MayUse R n gates owner (!(finished names gates owner key).owner v) w)
    (same : numbered names _ w = (finished names gates owner key).wire v) :
    ∃ f, R.MayShow f ∧ ∀ x (ω : R.Run n), R.coin ω = named names x →
      v.elim x ((finished names gates owner key).circuit.value x) = f ω := by
  rcases may with own | ⟨f, shown, value⟩
  · exfalso
    rcases w with c | _ | g <;> rcases v with i | i <;>
      simp only [numbered, Protocol.wire, Sum.elim_inl, Sum.elim_inr] at same own
    all_goals (try split at same) <;> cases same
    · simp [getElem_placeOf] at own
    · simp at own
  · refine ⟨f, shown, fun x ω coins => .trans ?_ (value ω _ (coins ▸ solves_finished names gates owner key x))⟩
    rw [coins, ← numbered_elim, same]
    cases v <;> rfl

/-- A session that ends with a key is a family of protocols, printed in polynomial time. -/
theorem Session.finish {R : Runs} {ι : Type} [Coded ι] {Γ : Scope (Side R) ι} {t : ℕ → ℕ} {key : Side R → ℕ → F2}
    (session : Session (Γ.push (fun _ i => i < 128) key) t) (names : ℕ → List Name) (hnames : PTime enc names) :
    ∃ P : ℕ → Protocol 128, PTime enc P ∧ ∀ n, (P n).coins = (names n).length ∧ (P n).gates ≤ t n ∧
      ∃ shown : (P n).PublicNode → R.Run n → F2, (∀ v, R.MayShow (shown v)) ∧
        ∀ x ω, R.coin ω = (fun c => pad x (placeOf (names n) c)) →
          (∀ v, (P n).transcript x v = shown v ω) ∧ ∀ X i, (P n).key X x i = key ⟨n, ω, X⟩ i := by
  obtain ⟨-, gates, owner, wire, hgates, howner, hwire, right⟩ := session
  let P (n) := finished (names n) (gates n) (owner n) fun X i => wire n X (.inr i)
  have printed : PTime enc P := by
    have hplace : PTime (ext enc fun _ => Name) fun p => placeOf (names p.1) p.2 := PTime.var.idxOf hnames.weaken
    have circuit : UGates enc fun n => (P n).circuit := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [P, numbered, freeze] <;> ptime
    have owners : PTime enc fun n (v : Fin (names n).length ⊕ Fin (gates n).length) =>
      Sum.elim (fun i : Fin (names n).length => (names n)[i.1].1) (fun g : Fin (gates n).length => owner n g) v := by ptime
    exact PTree.node hnames.length (.node hgates.length (.node (circuit.ptime (.const _)) owners))
  refine ⟨P, printed, fun n => ?_⟩
  obtain ⟨size, args, wires, holds⟩ := right n
  have public_node (v : (P n).PublicNode) : ∃ f, R.MayShow f ∧ ∀ x (ω : R.Run n), R.coin ω = named (names n) x →
      (P n).transcript x v = f ω := by
    obtain ⟨v, ⟨g, user, left | right⟩ | ⟨i, out⟩⟩ := v
    · exact MayUse.shown _ _ _ _ v (user ▸ (args g g.2).1) left
    · exact MayUse.shown _ _ _ _ v (user ▸ (args g g.2).2) right
    · exact MayUse.shown _ _ _ _ v (wires _ _) out
  choose shown fit value using public_node
  refine ⟨rfl, size, shown, fit, fun x ω (coins : _ = named (names n) x) => ⟨fun v => value v x ω coins, fun X i => ?_⟩⟩
  refine .trans ?_ ((holds ω X _ (coins ▸ solves_finished _ _ (owner n) (fun X i => wire n X (.inr i)) x)).2 i i.2)
  rw [coins]
  exact (numbered_elim ..).trans (carried_freeze ..)

end ConcreteGap.Circuit
