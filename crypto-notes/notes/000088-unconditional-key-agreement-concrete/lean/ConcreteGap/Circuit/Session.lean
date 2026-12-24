import ConcreteGap.Circuit.Strings
import ConcreteGap.Definitions

/-!
# Two parties in one circuit

A *session* is a protocol under construction. Each party has a scope, and may extend it by computing. A party may also
hand bits to the other, provided that they are bits of the intended transcript. So the finished circuit has no other
public nodes.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

/-- The name of a coin: its owner, its kind, a word and three numbers. -/
abbrev Name : Type := Party × ℕ × List F2 × ℕ × ℕ × ℕ

/-- For each size, the runs of a protocol, their coins, and the bits that may be made public. -/
structure Runs : Type 1 where
  Run : ℕ → Type
  some : ∀ n, Run n
  coin : ∀ {n}, Run n → Name → F2
  MayShow : ∀ {n}, (Run n → F2) → Prop

/-- A run, from the side of one party. -/
structure Side (R : Runs) : Type where
  n : ℕ
  run : R.Run n
  party : Party

variable {R : Runs} {ι ι' κ : Type} [Coded ι] [Coded ι'] [Coded κ]

/-- The printer sees the size and the party. -/
def Side.code (a : Side R) : Tree := enc (a.n, a.party)

theorem Side.ptime_n : PTime (Side.code (R := R)) fun a => a.n := PTree.self.fst

theorem Side.ptime_party : PTime (Side.code (R := R)) fun a => a.party := PTree.self.snd

/-- What the printer prints depends only on what it sees. -/
theorem eq_of_code_eq {α β : Type} [Coded β] {e : α → Tree} {f : α → β} (h : PTime e f) {a b : α}
    (same : e a = e b) : f a = f b :=
  let ⟨_, _, _, evaluates⟩ := h
  enc_injective ((evaluates a).unique (same ▸ evaluates b))

/-- The bit on a wire, when all gates have been computed. -/
def carried (x : Name → F2) (v : ℕ → F2) (w : Wire Name) : F2 := w.elim x (Sum.elim id v)

theorem carried_freeze (x v m) (w : Wire Name) : carried x v (freeze m w) = fetch x v m w := by
  rcases w with _ | _ | g
  · rfl
  · rfl
  · by_cases h : g < m <;> simp [carried, freeze, fetch, h]

variable (R) in
/-- The party `X` may use the wire `w`: the wire is its own, or carries a bit that may be shown. -/
def MayUse (n : ℕ) (gates : List (Step Name)) (owner : ℕ → Party) (X : Party) (w : Wire Name) : Prop :=
  w.elim (·.1 = X) (Sum.elim (fun _ => True) (owner · = X)) ∨
    ∃ f, R.MayShow f ∧ ∀ (ω : R.Run n) v, Solves gates (R.coin ω) v → carried (R.coin ω) v w = f ω

/-- With `t n` gates in all, the parties have reached the scope `Γ`. -/
def Session (Γ : Scope (Side R) ι) (t : ℕ → ℕ) : Prop :=
  (∀ a, Γ.live a) ∧ ∃ (gates : ℕ → List (Step Name)) (owner : ℕ → ℕ → Party) (wire : ℕ → Party → ι → Wire Name),
    PTime enc gates ∧ PTime (counted enc) (fun p => owner p.1 p.2) ∧
    PTime (ext (ext enc fun _ => Party) fun _ => ι) (fun p => wire p.1.1 p.1.2 p.2) ∧ ∀ n, (gates n).length ≤ t n ∧
      (∀ g (h : g < (gates n).length), MayUse R n (gates n) (owner n) (owner n g) (freeze g (gates n)[g].2.1) ∧
        MayUse R n (gates n) (owner n) (owner n g) (freeze g (gates n)[g].2.2)) ∧
      (∀ X i, MayUse R n (gates n) (owner n) X (freeze (gates n).length (wire n X i))) ∧
      ∀ ω X v, Solves (gates n) (R.coin ω) v →
        Γ.holds ⟨n, ω, X⟩ fun i => fetch (R.coin ω) v (gates n).length (wire n X i)

variable (R) in
/-- At first each party has its own coins. -/
def ownCoins : Scope (Side R) Name := ⟨fun _ => True, fun a x => ∀ c, c.1 = a.party → x c = R.coin a.run c⟩

namespace Session
variable {Γ : Scope (Side R) ι} {t c : ℕ → ℕ} {s : Side R → ℕ} {D : Side R → κ → Prop} {y : Side R → κ → F2}

/-- At first there are no gates. -/
theorem start : Session (ownCoins R) free :=
  ⟨fun _ => trivial, fun _ => [], fun _ _ => alice, fun _ X c => if c.1 = X then .inl c else .inr (.inl 0), .const _, .const _,
    by ptime, fun n => ⟨le_rfl, nofun, fun X c => .inl (by dsimp only; split_ifs with h; exacts [h, trivial]),
      fun ω X v _ c (own : c.1 = X) => by simp [own, fetch]⟩⟩

theorem mono (h : Session Γ t) (le : ∀ n, t n ≤ c n) : Session Γ c :=
  let ⟨live, gates, owner, wire, hgates, howner, hwire, right⟩ := h
  ⟨live, gates, owner, wire, hgates, howner, hwire, fun n => ⟨(right n).1.trans (le n), (right n).2⟩⟩

theorem _root_.ConcreteGap.Circuit.MayUse.later {n m : ℕ} {gates more : List (Step Name)} {owner : ℕ → Party} {X Y : Party}
    {w : Wire Name} (h : MayUse R n gates owner X (freeze m w)) (hm : m ≤ gates.length) :
    MayUse R n (gates ++ more) (fun g => if g < gates.length then owner g else Y) X (freeze m w) := by
  refine h.imp (fun own => ?_) fun ⟨f, shown, value⟩ => ⟨f, shown, fun ω v solves => value ω v solves.left⟩
  rcases w with _ | _ | g
  · exact own
  · exact own
  · by_cases lt : g < m
    · simpa [freeze, lt, lt.trans_le hm] using own
    · simp [freeze, lt]

theorem freeze_freeze {m k : ℕ} (h : m ≤ k) (w : Wire Name) : freeze k (freeze m w) = freeze m w := by
  rcases w with _ | _ | g
  · rfl
  · rfl
  · by_cases lt : g < m
    · simp [freeze, lt, lt.trans_le h]
    · simp [freeze, lt]

/-- The party `X` computes. -/
theorem alone (h : Session Γ t) (X : Party) (makes : Makes Side.code (Γ.assume (·.party = X)) s D y) :
    Session (Γ.push (fun a k => a.party = X ∧ D a k) y) fun n => t n + s ⟨n, R.some n, X⟩ := by
  obtain ⟨live, gates, owner, wire, hgates, howner, hwire, right⟩ := h
  obtain ⟨more, out, hmore, hout, works⟩ := makes
  have code : PTree enc fun n => Side.code (⟨n, R.some n, X⟩ : Side R) := PTime.self.pair (.const X)
  have hmore' := hmore.pull _ code
  have hout' : PTime (ext enc fun _ => κ) fun p => out ⟨p.1, R.some p.1, X⟩ p.2 := hout.pull _ (code.ext_map _)
  refine ⟨live, fun n => gates n ++ place (fun i => wire n X i) (gates n).length (more ⟨n, R.some n, X⟩),
    fun n g => if g < (gates n).length then owner n g else X,
    fun n Y i => i.elim (fun i => freeze (gates n).length (wire n Y i)) fun k =>
      if Y = X then move (fun i => wire n X i) (gates n).length (out ⟨n, R.some n, X⟩ k) else .inr (.inl 0),
    by clear hmore hout; unfold place move freeze; ptime, by ptime, by clear hmore hout; unfold move freeze; ptime, fun n => ?_⟩
  obtain ⟨size, args, wires, holds⟩ := right n
  have moved (m) (hm : (gates n).length ≤ m) (w : Wire ι) (later) :
      MayUse R n (gates n ++ later) (fun g => if g < (gates n).length then owner n g else X) X
        (freeze m (move (fun i => wire n X i) (gates n).length w)) := by
    rcases w with i | _ | g
    · rw [move, Sum.elim_inl, freeze_freeze hm]; exact (wires X i).later le_rfl
    · exact .inl trivial
    · by_cases lt : (gates n).length + g < m <;> simp [MayUse, freeze, move, lt]
  refine ⟨?_, fun g hg => ?_, ?_, fun ω Y v solves => ⟨?_, ?_⟩⟩
  · simpa using Nat.add_le_add size (works ⟨n, R.some n, X⟩ ⟨live _, rfl⟩).1
  · rcases lt_or_ge g (gates n).length with old | new
    · simp only [List.getElem_append_left old, ite_eq_left old]
      exact ⟨(args g old).1.later old.le, (args g old).2.later old.le⟩
    · simp only [List.getElem_append_right new, ite_eq_right (not_lt.2 new), place, List.getElem_map]
      exact ⟨moved g new _ _, moved g new _ _⟩
  · rintro Y (i | k) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [freeze_freeze (by simp)]; exact (wires Y i).later le_rfl
    · split
      · subst Y; exact moved _ (by simp) _ _
      · exact .inl trivial
  · simpa only [Sum.elim_inl, List.length_append, fetch_freeze (Nat.le_add_right _ _)] using holds ω Y v solves.left
  · rintro k ⟨(rfl : Y = X), hk⟩
    simp only [Sum.elim_inr, ite_true, List.length_append, length_place, fetch_move]
    have same : more ⟨n, R.some n, Y⟩ = more ⟨n, ω, Y⟩ := eq_of_code_eq hmore rfl
    rw [same, show out ⟨n, R.some n, Y⟩ k = out ⟨n, ω, Y⟩ k from eq_of_code_eq hout (a := ⟨_, k⟩) (b := ⟨_, k⟩) rfl]
    exact (works ⟨n, ω, Y⟩ ⟨live _, rfl⟩).2 _ _ (holds ω Y v solves.left) (same ▸ solves.right) k hk

/-- Each party takes some wires, of its own or of the other's. What it takes from the other must be fit to be shown. -/
theorem take (h : Session Γ t) {Γ' : Scope (Side R) ι'} (f : ℕ → Party → ι' → Party × ι)
    (hf : PTime (ext (ext enc fun _ => Party) fun _ => ι') fun p => f p.1.1 p.1.2 p.2) (live : ∀ a, Γ'.live a)
    (shown : ∀ n X i, (f n X i).1 ≠ X → ∃ w, R.MayShow w ∧ ∀ ω x, Γ.holds ⟨n, ω, (f n X i).1⟩ x → x (f n X i).2 = w ω)
    (value : ∀ n ω X (x : Party → ι → F2), (∀ Y, Γ.holds ⟨n, ω, Y⟩ (x Y)) →
      Γ'.holds ⟨n, ω, X⟩ fun i => x (f n X i).1 (f n X i).2) : Session Γ' t := by
  obtain ⟨-, gates, owner, wire, hgates, howner, hwire, right⟩ := h
  refine ⟨live, gates, owner, fun n X i => wire n (f n X i).1 (f n X i).2, hgates, howner, by ptime, fun n => ?_⟩
  obtain ⟨size, args, wires, holds⟩ := right n
  refine ⟨size, args, fun X i => ?_, fun ω X v solves => value n ω X _ fun Y => holds ω Y v solves⟩
  by_cases own : (f n X i).1 = X
  · simpa only [own] using wires X (f n X i).2
  · obtain ⟨w, fit, equal⟩ := shown n X i own
    exact .inr ⟨w, fit, fun ω v solves => (carried_freeze ..).trans (equal ω _ (holds ω _ v solves))⟩

/-- Both parties compute. -/
theorem both (h : Session Γ t) (makes : Makes Side.code Γ s D y) :
    Session (Γ.push D y) fun n => t n + s ⟨n, R.some n, alice⟩ + s ⟨n, R.some n, bob⟩ :=
  ((h.alone alice makes.within).alone bob makes.within).take
    (fun _ X i => (X, i.elim (fun i => .inl (.inl i)) fun k => if X = alice then .inl (.inr k) else .inr k)) (by ptime) h.1
    (fun _ _ _ ne => (ne rfl).elim) fun n ω X x holds => ⟨(holds X).1.1, fun k hk => by
      cases X
      exacts [(holds alice).1.2 k ⟨rfl, hk⟩, (holds bob).2 k ⟨rfl, hk⟩]⟩

/-- The same, keeping only what is needed of the new scope. -/
theorem compute (h : Session Γ t) (makes : Makes Side.code Γ s D y) : ∃ Γ' : Scope (Side R) (ι ⊕ κ),
    Session Γ' (fun n => t n + s ⟨n, R.some n, alice⟩ + s ⟨n, R.some n, bob⟩) ∧
      Within Side.code Γ' Side.code Γ (fun a => a) ∧ Makes Side.code Γ' free D y :=
  ⟨_, h.both makes, inferInstance, .last⟩

open Classical in
/-- The party `X` computes bits of the transcript, and sends them. -/
theorem send (h : Session Γ t) (X : Party) (D : ℕ → κ → Prop) (y : ∀ n, R.Run n → κ → F2)
    (makes : Makes Side.code (Γ.assume (·.party = X)) (fun a => c a.n) (fun a => D a.n) fun a => y a.n a.run)
    (hD : PDec (ext enc fun _ => κ) fun p => D p.1 p.2) (shown : ∀ n k, D n k → R.MayShow (y n · k)) :
    Session (Γ.push (fun a => D a.n) fun a => y a.n a.run) fun n => t n + c n :=
  (h.alone X makes).take (fun n Y i => (i.elim (fun _ => Y) fun k => if D n k then X else Y, i))
    (by ptime) h.1
    (by
      rintro n Y (i | k) other
      · exact (other rfl).elim
      · have hk : D n k := by_contra fun hk => other (ite_eq_right hk)
        simp only [Sum.elim_inr, ite_eq_left hk]
        exact ⟨_, shown n k hk, fun ω x holds => holds.2 k ⟨rfl, hk⟩⟩)
    fun n ω Y x holds => ⟨(holds Y).1, fun k (hk : D n k) => by
      simpa only [Sum.elim_inr, ite_eq_left hk] using (holds X).2 k ⟨rfl, hk⟩⟩

end Session
end ConcreteGap.Circuit
