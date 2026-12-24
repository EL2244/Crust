import Shared.Complexity.Computability.Partrec
import WhiteBox.Background.Machines
import WhiteBox.Separation.Insensitive

/-!
# Machines with an obfuscation oracle

A machine reads the answers of `Γ` one bit at a time. We turn it into a decision tree that asks whole queries, of small
total size. We also show that there are only countably many polynomial-query adversaries, and that they include all
machines that run in probabilistic polynomial time.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Shared

namespace Separation

/-! ## Answers, bit by bit -/

open Classical in
/-- `ObfuscationOracle.oracle`, for arbitrary answers. -/
def bitOracle (Γ : Answers) : Oracle :=
  fun z => ∃ (q : Query BitString) (i : ℕ) (b : Bool), z = encode (q, i, b) ∧ (Γ q)[i]? = some b

theorem bitOracle_encode (Γ : Answers) (x : Query BitString × ℕ × Bool) :
    bitOracle Γ (encode x) = decide ((Γ x.1)[x.2.1]? = some x.2.2) := by
  rw [bitOracle, decide_eq_decide]
  exact ⟨fun ⟨_, _, _, same, h⟩ => by rwa [encode_injective same], fun h => ⟨_, _, _, rfl, h⟩⟩

/-- A machine reads the first `n` bits of an answer with `2n` questions. -/
theorem time_readAnswer {α : Type} {e : α → Tree} (Γ : Answers) (q : α → Query BitString) (n : α → ℕ)
    (hq : PTime e q := by ptime) (hn : PTime e n := by ptime) :
    Time e (fun a => (Γ (q a)).take (n a)) (.of (bitOracle Γ)) := by
  have is (b : Bool) : Time (ext e fun _ => ℕ) (fun x => decide ((Γ (q x.1))[x.2]? = some b)) (.of (bitOracle Γ)) :=
    (Time.ask (bitOracle Γ) (z := fun x : Σ _ : α, ℕ => encode (q x.1, x.2, b)) (by ptime)).congr
      fun x => (bitOracle_encode Γ (q x.1, x.2, b)).symm
  have bit : Time (ext e fun _ => ℕ) (fun x => (Γ (q x.1))[x.2]?) (.of (bitOracle Γ)) :=
    (Time.name _ (fun _ (y : Bool × Bool) => if y.1 = true then some true else if y.2 = true then some false else none)
      ((is true).pair (is false)) (.of_ptime (by ptime))).congr
        fun x => by rcases (Γ (q x.1))[x.2]? with _ | _ | _ <;> rfl
  refine (Time.name _ (fun _ (l : List (Option Bool)) => l.filterMap fun b => b)
    (Time.listMap (F := fun a i => (Γ (q a))[i]?) hn.range bit) (.of_ptime (by ptime))).congr fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    rw [List.take_add_one, List.range_succ, List.map_append, List.filterMap_append, ih, List.map_singleton]
    cases (Γ (q a))[k]? <;> rfl

open Classical in
/-- Conversely, a question about one bit takes at most one query. -/
def readBit (z : BitString) : QueryAlg (Query BitString) BitString Bool :=
  if h : ∃ x : Query BitString × ℕ × Bool, encode x = z then
    .ask h.choose.1 fun r => .ret (r[h.choose.2.1]? = some h.choose.2.2)
  else .ret false

@[simp] theorem run_readBit (Γ : Answers) (z : BitString) : (readBit z).run Γ = bitOracle Γ z := by
  unfold readBit
  split_ifs with h
  · exact (bitOracle_encode Γ h.choose).symm.trans (congrArg _ h.choose_spec)
  · rw [bitOracle, QueryAlg.run_ret, eq_comm, decide_eq_false_iff_not]
    exact fun ⟨_, _, _, same, _⟩ => h ⟨_, same.symm⟩

theorem costsAtMost_readBit (z : BitString) : (readBit z).CostsAtMost Query.size z.length := by
  unfold readBit
  split_ifs with h
  · refine ⟨(Query.size_le_codeLength _).trans (le_trans ?_ (congrArg List.length h.choose_spec).le), fun _ => trivial⟩
    exact (codeLength_eq _).trans_le ((Tree.size_fst_le (enc h.choose)).trans (codeLength_eq _).ge)
  · trivial

end Separation

/-! ## Machines that ask whole queries -/

/-- The machine `M` on the input `(t, x)`. -/
def Machine.algorithm {X Y : Type} [Coded X] [Coded Y] [Nonempty Y] (M : Machine) (t : ℕ) (x : X) :
    QueryAlg (Query BitString) BitString Y :=
  (M.tree Y t x).subst Separation.readBit

/-- On every input `(t, x)`, and whatever the answers, the queries of `M` have a total size of at most `w`. -/
def Machine.Within (M : Machine) (X Y : Type) [Coded X] [Coded Y] [Nonempty Y] (w t : ℕ) : Prop :=
  ∀ x : X, (M.algorithm t x : QueryAlg _ _ Y).CostsAtMost Query.size w

/-- On inputs of polynomial length, every efficient algorithm is one of these machines, within a polynomial budget. -/
theorem exists_machine {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)] [∀ t, Nonempty (Y t)]
    {Γ : ObfuscationOracle} {B : Oracle} {f : ∀ t, X t → Y t} (h : (Setting.oracles Γ.oracle B).Deterministic f)
    (short : Bounded enc X := by ptime) :
    ∃ (M : Machine) (q : ℕ → ℕ), PolyBounded q ∧ (∀ t w, q t ≤ w → M.Within (X t) (Y t) w t) ∧
      ∀ t x, (M.algorithm t x).run Γ.ask = f t x := by
  obtain ⟨M, computes⟩ := EfficientWith.exists_tree h
  obtain ⟨q, polynomial, cheap⟩ := M.exists_cost Y short
  refine ⟨M, q, polynomial, fun t w large x => ?_, fun t x => ?_⟩
  · exact ((cheap t x).of_le (fun _ => Nat.le_succ _) large).subst Separation.costsAtMost_readBit
  · simp only [Machine.algorithm, QueryAlg.run_subst, Separation.run_readBit]
    exact computes t x

/-! ## Polynomial-query adversaries -/

variable {α β : Type} [Primcodable α] [Coded α] [Coded β]

/-- An adversary is determined by four computable functions. -/
instance : Countable (QueryAdversary α β) := by
  refine Function.Injective.countable (f := fun A : QueryAdversary α β =>
    (Subtype.mk _ A.computable.1, Subtype.mk _ A.computable.2.1, Subtype.mk (p := Computable) _ A.computable.2.2.1,
      Subtype.mk (p := Computable) _ A.computable.2.2.2)) ?_
  rintro ⟨⟨rounds, query, output⟩, coins, _, _⟩ ⟨⟨rounds', query', output'⟩, coins', _, _⟩ same
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at same
  obtain ⟨rfl, rfl, queries, outputs⟩ := same
  obtain rfl : query = query' := funext₂ fun x answers => congr($queries.1 (x, answers))
  obtain rfl : output = output' := funext₂ fun x answers => encode_injective congr($outputs.1 (x, answers))
  rfl

variable [ComputablyCoded α]

theorem computable_of_ptime [Primcodable β] [ComputablyCoded β] {f : α → β} (h : PTime enc f) : Computable f :=
  (computable_iff_ctime.2 h.ctime).computable

variable [Nonempty α] {O : Oracle}

/-- **Every machine that runs in probabilistic polynomial time is a polynomial-query adversary.** -/
theorem Sample.exists_queryAdversary {A : α → Law β} (h : Sample enc A (.of O))
    (hβ : Recognized (enc : Unit → Tree) fun _ => β := by ptime) : ∃ M : QueryAdversary α β, M.result O = A := by
  have := (A Classical.ofNonempty).nonempty
  obtain ⟨r, g, hr, hg, same⟩ := h
  let coins (x : α × BitString) : Str (r x.1) := fun i => if x.2.getD i false = true then 1 else 0
  have count : PTime enc fun x : α × BitString => r x.1 := hr.pull _ PTree.self.fst
  have read : PTime enc coins := by simp only [coins]; ptime
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := fun x : α × BitString => x) (f := fun x => g x.1 (coins x))
    ((Time.of_iff.1 hg).pull (fun x : α × BitString => ⟨x.1, coins x⟩) (PTree.self.fst.node read)) (by ptime) hβ
  refine ⟨⟨M, r, ⟨computable_of_ptime hr, computable_of_ptime hM.rounds.ptime, computable_of_ptime hM.query.ptime,
    computable_of_ptime hM.output.ptime.encode⟩, ?_⟩, funext fun x => ?_⟩
  · let Run := {y : (α × BitString) × List Bool // y.1.2.length = r y.1.1 ∧ y.2.length ≤ M.rounds y.1}
    let e (y : Run) : Tree := enc y.1.1.1
    have input : PSize e fun y => (y.1.1.1, y.1.1.2) := PSize.pair PBound.size
      ((Bounded.const Bool).psize_list ((hr.pbound.pull (fun y : Run => y.1.1.1) .self).of_le fun y => y.2.1.le))
    have rounds := hM.rounds.ptime.pbound.pull_of_size (fun y : Run => y.1.1) input
    have both : PSize e fun y => (y.1.1, y.1.2) :=
      PSize.pair input ((Bounded.const Bool).psize_list (rounds.of_le fun y => y.2.2))
    obtain ⟨c, hc⟩ := (rounds.add (hM.query.ptime.length.pbound.pull_of_size (fun y : Run => y.1) both)).add
      (hM.output.ptime.codeLength.pbound.pull_of_size (fun y : Run => y.1) both)
    exact ⟨c, fun x ρ answers hρ few => (hc ⟨((x, ρ), answers), hρ, few⟩).trans_eq (by rw [codeLength_eq])⟩
  · have fair : Function.Bijective fun (ρ : Fin (r x) → Bool) i => (if ρ i = true then 1 else 0 : F2) :=
      Function.Bijective.comp_left (g := fun b : Bool => (if b = true then 1 else 0 : F2)) (by decide)
    rw [same, ← law_comp (law_bijective fair)]
    exact law_congr fun ρ => (run _).trans (congrArg (g x) (funext fun i => by simp [coins]))

/-- The same for a machine that receives the security parameter and one more input. -/
theorem exists_queryAdversary (A : ℕ → α → Law β) (h : Sample (ext enc fun _ => α) (fun x => A x.1 x.2) (.of O))
    (hβ : Recognized (enc : Unit → Tree) fun _ => β := by ptime) :
    ∃ M : QueryAdversary (ℕ × α) β, ∀ t x, M.result O (t, x) = A t x :=
  (Sample.exists_queryAdversary (h.pull (e' := enc) (fun x : ℕ × α => ⟨x.1, x.2⟩) .self) hβ).imp
    fun _ same t x => congrFun same (t, x)

end WhiteBox
