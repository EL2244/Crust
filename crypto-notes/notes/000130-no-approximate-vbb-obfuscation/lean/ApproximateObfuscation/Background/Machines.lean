import ApproximateObfuscation.Background.Attackers
import Shared.Complexity.Classes.Membership

/-! # Oracle machines in the calculus of polynomial time -/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared

section
variable {α β : Type} {X Q R : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)]

/-- The machine `M a` runs in polynomial time, given the code `e a`. -/
structure OracleMachine.Computed (e : α → Tree) (M : ∀ a, OracleMachine (X a) (Q a) (R a)) : Prop where
  coins : PTime e fun a => (M a).coins
  rounds : PTime e fun a => (M a).rounds
  query : PTime (ext e fun a => X a × Str (M a).coins × List (R a)) fun p => (M p.1).query p.2
  output : PTime (ext e fun a => X a × Str (M a).coins × List (R a)) fun p => (M p.1).output p.2

variable {M : ∀ a, OracleMachine (X a) (Q a) (R a)}

theorem OracleMachine.Computed.pull {e : α → Tree} {e' : β → Tree} (h : Computed e M) (φ : β → α)
    (hφ : PTree e' fun b => e (φ b)) : Computed e' fun b => M (φ b) :=
  have view := hφ.ext_map fun a => X a × Str (M a).coins × List (R a)
  ⟨h.coins.pull φ hφ, h.rounds.pull φ hφ, h.query.pull _ view, h.output.pull _ view⟩

theorem OracleMachine.isEfficient_iff [Coded α] : IsEfficient M ↔ Computed enc M :=
  ⟨fun h => ⟨h.coins.ptime, h.rounds.ptime, efficient_iff.1 h.query, efficient_iff.1 h.output⟩,
    fun h => ⟨h.coins.polyTime, h.rounds.polyTime, efficient_iff.2 h.query, efficient_iff.2 h.output⟩⟩

/-- An attacker that can run `M` can run it at any parameter that is computed from `n`. -/
theorem Attackers.CanRun.computed [Coded α] {𝒜 : Attackers} (h : 𝒜.CanRun M) {φ : ℕ → α} (hφ : PTime enc φ) :
    ∃ e, 𝒜.Knows e ∧ OracleMachine.Computed e fun n => M (φ n) := by
  cases 𝒜
  · exact ⟨enc, Attackers.knows_enc _, (OracleMachine.isEfficient_iff.1 h).pull φ hφ⟩
  obtain ⟨advice, c, short, h⟩ := h
  have length : PTime enc fun n => poly c (codeLength (φ n)) := by ptime
  have size : PSize enc fun n => advice (φ n) := (Bounded.const Bool).psize_list (length.pbound.of_le fun _ => short _)
  exact ⟨fun n => enc (n, advice (φ n)), ⟨PTree.self.fst, PTime.self.size.pair size, nofun⟩,
    (OracleMachine.isEfficient_iff.1 h).pull (fun n => ⟨(φ n, advice (φ n)), rfl⟩)
      (PTree.node (hφ.pull id PTree.self.fst) PTree.self.snd)⟩

end

/-- The code that an attacker starts from serves as its advice. -/
theorem Attackers.Knows.canRun {X Q R : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Q n)] [∀ n, Coded (R n)] {𝒜 : Attackers}
    {e : ℕ → Tree} {M : ∀ n, OracleMachine (X n) (Q n) (R n)} (he : 𝒜.Knows e) (h : OracleMachine.Computed e M) :
    𝒜.CanRun M := by
  cases 𝒜
  · exact OracleMachine.isEfficient_iff.2 (h.pull id (he.noAdvice rfl))
  obtain ⟨c, short⟩ := polyBounded_of_pbound he.short
  refine ⟨fun n => (e n).word, c, fun n => ?_, OracleMachine.isEfficient_iff.2 (h.pull _ (.of_word ?_))⟩
  · rw [Tree.length_word, codeLength_eq, size_enc_nat]
    exact (short n).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) c) c)
  · exact PTime.congr (f := fun p : {p : ℕ × List Bool // p.2 = (e p.1).word} => p.val.2) (by ptime) fun p => p.2.symm

/-! ## Answering each query by several

A query to a new oracle is answered from `T` queries to an old one. A machine for the old oracle sees only the old answers, and
works out the new answers from them, block by block. -/

namespace Nonadaptive

variable {X Y X' Y' : Type} {T : ℕ}

/-- The list of length `k` in which each entry is `next` of the entries before it. -/
def grow (next : List Y → Y) (k : ℕ) : List Y := (fun sofar => sofar ++ [next sofar])^[k] []

theorem grow_succ (next : List Y → Y) (k : ℕ) : grow next (k + 1) = grow next k ++ [next (grow next k)] :=
  Function.iterate_succ_apply' ..

@[simp] theorem length_grow (next : List Y → Y) (k : ℕ) : (grow next k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [grow_succ, ih]

@[ptime] theorem ptime_grow {α : Type} {e : α → Tree} {Y : α → Type} [∀ a, Coded (Y a)] {next : ∀ a, List (Y a) → Y a}
    {k : α → ℕ} (hY : Bounded e Y) (hnext : PTime (ext e fun a => List (Y a)) fun p => next p.1 p.2) (hk : PTime e k) :
    PTime e fun a => grow (next a) (k a) :=
  let ⟨_, hb, short⟩ := hY.list hk.pbound
  PTime.iterate_of_small (f := fun a sofar => sofar ++ [next a sofar]) (PTime.var.append (hnext.cons .nil)) hk .nil hb
    fun a i hi => short a ⟨grow (next a) i, by simpa using hi⟩

variable (query : List Y' → X') (ask : X' → ℕ → X) (combine : X' → (Fin T → Y) → Y') (default : Y)

/-- The new answers that the old answers `l` determine. -/
def newAnswers (l : List Y) : List Y' :=
  grow (fun sofar => combine (query sofar) fun i => l.getD (i + sofar.length * T) default) (l.length / T)

/-- The next query to the old oracle. -/
def oldQuery (l : List Y) : X := ask (query (newAnswers query combine default l)) (l.length % T)

theorem newAnswers_grow (pos : 0 < T) (O : X → Y) (k : ℕ) :
    newAnswers query combine default (grow (fun l => O (oldQuery query ask combine default l)) (k * T)) =
      grow (fun sofar => combine (query sofar) fun i => O (ask (query sofar) i)) k := by
  let new := grow fun sofar => combine (query sofar) fun i => O (ask (query sofar) i)
  let old (t : ℕ) := (List.range t).map fun u => O (ask (query (new (u / T))) (u % T))
  have blocks (t k : ℕ) (le : k * T ≤ t) :
      grow (fun sofar => combine (query sofar) fun i => (old t).getD (i + sofar.length * T) default) k = new k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.succ_mul] at le
      have entry (i : Fin T) : (old t).getD (i + k * T) default = O (ask (query (new k)) i) := by
        have inside : i + k * T < t := by omega
        simp [old, inside, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
      rw [grow_succ, ih (by omega)]
      simp only [new, grow_succ, length_grow, entry]
  have decoded (t : ℕ) : newAnswers query combine default (old t) = new (t / T) := by
    rw [newAnswers, show (old t).length = t by simp [old], blocks t _ (Nat.div_mul_le_self ..)]
  have asked (t : ℕ) : grow (fun l => O (oldQuery query ask combine default l)) t = old t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [grow_succ, ih, oldQuery, decoded]
      simp [old, List.range_succ]
  rw [asked, decoded, Nat.mul_div_cancel _ pos]

end Nonadaptive

open Nonadaptive in
/-- A function that is computed from a few values of `F`, at points chosen in advance, hides whatever `F` hides. -/
theorem HidesSecret.nonadaptive {𝒜 : Attackers} {K X Y X' Y' ι : ℕ → Type} [∀ n, Finite (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Coded (X n)] [∀ n, Coded (Y n)] [∀ n, Coded (X' n)] [∀ n, Coded (Y' n)] [∀ n, Coded (ι n)] [∀ n, Fintype (ι n)]
    [∀ n, Nonempty (ι n)] {F : ∀ n, Str n → K n → X n → Y n} (h : HidesSecret 𝒜 F) (ask : ∀ n, X' n → ι n → X n)
    (combine : ∀ n, X' n → (ι n → Y n) → Y' n) (hask : Efficient ask)
    (hcombine : Efficient fun n => Function.uncurry (combine n)) (hι : Listed enc ι) (hY' : Bounded enc Y')
    {default : ∀ n, Y n} (hdefault : PTime enc default) :
    HidesSecret 𝒜 fun n w r x => combine n x fun i => F n w r (ask n x i) := fun D hD => by
  obtain ⟨φ, hφ, hφ'⟩ := hι.exists_equivFin
  obtain ⟨e, he, coins, rounds, query, output⟩ := hD.computed (φ := fun n => n) .self
  -- The points are numbered, so that they can be asked in turn.
  obtain ⟨ask', hask', ask_eq⟩ : ∃ ask' : ∀ n, X' n → ℕ → X n, (Efficient fun n => Function.uncurry (ask' n)) ∧
      ∀ n x i, ask' n x (φ n i) = ask n x i :=
    ⟨fun n x u => ask n x ((φ n).symm ⟨u % _, Nat.mod_lt _ Fintype.card_pos⟩), by efficient [hask.call],
      fun n x i => by simp [Nat.mod_eq_of_lt (φ n i).2]⟩
  let D' (n : ℕ) : OracleMachine (Str n) (X n) (Y n) :=
    { coins := (D n).coins
      rounds := (D n).rounds * Fintype.card (ι n)
      query p := oldQuery (fun l => (D n).query (p.1, p.2.1, l)) (ask' n) (fun x y => combine n x fun i => y (φ n i))
        (default n) p.2.2
      output p := (D n).output (p.1, p.2.1,
        newAnswers (fun l => (D n).query (p.1, p.2.1, l)) (fun x y => combine n x fun i => y (φ n i)) (default n) p.2.2) }
  have fast : OracleMachine.Computed e D' := by
    have hn := he.parameter
    have hι : Listed e ι := hι.pull id hn
    have hY' : Bounded e Y' := hY'.pull id hn
    have hφ := he.ptime hφ
    have hdefault := he.ptime hdefault
    constructor <;> simp only [D', oldQuery, newAnswers] <;> ptime [hask'.call₂, hcombine.call₂]
  have same (n w O) : (D' n).accepts w O = (D n).accepts w fun x => combine n x fun i => O (ask n x i) := by
    refine Law.pr_congr _ fun ρ => iff_of_eq (congrArg (fun l => (D n).output (w, ρ, l) = 1) ?_)
    refine (newAnswers_grow _ (ask' n) _ _ Fintype.card_pos O _).trans ?_
    simp only [ask_eq]
    rfl
  simpa only [same] using h D' (he.canRun fast)

end ApproximateObfuscation
