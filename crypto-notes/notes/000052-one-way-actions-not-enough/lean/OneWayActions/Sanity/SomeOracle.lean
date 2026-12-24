import OneWayActions.Models.NoPublicKeys
import Shared.LinearAlgebra.GrowthTactic

/-!
# Some oracle has key agreement

The notion that Theorem 1.1 denies can be met, with nothing assumed. Alice and Bob look up public names for their secrets in
a random table. The key is a random bit attached to the pair of names, and the oracle gives it only to someone who knows a
secret behind one of them. There are countably many eavesdroppers, and we defeat them one at a time, each at lengths that
nothing earlier has touched.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter Classical Function

namespace SomeOracle

/-! ## One length -/

section OneLength
variable (A X : Type)

/-- The names of Alice's secrets, the names of Bob's, and a key for each pair of names. -/
abbrev Table : Type := (A → X) × (A → X) × (X × X → Bool)

variable {A X}

/-- All that the oracle tells about the secret `a`: its two names, and the keys that go with them. -/
def Table.row (t : Table A X) (a : A) : X × X × (X → Bool) × (X → Bool) :=
  (t.1 a, t.2.1 a, fun y => t.2.2 (t.1 a, y), fun x => t.2.2 (x, t.2.1 a))

variable (A X) in
/-- A deterministic eavesdropper who reads at most `q` rows. -/
structure Spy (q : ℕ) where
  guess : Table A X → Bool
  reads : Table A X → Finset A
  few : ∀ t, (reads t).card ≤ q
  blind : ∀ t t' : Table A X, (∀ a ∈ reads t, t'.row a = t.row a) → guess t' = guess t

variable [Fintype A] [Nonempty A] [Fintype X] [Nonempty X] {q : ℕ}

/-- **The key is hidden.** Plant fresh names at the two secrets. Eve rarely reads those rows, the names rarely occur in
others, and then the key can be flipped without her noticing. -/
theorem ex_guess_le (eve : X × X → Law (Spy A X q)) :
    ((unif (Table A X)).ex fun t => (unif A).ex fun a => (unif A).ex fun b =>
      (eve (t.1 a, t.2.1 b)).pr fun e => e.guess t = t.2.2 (t.1 a, t.2.1 b)) ≤
    1 / 2 + 2 * (q / Fintype.card A) + 2 * (Fintype.card A / Fintype.card X) := by
  let Ω := (A × A) × (X × X) × Table A X
  let wins (ω : Ω) := (eve (ω.2.2.1 ω.1.1, ω.2.2.2.1 ω.1.2)).pr fun e =>
    e.guess ω.2.2 = ω.2.2.2.2 (ω.2.2.1 ω.1.1, ω.2.2.2.1 ω.1.2)
  let plant (ω : Ω) : Ω := (ω.1, (ω.2.2.1 ω.1.1, ω.2.2.2.1 ω.1.2),
    update ω.2.2.1 ω.1.1 ω.2.1.1, update ω.2.2.2.1 ω.1.2 ω.2.1.2, ω.2.2.2.2)
  let flip (ω : Ω) : Ω := (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, update ω.2.2.2.2 ω.2.1 !ω.2.2.2.2 ω.2.1)
  let Fresh (ω : Ω) := (∀ c, ω.2.2.1 c ≠ ω.2.1.1) ∧ ∀ c, ω.2.2.2.1 c ≠ ω.2.1.2
  let blindly (ω : Ω) := (eve ω.2.1).pr fun e => Fresh ω ∧ e.guess ω.2.2 = ω.2.2.2.2 ω.2.1
  let found (ω : Ω) := (eve ω.2.1).pr fun e => ω.1.1 ∈ e.reads ω.2.2 ∨ ω.1.2 ∈ e.reads ω.2.2
  have split (φ : Ω → ℝ) : (unif Ω).ex φ = (unif (Table A X)).ex fun t => (unif (X × X)).ex fun v =>
      (unif A).ex fun a => (unif A).ex fun b => φ ((a, b), v, t) := by
    rw [← unif_prod_unif, Law.ex_prod', ← unif_prod_unif, Law.ex_prod', ← unif_prod_unif (Ξ := A)]
    rfl
  have planted : law plant = unif Ω := law_bijective (Involutive.bijective fun ω => by simp [plant])
  have flipped : law flip = unif Ω := law_bijective (Involutive.bijective fun ω => by simp [flip])
  have pointwise (ω : Ω) : wins (plant ω) ≤ blindly ω + found ω + if Fresh ω then 0 else 1 := by
    split_ifs with fresh
    · rw [add_zero]
      simp only [wins, plant, update_self]
      refine Law.pr_le_add _ fun e right => or_iff_not_imp_right.2 fun missed => ⟨fresh, Eq.trans ?_ right⟩
      refine (e.blind _ _ fun c read => ?_).symm
      have first : c ≠ ω.1.1 := fun eq => missed (.inl (eq ▸ read))
      have second : c ≠ ω.1.2 := fun eq => missed (.inr (eq ▸ read))
      simp [Table.row, first, second]
    · exact le_add_of_nonneg_of_le (add_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)) (Law.pr_le_one _ _)
  have half : (unif Ω).ex blindly ≤ 1 / 2 := by
    have both (ω : Ω) : blindly ω + blindly (flip ω) ≤ 1 := by
      refine (Law.pr_or_of_disjoint _ ?_).symm.trans_le (Law.pr_le_one _ _)
      rintro e ⟨fresh, right⟩ ⟨-, right'⟩
      have same : e.guess (flip ω).2.2 = e.guess ω.2.2 := e.blind _ _ fun c _ => by
        have first (y : X) : (ω.2.2.1 c, y) ≠ ω.2.1 := fun eq => fresh.1 c (congrArg Prod.fst eq)
        have second (x : X) : (x, ω.2.2.2.1 c) ≠ ω.2.1 := fun eq => fresh.2 c (congrArg Prod.snd eq)
        simp [Table.row, flip, first, second]
      rw [same, right] at right'
      simp [flip] at right'
    have sum := (unif Ω).ex_le_const both
    rw [Law.ex_add, ex_unif_comp flipped] at sum
    linarith
  have rare : (unif Ω).ex found ≤ 2 * (q / Fintype.card A) := by
    rw [split]
    refine Law.ex_le_const _ fun t => Law.ex_le_const _ fun v => ?_
    have each (e : Spy A X q) : (unif A).pr (· ∈ e.reads t) ≤ q / Fintype.card A := by
      rw [pr_unif_mem]
      gcongr
      exact e.few t
    have one : ((unif A).ex fun a => (eve v).pr fun e => a ∈ e.reads t) ≤ q / Fintype.card A :=
      (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ each)
    refine (Law.ex_mono _ fun a => Law.ex_mono _ fun b => Law.pr_or_le _ _ _).trans ?_
    simp only [Law.ex_add, Law.ex_const]
    linarith
  have stale : ((unif Ω).ex fun ω => if Fresh ω then 0 else 1) ≤ 2 * (Fintype.card A / Fintype.card X) := by
    rw [split]
    refine Law.ex_le_const _ fun t => ?_
    have hits (f : A → X) : ((unif X).pr fun x => ∃ c, x = f c) ≤ Fintype.card A / Fintype.card X :=
      (Law.pr_exists_le_card_mul_const _ fun c => (pr_unif_eq (f c)).le).trans_eq (mul_one_div _ _)
    calc _ = (unif (X × X)).pr fun v => (∃ c, v.1 = t.1 c) ∨ ∃ c, v.2 = t.2.1 c := by
          rw [Law.pr_eq]
          refine Law.ex_congr _ fun v => ?_
          split_ifs with seen
          · have stale (a b : A) : ¬Fresh ((a, b), v, t) := fun fresh =>
              seen.elim (fun ⟨c, eq⟩ => fresh.1 c eq.symm) fun ⟨c, eq⟩ => fresh.2 c eq.symm
            simp only [stale, ite_false, Law.ex_const]
          · have fresh (a b : A) : Fresh ((a, b), v, t) :=
              ⟨fun c eq => seen (.inl ⟨c, eq.symm⟩), fun c eq => seen (.inr ⟨c, eq.symm⟩)⟩
            simp only [fresh, ite_true, Law.ex_const]
      _ ≤ _ := by
          rw [← unif_prod_unif]
          refine (Law.pr_or_le _ _ _).trans ?_
          rw [← Law.pr_map _ Prod.fst fun x => ∃ c, x = t.1 c, ← Law.pr_map _ Prod.snd fun x => ∃ c, x = t.2.1 c,
            Law.prod_map_fst, Law.prod_map_snd]
          linarith [hits t.1, hits t.2.1]
  calc _ = (unif Ω).ex wins := by simp only [split, wins, Law.ex_const]
    _ = (unif Ω).ex fun ω => wins (plant ω) := (ex_unif_comp planted wins).symm
    _ ≤ _ := by
        refine (Law.ex_mono _ pointwise).trans ?_
        rw [Law.ex_add, Law.ex_add]
        linarith

end OneLength

/-! ## One eavesdropper at a time -/

/-- Let every requirement be met, beyond any point, by a choice that leaves the past alone and depends on finitely much of
the future. Then countably many requirements can all be met infinitely often. -/
theorem exists_forall_frequently {T : ℕ → Type} [∀ n, Nonempty (T n)] {ι : Type} [Countable ι]
    {Good : ι → ℕ → (∀ n, T n) → Prop}
    (step : ∀ i N (t : ∀ n, T n), ∃ n ≥ N, ∃ s : T n, ∃ N', ∀ t', (∀ j < N', t' j = update t n s j) → Good i n t') :
    ∃ t, ∀ i, ∃ᶠ n in atTop, Good i n t := by
  obtain empty | nonempty := isEmpty_or_nonempty ι
  · exact ⟨ofNonempty, empty.elim⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat (ι × ℕ)
  choose n large s N' good using step
  let stage : ℕ → ℕ × ∀ n, T n := Nat.rec (0, ofNonempty) fun k p =>
    let N := p.1 + (e k).2
    (N' (e k).1 N p.2 + N + 1, update p.2 _ (s (e k).1 N p.2))
  have next (k : ℕ) : stage (k + 1) = (N' (e k).1 ((stage k).1 + (e k).2) (stage k).2 + ((stage k).1 + (e k).2) + 1,
      update (stage k).2 _ (s (e k).1 ((stage k).1 + (e k).2) (stage k).2)) := rfl
  have grows : StrictMono fun k => (stage k).1 := strictMono_nat_of_lt_succ fun k => by rw [next]; omega
  have settled {j k l : ℕ} (low : j < (stage k).1) (le : k ≤ l) : (stage l).2 j = (stage k).2 j := by
    induction l, le using Nat.le_induction with
    | base => rfl
    | succ l le ih =>
      have := grows.monotone le
      have := large (e l).1 ((stage l).1 + (e l).2) (stage l).2
      rw [next, ← ih]
      exact update_of_ne (by omega) _ _
  refine ⟨fun j => (stage (j + 1)).2 j, fun i => frequently_atTop.2 fun N => ?_⟩
  obtain ⟨k, hk⟩ := onto (i, N)
  refine ⟨_, le_trans (by rw [hk]; omega) (large (e k).1 ((stage k).1 + (e k).2) (stage k).2), ?_⟩
  refine (show (e k).1 = i by rw [hk]) ▸ good _ _ _ _ fun j low => ?_
  have first := settled (j := j) (k := j + 1) (grows.id_le (j + 1)) (le_max_left (j + 1) (k + 1))
  have second := settled (j := j) (k := k + 1) (by rw [next]; omega) (le_max_right (j + 1) (k + 1))
  exact first.symm.trans second

instance : Finite Move := .of_surjective (fun i : Fin 3 => ![Move.left, .stay, .right] i) <| by
  rintro (_ | _ | _)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

instance {s k : ℕ} : Finite (TuringMachine.Action s k) :=
  .of_injective (fun a => (a.next, a.inputMove, a.write, a.move, a.print)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ => by simp

instance : Countable TuringMachine :=
  Surjective.countable (f := fun p : Σ s : ℕ × ℕ, Fin s.1 ×
    (Fin s.1 → Option Bool → (Fin s.2 → Option Bool) → TuringMachine.Action s.1 s.2) => ⟨_, _, p.2.1, p.2.2⟩)
    fun M => ⟨⟨(M.states, M.tapes), M.start, M.action⟩, rfl⟩

/-- A machine computes only one function. -/
instance {α β : Type} [Coded α] [Coded β] : Countable {f : α → β // PolyTime f} :=
  Injective.countable (f := fun f => f.2.choose) fun f g same => Subtype.ext <| funext fun a => by
    obtain ⟨_, first⟩ := f.2.choose_spec
    obtain ⟨_, second⟩ := g.2.choose_spec
    rw [show f.2.choose = g.2.choose from same] at first
    exact encode_injective ((first a).unique (second a))

instance {α : Type} [Coded α] : Countable {M : OracleAlgorithm α (List Bool) Bool (List Bool) // M.IsPolyTime} :=
  Injective.countable (f := fun M => ((⟨_, M.2.rounds⟩ : {f // PolyTime f}), (⟨_, M.2.query⟩ : {f // PolyTime f}),
    (⟨_, M.2.output⟩ : {f // PolyTime f}))) <| by
    rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ same
    simp only [Prod.mk.injEq, Subtype.mk.injEq, funext_iff, Prod.forall] at same
    simp [funext_iff, same]

/-! ## The oracle and the protocol -/

/-- A question names a length, a secret and a party. It asks for a bit of the name, or for the key shared with another name. -/
abbrev Question : Type := Σ n, Str n × Bool × ℕ × Str (n + 7)

/-- A table for every length. Names are seven bits longer than secrets. -/
abbrev Tables : Type := ∀ n, Table (Str n) (Str (n + 7))

/-- The answer to a question about a secret with the row `r`. -/
def answer {k : ℕ} (r : Str k × Str k × (Str k → Bool) × (Str k → Bool)) (p : Bool) (j : ℕ) (w : Str k) : Bool :=
  if h : j < k then F2.toBool ((if p then r.2.1 else r.1) ⟨j, h⟩) else if p then r.2.2.2 w else r.2.2.1 w

/-- The oracle with the tables `T`. -/
def oracle (T : Tables) : Oracle :=
  extend encode (fun q : Question => answer ((T q.1).row q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2) fun _ => false

theorem oracle_encode (T : Tables) (q : Question) :
    oracle T (encode q) = answer ((T q.1).row q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
  encode_injective.extend_apply _ _ q

theorem oracle_congr {T T' : Tables} {s : List Bool}
    (same : ∀ q : Question, encode q = s → (T' q.1).row q.2.1 = (T q.1).row q.2.1) : oracle T' s = oracle T s := by
  by_cases question : ∃ q : Question, encode q = s
  · obtain ⟨q, rfl⟩ := question
    rw [oracle_encode, oracle_encode, same q rfl]
  · rw [oracle, oracle, extend_apply' _ _ _ question, extend_apply' _ _ _ question]

variable (O : Oracle)

/-- The party `p` reads the name of its secret bit by bit. -/
def name (p : Bool) (n : ℕ) (a : Str n) : Str (n + 7) :=
  strOfList _ ((List.range (n + 7)).map fun j => O (encode (⟨n, a, p, j, fun _ => 0⟩ : Question)))

/-- It asks for the key that it shares with the name `w`. -/
def key (p : Bool) (n : ℕ) (a : Str n) (w : Str (n + 7)) : F2 := F2.ofBool (O (encode (⟨n, a, p, n + 7, w⟩ : Question)))

/-- The parties exchange names. -/
def protocol (n : ℕ) : Protocol (Str n) (Str n) (Str (n + 7)) F2 where
  secretA := unif _
  secretB := unif _
  messages := 2
  sayA a _ := name O false n a
  sayB b _ := name O true n b
  keyA a t := key O false n a (t.getD 1 fun _ => 0)
  keyB b t := key O true n b (t.getD 0 fun _ => 0)

theorem runs : O.Runs (protocol O) := by
  have secret : O.Draws fun n => unif (Str n) := Oracle.draws_iff.2 (.of_pSample (.unif (by ptime)))
  have names (p : Bool) : O.Efficient fun n (x : Str n × List (Str (n + 7))) => name O p n x.1 := by
    have bits := OTime.map (O := fun _ => O) (e := ext enc fun n => Str n × List (Str (n + 7)))
      (l := fun x => List.range (x.1 + 7)) (f := fun x j => O (encode (⟨x.1, x.2.1, p, j, fun _ => 0⟩ : Question)))
      (by ptime) (OTime.ask (by ptime))
    exact Oracle.efficient_iff.2 (bits.apply fun x l => strOfList (x.1 + 7) l)
  have keys (p : Bool) (i : ℕ) :
      O.Efficient fun n (x : Str n × List (Str (n + 7))) => key O p n x.1 (x.2.getD i fun _ => 0) := by
    have bit := OTime.ask (O := fun _ => O) (e := ext enc fun n => Str n × List (Str (n + 7)))
      (q := fun x => encode (⟨x.1, x.2.1, p, x.1 + 7, x.2.2.getD i fun _ => 0⟩ : Question)) (by ptime)
    exact Oracle.efficient_iff.2 (bit.apply (γ := fun _ => F2) fun _ b => F2.ofBool b)
  exact ⟨(PTime.const 2).polyTime, secret, secret, names false, names true, keys false 1, keys true 0⟩

theorem name_oracle (T : Tables) (p : Bool) (n : ℕ) (a : Str n) :
    name (oracle T) p n a = if p then (T n).2.1 a else (T n).1 a := funext fun j => by
  simp [name, strOfList, oracle_encode, answer, Table.row]

/-- They always agree. -/
theorem error_protocol (T : Tables) (n : ℕ) : (protocol (oracle T) n).error = 0 := by
  simp [Protocol.error, protocol, Protocol.transcript, Protocol.history, Protocol.next, key, name_oracle, oracle_encode,
    answer, Table.row]

theorem ex_session (T : Tables) (n : ℕ) (φ : (Fin 2 → Str (n + 7)) × F2 → ℝ) :
    (protocol (oracle T) n).session.ex φ = (unif (Str n)).ex fun a => (unif (Str n)).ex fun b =>
      φ (![(T n).1 a, (T n).2.1 b], F2.ofBool ((T n).2.2 ((T n).1 a, (T n).2.1 b))) := by
  refine Law.ex_congr (unif (Str n)) fun a => Law.ex_congr (unif (Str n)) fun b => congrArg φ (Prod.ext (funext ?_) ?_)
  · exact Fin.forall_fin_two.2 ⟨name_oracle T false n a, name_oracle T true n b⟩
  · simp [protocol, Protocol.transcript, Protocol.history, Protocol.next, key, name_oracle, oracle_encode, answer, Table.row]

/-! ## Eavesdroppers -/

section Runs
variable {α β : Type} (M : OracleAlgorithm α (List Bool) Bool β) (x : α)

/-- The questions of a run. -/
def asked : List (List Bool) := (List.range (M.rounds x)).map fun k => M.query x (M.answers O x k)

variable {M O x} in
theorem run_congr {O' : Oracle} (same : ∀ s ∈ asked O M x, O' s = O s) : M.run O' x = M.run O x := by
  suffices ∀ k ≤ M.rounds x, M.answers O' x k = M.answers O x k from congrArg _ (this _ le_rfl)
  intro k le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OracleAlgorithm.answers, OracleAlgorithm.answers, ih (k.le_succ.trans le),
      same _ (List.mem_map.2 ⟨k, List.mem_range.2 le, rfl⟩)]

end Runs

/-- What an eavesdropper sees. -/
abbrev View : Type := Σ n, Fin 2 → Str (n + 7)

/-- A machine with coins and an oracle. -/
abbrev Machine : Type := Σ coins : {c : View → ℕ // PolyTime c},
  {M : OracleAlgorithm (Σ v, Str (coins.1 v)) (List Bool) Bool (List Bool) // M.IsPolyTime}

/-- Its guess. -/
def Machine.guess (E : Machine) (v : View) (r : Str (E.1.1 v)) : Bool := E.2.1.run O ⟨v, r⟩ = encode (1 : F2)

/-- The probability that the guess is right, if the parties use the table `t`. -/
def Machine.success (E : Machine) {n : ℕ} (t : Table (Str n) (Str (n + 7))) : ℝ :=
  (unif (Str n)).ex fun a => (unif (Str n)).ex fun b =>
    (unif _).pr fun r => E.guess O ⟨n, ![t.1 a, t.2.1 b]⟩ r = t.2.2 (t.1 a, t.2.1 b)

/-- A machine with fixed input and coins reads no more rows than it asks questions. -/
def Machine.spy (E : Machine) (T : Tables) {n q : ℕ} (few : ∀ t r, E.2.1.rounds ⟨⟨n, t⟩, r⟩ ≤ q) (t : Fin 2 → Str (n + 7))
    (r : Str (E.1.1 ⟨n, t⟩)) : Spy (Str n) (Str (n + 7)) q where
  guess s := E.guess (oracle (update T n s)) ⟨n, t⟩ r
  reads s := ((asked (oracle (update T n s)) E.2.1 ⟨⟨n, t⟩, r⟩).map
    (extend (fun y => encode (⟨n, y⟩ : Question)) Prod.fst fun _ _ => 0)).toFinset
  few s := (List.toFinset_card_le _).trans (by simpa [asked] using few t r)
  blind s s' same := by
    refine congrArg (fun y => decide (y = _)) (run_congr fun z mem => oracle_congr ?_)
    rintro ⟨m, y⟩ rfl
    obtain rfl | ne := eq_or_ne m n
    · simp only [update_self]
      exact same _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, mem,
        Injective.extend_apply (f := fun y => encode (⟨m, y⟩ : Question)) (encode_injective.comp sigma_mk_injective) _ _ y⟩))
    · simp only [update_of_ne ne]

/-- At any large length, some table defeats a given machine, whatever is put at much larger lengths. -/
theorem Machine.exists_table (E : Machine) (N : ℕ) (T : Tables) :
    ∃ n ≥ N, ∃ s, ∃ N', ∀ T' : Tables, (∀ j < N', T' j = update T n s j) → E.success (oracle T') (T' n) ≤ 0.58 := by
  have coins := E.1.2.ptime
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le (e := enc) E.2.2.rounds.ptime.pbound (by ptime)
  obtain ⟨q, hq, le'⟩ := PBound.exists_forall_le (e := enc) hb (by ptime)
  obtain ⟨d, poly⟩ := polyBounded_of_pbound hq
  have small : ∀ᶠ n : ℕ in atTop, 50 * ((n ^ d + d : ℕ) : ℝ) ≤ 2 ^ n := by growth
  obtain ⟨n, small, large⟩ := (small.and (eventually_ge_atTop N)).exists
  have few (t r) : E.2.1.rounds ⟨⟨n, t⟩, r⟩ ≤ n ^ d + d := (le _).trans ((le' _).trans (poly n))
  obtain ⟨s, best⟩ := (unif (Table (Str n) (Str (n + 7)))).exists_le_ex fun s => E.success (oracle (update T n s)) s
  have average := ex_guess_le fun v => law (E.spy T few ![v.1, v.2])
  have bound : E.success (oracle (update T n s)) s ≤ 0.58 := by
    refine best.trans (average.trans ?_)
    have : ((n ^ d + d : ℕ) : ℝ) / 2 ^ n ≤ 1 / 50 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : (2 : ℝ) ^ n / 2 ^ (n + 7) = 1 / 128 := by rw [pow_add]; field_simp; norm_num
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  obtain ⟨N', above⟩ := Finite.exists_le fun x : Σ t, Str (E.1.1 ⟨n, t⟩) =>
    ((asked (oracle (update T n s)) E.2.1 ⟨⟨n, x.1⟩, x.2⟩).map (extend encode (fun y : Question => y.1) 0)).sum
  refine ⟨n, large, s, N' + n + 1, fun T' agree => le_of_eq_of_le ?_ bound⟩
  have same (t r) : E.guess (oracle T') ⟨n, t⟩ r = E.guess (oracle (update T n s)) ⟨n, t⟩ r := by
    refine congrArg (fun y => decide (y = _)) (run_congr fun z mem => oracle_congr ?_)
    rintro y rfl
    have := (List.le_sum_of_mem (List.mem_map.2 ⟨_, mem, encode_injective.extend_apply _ _ y⟩)).trans (above ⟨t, r⟩)
    rw [agree y.1 (by omega)]
  rw [agree n (by omega), update_self]
  simp only [success, same]

end SomeOracle
open SomeOracle

/-- **Some oracle has key agreement.** -/
theorem exists_hasKeyAgreement : ∃ O : Oracle, O.HasKeyAgreement := by
  obtain ⟨T, hard⟩ := exists_forall_frequently (Good := fun (E : Machine) n T => E.success (oracle T) (T n) ≤ 0.58)
    Machine.exists_table
  refine ⟨oracle T, _, _, _, protocol _, runs _, ?_⟩
  rintro eve ⟨coins, g, few, ⟨M, fast, computes, -⟩, same⟩
  refine (hard ⟨⟨coins, few⟩, M, fast⟩).mono fun n small => ⟨(error_protocol T n).trans_le (by norm_num), ?_⟩
  refine le_of_eq_of_le ((ex_session T n _).trans (Law.ex_congr _ fun a => Law.ex_congr _ fun b => ?_)) small
  simp only [same]
  refine Law.pr_congr (unif _) fun r => ?_
  have output : M.run (oracle T) ⟨_, r⟩ = encode (1 : F2) ↔ g _ r = 1 := by rw [computes]; exact encode_injective.eq_iff
  refine ((by decide : ∀ (x : F2) (k : Bool), x = F2.ofBool k ↔ decide (x = 1) = k) _ _).trans ?_
  exact Eq.congr_left (decide_eq_decide.2 output.symm)

/-- So not every oracle breaks every protocol. -/
theorem exists_not_breaksEveryProtocol : ∃ O : Oracle, ¬O.BreaksEveryProtocol :=
  exists_hasKeyAgreement.imp fun _ has breaks => breaks.not_hasKeyAgreement has

end OneWayActions
