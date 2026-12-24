import EvaluationWithoutOT.Attacks
import EvaluationWithoutOT.Sanity.Composition

/-!
# With three rounds, the table gives OT

This is the argument of Section 2.1, with Alice as the one who learns first. After two messages of a three-round
protocol, she knows the tile and Bob knows nothing about her row. Two runs that are stopped there make an OT, in which
she is the receiver.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Filter Shared
namespace Halfway

/-- The code of the first or the second row or column. -/
def entry (b : Bool) : BitString := if b then encode (1 : Fin 3) else encode (0 : Fin 3)

/-- The first or the second part of a tape. -/
def part (n : ℕ) (i : Bool) (r : BitString) : BitString := if i then r.drop n else r.take n

/-- What a party has from one run that is stopped after two messages: its tape and these messages. -/
abbrev Half := BitString × BitString × BitString

/-- A view of the transfer, which consists of an empty message and two such runs. -/
def glue (input : BitString) (u u' : Half) : View := ⟨input, u.1 ++ u'.1, [[], u.2.1, u.2.2, u'.2.1, u'.2.2]⟩

variable (P : Protocol ℕ)

/-- A message as it is sent. -/
def message (p : Party) (v : View) : BitString := (P.say p v).take P.length

/-- The tapes of Alice and Bob in one run. -/
def tapes : Law (BitString × BitString) := (randomString P.length).prod (randomString P.length)

/-- The half of `p` on the inputs `x` and `y`. -/
def half (p : Party) (x y : BitString) (r : BitString × BitString) : Half :=
  let m := message P alice ⟨x, r.1, []⟩
  (if p then r.2 else r.1, m, message P bob ⟨y, r.2, [m]⟩)

/-- All the messages of a run with at most three rounds, from Alice's half of it. -/
def finish (x : BitString) (u : Half) : List BitString :=
  [u.2.1, u.2.2, message P alice ⟨x, u.1, [u.2.1, u.2.2]⟩].take P.rounds

/-- Whose message in which view of a run is to be sent next. In run `i`, the sender of the transfer holds the column
`s i`. The receiver holds the second row if `i` is her choice, and the first row if not. -/
def next (n : ℕ) (p : Party) (v : View) : Party × View :=
  let i : Bool := decide (3 ≤ v.messages.length)
  if p then (alice, ⟨entry (v.input.getD 0 false == i), part n i v.tape, []⟩)
  else (bob, ⟨entry (v.input.getD (if i then 1 else 0) false), part n i v.tape,
    [v.messages.getD (if i then 3 else 1) []]⟩)

/-- The receiver's half of the run that she chose. -/
def chosen (n : ℕ) (v : View) : Half :=
  if v.input.getD 0 false then (v.tape.drop n, v.messages.getD 3 [], v.messages.getD 4 [])
  else (v.tape.take n, v.messages.getD 1 [], v.messages.getD 2 [])

/-- The transfer. The parties exchange their roles, so it begins with an empty message. -/
def transfer : Protocol Bool where
  rounds := 5
  length := P.length + P.length
  say p v := if v.messages.length = 0 then [] else message P (next P.length p v).1 (next P.length p v).2
  output _ v :=
    decide (P.output alice ⟨entry true, (chosen P.length v).1, finish P (entry true) (chosen P.length v)⟩ = 4)

variable {P}

theorem length_message (p : Party) (v : View) : (message P p v).length ≤ P.length := List.length_take_le ..

theorem mem_tapes {r : BitString × BitString} (h : r ∈ (tapes P).support) :
    r.1.length = P.length ∧ r.2.length = P.length :=
  (Law.mem_support_prod.1 h).imp length_of_mem_randomString length_of_mem_randomString

theorem views_eq (few : P.rounds ≤ 3) (x y : BitString) : P.views x y = (tapes P).map fun r =>
    (⟨x, r.1, finish P x (half P alice x y r)⟩, ⟨y, r.2, finish P x (half P alice x y r)⟩) := by
  obtain ⟨k, n, say, output⟩ := P
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp only at few; omega
  all_goals simp [Protocol.views, Protocol.transcript, Protocol.extend, Protocol.honest, tapes, finish, half, message]

theorem ex_views_transfer (s : Bool → Bool) (c : Bool) (φ : View × View → ℝ) :
    ((transfer P).views [s false, s true] [c]).ex φ = (tapes P).ex fun r => (tapes P).ex fun r' =>
      let halves (p : Party) (input : BitString) := glue input
        (half P p (entry (c == false)) (entry (s false)) r) (half P p (entry (c == true)) (entry (s true)) r')
      φ (halves bob [s false, s true], halves alice [c]) := by
  have short (p v) : (message P p v).take (P.length + P.length) = message P p v :=
    List.take_of_length_le ((length_message p v).trans (Nat.le_add_right ..))
  simp only [Protocol.views, tapes, Law.ex_map, Law.ex_prod, show (transfer P).length = P.length + P.length from rfl,
    ex_randomString_add]
  -- The order is a, a', b, b' on the left and b, a, b', a' on the right.
  refine ((randomString _).ex_congr fun a => Law.ex_comm ..).trans ((Law.ex_comm ..).trans ?_)
  refine Law.ex_congr_support _ fun b hb => Law.ex_congr_support _ fun a ha => (Law.ex_comm ..).trans ?_
  refine Law.ex_congr _ fun b' => Law.ex_congr _ fun a' => ?_
  have ha := length_of_mem_randomString ha
  have hb := length_of_mem_randomString hb
  simp [Protocol.transcript, Protocol.extend, Protocol.honest, transfer, next, part, glue, half, short,
    List.take_left' ha, List.take_left' hb, List.drop_left' ha, List.drop_left' hb]

/-- Alice learns the tile. -/
theorem output_eq (few : P.rounds ≤ 3) (h : P.Computes kushilevitz) (x y : Fin 3) {r : BitString × BitString}
    (hr : r ∈ (tapes P).support) :
    P.output alice ⟨encode x, r.1, finish P (encode x) (half P alice (encode x) (encode y) r)⟩ = kushilevitz x y := by
  have mem : _ ∈ (P.outputs (encode x) (encode y)).support :=
    Law.mem_support_map.2 ⟨_, (views_eq few _ _).symm ▸ Law.mem_support_map.2 ⟨r, hr, rfl⟩, rfl⟩
  rw [h x y, Law.support_pure, Finset.mem_singleton] at mem
  exact congrArg Prod.fst mem

/-- Alice cannot know the tile before Bob has spoken. -/
theorem two_le_rounds (few : P.rounds ≤ 3) (h : P.Computes kushilevitz) : 2 ≤ P.rounds := by
  by_contra! one
  obtain ⟨r, hr⟩ := (tapes P).support_nonempty
  have left := output_eq few h 1 0 hr
  have right := output_eq few h 1 1 hr
  obtain e | e : P.rounds = 0 ∨ P.rounds = 1 := by omega
  all_goals
    simp only [finish, half, e, List.take_succ_cons, List.take_zero] at left right
    exact absurd (left.symm.trans right) (by decide)

/-- The receiver obtains the bit that she chose. -/
theorem no_error (few : P.rounds ≤ 3) (h : P.Computes kushilevitz) :
    ((transfer P).transfer.pr fun t => (transfer P).output bob t.bobView ≠ t.s t.c) ≤ 0 := by
  simp only [Protocol.transfer, Law.pr_eq, Law.ex_bind, Law.ex_map, ex_views_transfer]
  refine Law.ex_le_const _ fun s => Law.ex_le_const _ fun c => Law.ex_le_const_support _ fun r hr =>
    Law.ex_le_const_support _ fun r' hr' => (ite_eq_right (not_not.2 ?_)).le
  have tile (b : Bool) {r} (hr : r ∈ (tapes P).support) : decide (P.output alice
      ⟨entry true, r.1, finish P (entry true) (half P alice (entry true) (entry b) r)⟩ = 4) = b := by
    cases b
    · exact decide_eq_false ((output_eq few h 1 0 hr).trans_ne (by decide))
    · exact decide_eq_true (output_eq few h 1 1 hr)
  cases c
  · simpa [transfer, chosen, glue, half, List.take_left' (mem_tapes hr).1] using tile (s false) hr
  · simpa [transfer, chosen, glue, half, List.drop_left' (mem_tapes hr).1] using tile (s true) hr'

/-! ## Privacy -/

/-- The view with `u` as run `i` and `w` as the other run. -/
def place (i : Bool) (input : BitString) (u w : Half) : View := if i then glue input w u else glue input u w

variable (P) in
/-- In either place of a view of `p`, and next to any other run, `D` cannot tell apart the stopped runs on two
pairs of inputs. -/
def Alike (D : Law (View → Bool)) (ε : ℝ) (p : Party) (x y x' y' : BitString) : Prop :=
  ∀ i input, input.length ≤ 2 → ∀ a b, ∀ r' ∈ (tapes P).support,
    |((tapes P).ex fun r => D.pr (· (place i input (half P p x y r) (half P p a b r')) = true)) -
      (tapes P).ex fun r => D.pr (· (place i input (half P p x' y' r) (half P p a b r')) = true)| ≤ ε

variable (P) in
/-- The probability that `D` accepts a view of `p`. -/
def accepts (D : Law (View → Bool)) (p : Party) (input x y x' y' : BitString) : ℝ :=
  (tapes P).ex fun r => (tapes P).ex fun r' => D.pr (· (glue input (half P p x y r) (half P p x' y' r')) = true)

variable {D : Law (View → Bool)} {ε : ℝ} {p : Party} {x y x' y' input : BitString}

theorem Alike.second (h : Alike P D ε p x y x' y') (short : input.length ≤ 2) (a b : BitString) :
    |accepts P D p input a b x y - accepts P D p input a b x' y'| ≤ ε := by
  rw [accepts, accepts, ← Law.ex_sub]
  exact (Law.abs_ex_le ..).trans (Law.ex_le_const_support _ fun r hr => h true input short a b r hr)

theorem Alike.first (h : Alike P D ε p x y x' y') (short : input.length ≤ 2) (a b : BitString) :
    |accepts P D p input x y a b - accepts P D p input x' y' a b| ≤ ε := by
  rw [accepts, accepts, Law.ex_comm,
    Law.ex_comm (tapes P) (tapes P) fun r r' => D.pr (· (glue _ (half P p x' y' r) _) = true), ← Law.ex_sub]
  exact (Law.abs_ex_le ..).trans (Law.ex_le_const_support _ fun r hr => h false input short a b r hr)

theorem guessingAdvantage_eq (target : (Bool → Bool) → Bool → Bool) :
    guessingAdvantage D ((transfer P).transfer.map fun t => (if p then t.aliceView else t.bobView, target t.s t.c)) =
      ((unif (Bool → Bool)).ex fun s => (unif Bool).ex fun c =>
        let q := accepts P D p (if p then [s false, s true] else [c])
          (entry (c == false)) (entry (s false)) (entry (c == true)) (entry (s true))
        if target s c then q else 1 - q) - 1 / 2 := by
  have swap (μ : Law (View × Bool)) : guessingAdvantage D μ = (μ.ex fun x => D.pr (· x.1 = x.2)) - 1 / 2 :=
    congrArg (· - 1 / 2) (Law.ex_comm ..)
  simp only [swap, Protocol.transfer, Law.ex_bind, Law.ex_map, ex_views_transfer, accepts]
  refine congrArg (· - 1 / 2) (Law.ex_congr _ fun s => Law.ex_congr _ fun c => ?_)
  cases target s c <;> cases p <;> simp [-Bool.not_eq_true, pr_bit_false, Law.ex_sub]

/-- The sender cannot guess the choice, if he cannot tell the first two rows apart. -/
theorem choice_hidden (h : ∀ b, Alike P D ε bob (entry true) (entry b) (entry false) (entry b)) :
    guessingAdvantage D ((transfer P).transfer.map fun t => (t.aliceView, t.c)) ≤ ε := by
  refine (guessingAdvantage_eq (p := bob) fun _ c => c).trans_le (sub_le_iff_le_add.2 (Law.ex_le_const _ fun s => ?_))
  have one := abs_le.1 ((h (s false)).first (input := [s false, s true]) le_rfl (entry false) (entry (s true)))
  have two := abs_le.1 ((h (s true)).second (input := [s false, s true]) le_rfl (entry false) (entry (s false)))
  simp [ex_unif_bool]
  linarith

/-- The receiver cannot guess the other bit, if in the first row she cannot tell the first two columns apart. -/
theorem bit_hidden (h : Alike P D ε alice (entry false) (entry true) (entry false) (entry false)) :
    guessingAdvantage D ((transfer P).transfer.map fun t => (t.bobView, t.s !t.c)) ≤ ε := by
  refine (guessingAdvantage_eq (p := alice) fun s c => s !c).trans_le ?_
  have one (b) := abs_le.1 (h.first (input := [true]) one_le_two (entry true) (entry b))
  have two (b) := abs_le.1 (h.second (input := [false]) one_le_two (entry true) (entry b))
  rw [← ex_unif_comp (e := fun s : Bool × Bool => fun b => if b then s.2 else s.1) (law_bijective (by decide))]
  simp [ex_unif_pair, ex_unif_bool]
  linarith [one false, one true, two false, two true]

/-! ## Reductions -/

variable {O : Oracle} {P : ℕ → Protocol ℕ} {R : ℕ → ℕ} {A : ℕ → Law (View → Bool)} {m : Model}

theorem efficient_message {α : Type} [Coded α] (hP : Protocol.IsEfficient m O P) {ask : α × ℕ → Party × View}
    (h : PolyTime ask) :
    Efficient m O fun κ x => message (P κ) (ask (x, (P κ).length)).1 (ask (x, (P κ).length)).2 :=
  (hP.length.comp (φ := fun _ : α => ()) (by polytime)).andThen <| (hP.say.comp h).andThen <|
    .of_polyTime (f := fun z : (α × ℕ) × BitString => z.2.take z.1.2) (by polytime)

theorem efficient_transfer (hP : Protocol.IsEfficient m O P) : Protocol.IsEfficient m O fun κ => transfer (P κ) where
  rounds := .of_polyTime (f := fun _ : Unit => 5) (by polytime)
  length := hP.length.andThen (.of_polyTime (f := fun z : Unit × ℕ => z.2 + z.2) (by polytime))
  say :=
    have : PolyTime fun z : (Party × View) × ℕ => next z.2 z.1.1 z.1.2 := by
      unfold next part entry
      polytime
    (efficient_message hP this).andThen <| .of_polyTime
      (f := fun z : (Party × View) × BitString => if z.1.2.messages.length = 0 then [] else z.2) (by polytime)
  output := by
    have run : PolyTime fun z : View × ℕ => chosen z.2 z.1 := by
      unfold chosen
      polytime
    have last := efficient_message hP (α := Party × View) (ask := fun z => (alice,
      ⟨entry true, (chosen z.2 z.1.2).1, [(chosen z.2 z.1.2).2.1, (chosen z.2 z.1.2).2.2]⟩)) (by polytime)
    have tile := hP.output.comp (φ := fun z : (((Party × View) × BitString) × ℕ) × ℕ => (alice, ⟨entry true,
      (chosen z.1.2 z.1.1.1.2).1, [(chosen z.1.2 z.1.1.1.2).2.1, (chosen z.1.2 z.1.1.1.2).2.2, z.1.1.2].take z.2⟩))
      (by polytime)
    exact (last.andThen <| (hP.length.comp (φ := fun _ => ()) (by polytime)).andThen <|
      (hP.rounds.comp (φ := fun _ => ()) (by polytime)).andThen tile).andThen <|
        .of_polyTime (f := fun z : (Party × View) × ℕ => decide (z.2 = 4)) (by polytime)

/-- The view of a run is put into a view of the transfer. The list holds the input and the other run. -/
def embed (i : Bool) (w : List BitString) (v : View) (reply : BitString) : View :=
  place i (w.getD 0 []) (v.tape, v.messages.getD 0 [], reply) (w.getD 1 [], w.getD 2 [], w.getD 3 [])

/-- An adversary of the transfer gives distinguishers for the table, with the best input and other run wired in. -/
theorem hides_embed (secure : SecurelyEvaluates O R P kushilevitz) (hA : EfficientAdversary m O A)
    {reply : ℕ → View → BitString} (hr : Efficient .uniform O reply) (c : ℕ) :
    ∀ᶠ κ : ℕ in atTop, ∀ i w, w.length ≤ 4 → (∀ z ∈ w, z.length ≤ (P κ).length + 4) →
      (P κ).Hides kushilevitz ((A κ).map fun a v => a (embed i w v (reply κ v))) (1 / (κ : ℝ) ^ c) := by
  refine eventually_all.2 fun i => ?_
  let D κ w := (A κ).map fun a v => a (embed i w v (reply κ v))
  let Short κ (w : List BitString) := w.length ≤ 4 ∧ ∀ z ∈ w, z.length ≤ (P κ).length + 4
  have best κ : ∃ w, Short κ w ∧ ((P κ).Hides kushilevitz (D κ w) (1 / (κ : ℝ) ^ c) →
      ∀ w', Short κ w' → (P κ).Hides kushilevitz (D κ w') (1 / (κ : ℝ) ^ c)) := by
    by_cases all : ∀ w', Short κ w' → (P κ).Hides kushilevitz (D κ w') (1 / (κ : ℝ) ^ c)
    · exact ⟨[], by simp [Short], fun _ => all⟩
    · push Not at all
      exact all.imp fun w h => ⟨h.1, fun hides => absurd hides h.2⟩
  choose w short best using best
  have poly := Efficient.polyBounded secure.efficient.length
  obtain ⟨n, f, hf, e⟩ := hA.nonuniform
  have build : PolyTime fun z : ((BitString × View) × List BitString) × BitString =>
      (z.1.1.1, embed i z.1.2 z.1.1.2 z.2) := by
    unfold embed place glue
    polytime
  have wired := Efficient.wired (O := O) (α := BitString × View) (w := w)
    (s := fun κ => ((P κ).length + 4) * (4 * ((P κ).length + 4) + 2) + 1) (by fun_prop)
    fun κ => codeLength_messages ((short κ).1.trans (Nat.le_add_left ..)) (short κ).2
  have efficient : EfficientAdversary .nonuniform O fun κ => D κ (w κ) :=
    ⟨n, _, wired.andThen ((hr.nonuniform.comp (φ := fun z => z.1.2) (by polytime)).andThen (hf.comp build)),
      fun κ => by simp only [D, e, Law.map_map]⟩
  filter_upwards [secure.secure _ efficient c] with κ hides w' one two using best κ hides w' ⟨one, two⟩

/-- What these distinguishers cannot tell apart, the adversary cannot tell apart in either place. -/
theorem alike_of_hides {P : Protocol ℕ} {reply : View → BitString} {μ ν : Law View} {f g : BitString × BitString → View}
    (hμ : μ = (tapes P).map f) (hν : ν = (tapes P).map g)
    (hf : ∀ r, ((f r).tape, (f r).messages.getD 0 [], reply (f r)) = half P p x y r)
    (hg : ∀ r, ((g r).tape, (g r).messages.getD 0 [], reply (g r)) = half P p x' y' r)
    (h : ∀ i w, w.length ≤ 4 → (∀ z ∈ w, z.length ≤ P.length + 4) →
      distinguishingAdvantage (D.map fun a v => a (embed i w v (reply v))) μ ν ≤ ε) : Alike P D ε p x y x' y' := by
  intro i input short a b r' hr'
  let u := half P p a b r'
  have tape : u.1.length = P.length := by cases p; exacts [(mem_tapes hr').1, (mem_tapes hr').2]
  have first : u.2.1.length ≤ P.length := length_message ..
  have second : u.2.2.length ≤ P.length := length_message ..
  refine le_trans (le_of_eq ?_) (h i [input, u.1, u.2.1, u.2.2] le_rfl (by simp; omega))
  simp only [distinguishingAdvantage, hμ, hν, Law.ex_map, Law.ex_sub, pr_bit_true, embed, hf, hg, Law.ex_comm D]
  rfl

end Halfway
open Halfway

theorem three_rounds_give_ot : ThreeRoundsGiveOT := by
  intro O P secure none
  refine none .uniform _ (efficient_transfer secure.efficient) fun A B hA hB c => Eventually.frequently ?_
  have reply (b : Bool) := efficient_message secure.efficient
    (ask := fun z : View × ℕ => (bob, ⟨entry b, z.1.tape, [z.1.messages.getD 0 []]⟩)) (by polytime)
  have heard : Efficient .uniform O fun _ (v : View) => v.messages.getD 1 [] := .of_polyTime (by polytime)
  filter_upwards [secure.correct, eventually_all.2 fun b => hides_embed secure hA (reply b) c,
    hides_embed secure hB heard c] with κ correct rows columns
  have few := secure.rounds κ
  obtain ⟨k, hk⟩ : ∃ k, (P κ).rounds = k + 2 := ⟨_, (Nat.sub_add_cancel (two_le_rounds few correct)).symm⟩
  have view (side : View × View → View) (x y : Fin 3) :=
    (congrArg (·.map side) (views_eq few (encode x) (encode y))).trans (Law.map_map ..)
  refine max_le ((no_error few correct).trans (by positivity)) (max_le (choice_hidden fun b => ?_) (bit_hidden ?_))
  · refine alike_of_hides (view Prod.snd 1 2) (view Prod.snd 0 2) (fun r => ?_) (fun r => ?_)
      fun i w one two => (rows b i w one two).2 1 0 2 rfl
    all_goals simp [finish, hk, half, entry]
  · refine alike_of_hides (view Prod.fst 0 1) (view Prod.fst 0 0) (fun r => ?_) (fun r => ?_)
      fun i w one two => (columns i w one two).1 0 1 0 rfl
    all_goals simp [finish, hk, half, entry]

end EvaluationWithoutOT
