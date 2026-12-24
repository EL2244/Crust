import TensorIsomorphism.Walk.Runs

/-!
# From messages to runs

The walk is defined by what each party says next. This file checks that the conversation which results consists of `N`
independent runs, and counts what is sent in it.
-/

noncomputable section
namespace TensorIsomorphism.Ladder
open Complexity Cryptography Finset

variable {𝓛 : Ladder}

/-! ## The messages of one run -/

/-- Message number `i` of a run with the given transcript and last bit. -/
def message (v : 𝓛.Transcript × F2) (i : ℕ) : 𝓛.Message where
  request j := if i = 2 * j.val then some (v.1 j).1 else none
  reply j := if i = 2 * j.val + 1 then some (v.1 j).2 else none
  last := if i = 2 * 𝓛.L then some v.2 else none

/-- Its first `m` messages. -/
def upTo (v : 𝓛.Transcript × F2) (m : ℕ) : List 𝓛.Message := (List.range m).map (message v)

section
variable {v : 𝓛.Transcript × F2} {m : ℕ} {j : 𝓛.Round}

@[simp] theorem length_upTo : (upTo v m).length = m := by simp [upTo]
theorem requestIn_upTo (h : 2 * j.val < m) : requestIn (upTo v m) j = (v.1 j).1 := by simp [requestIn, upTo, h, message]
theorem replyIn_upTo (h : 2 * j.val + 1 < m) : replyIn (upTo v m) j = (v.1 j).2 := by simp [replyIn, upTo, h, message]
theorem lastIn_upTo : lastIn (upTo v (2 * 𝓛.L + 1)) = v.2 := by simp [lastIn, upTo, message]

/-- A request depends only on the earlier public coins, and on the replies to earlier objects of the route. -/
theorem Bob.request_congr (B : 𝓛.Bob) {s : Strategy} {e e' : ∀ j : 𝓛.Round, 𝓛.Reply j}
    (coins : ∀ i < j, (e i).1 = (e' i).1) (replies : ∀ i < j, s.onRoute i → e i = e' i) :
    B.request s e j = B.request s e' j := by
  obtain ⟨_ | j, h⟩ := j
  · rfl
  have route (i : ℕ) (le : i ≤ j + 1) (lt) : B.route (fun i => (e i).1) i lt = B.route (fun i => (e' i).1) i lt :=
    route_congr lt rfl (fun _ _ => rfl) fun k hk => coins k (Fin.lt_def.2 (hk.trans_le le))
  refine ite_congr rfl (fun _ => congrArg Prod.fst (route _ le_rfl _)) fun _ =>
    ite_congr rfl (fun relay => ?_) fun _ => rfl
  simp only [correctAnswer, choice, route j j.le_succ,
    replies ⟨j, by omega⟩ (Fin.lt_def.2 j.lt_succ_self) (by simp [relay, Strategy.onRoute])]

variable (κ a : F2) (s : Strategy) (A : 𝓛.Alice) (B : 𝓛.Bob)

/-- The transcript and the last bit. -/
def sent : 𝓛.Transcript × F2 := ((talk a s A B).1, κ + (talk a s A B).2)

theorem bob_says (even : m % 2 = 0) : B.says s κ (upTo (sent κ a s A B) m) = message (sent κ a s A B) m := by
  simp only [Bob.says, message, length_upTo, Message.mk.injEq]
  refine ⟨funext fun j => ite_congr rfl (fun now => congrArg some ?_) fun _ => rfl,
    funext fun j => (ite_eq_right (by omega)).symm, ite_congr rfl (fun now => ?_) fun _ => rfl⟩
  · have heard (i) (lt : i < j) : replyIn (upTo (sent κ a s A B) m) i = A.reply a i (requests a s A B i) :=
      replyIn_upTo (by have := Fin.lt_def.1 lt; omega)
    exact B.request_congr (fun i lt => (congrArg Prod.fst (heard i lt) :)) fun i lt onRoute => by
      rw [heard i lt, requests_onRoute a s A B i onRoute]
  · exact congrArg (fun e => some (κ + B.guess s e)) (funext fun i => replyIn_upTo (by omega))

theorem alice_says (odd : m % 2 ≠ 0) : A.says a (upTo (sent κ a s A B) m) = message (sent κ a s A B) m := by
  simp only [Alice.says, message, length_upTo, Message.mk.injEq]
  refine ⟨funext fun j => (ite_eq_right (by omega)).symm, funext fun j => ?_, (ite_eq_right (by omega)).symm⟩
  exact ite_congr rfl (fun now => congrArg (fun y => some (A.reply a j y)) (requestIn_upTo (by omega))) fun _ => rfl

end

/-! ## A session -/

/-- The messages of parallel runs, as Eve is given them. -/
def layout {N : ℕ} (v : Fin N → 𝓛.Transcript × F2) (i : Fin (2 * 𝓛.L + 1)) (r : Fin N) : 𝓛.Message := message (v r) i

theorem ofRun_layout {N : ℕ} (v : Fin N → 𝓛.Transcript × F2) (r : Fin N) :
    ofRun r (List.ofFn (layout v)) = upTo (v r) (2 * 𝓛.L + 1) :=
  List.ext_getElem (by simp [ofRun, -List.ofFn_succ]) fun _ _ _ => by simp [ofRun, upTo, layout, -List.ofFn_succ]

/-- Laying the runs out takes no gates. -/
theorem isProj_layout {N : ℕ} : IsProj (layout (𝓛 := 𝓛) (N := N)) := by
  have box {X : Type} [Bits X] (c : Prop) [Decidable c] {f : 𝓛.Transcript × F2 → X} (hf : IsProj f) :
      IsProj fun v => if c then some (f v) else none :=
    .ite c (by rintro (_ | i); exacts [const_mem_inputs 1, hf i]) (.const none)
  have one (i : ℕ) :
      IsProj fun v : 𝓛.Transcript × F2 => ((message v i).request, (message v i).reply, (message v i).last) :=
    (IsProj.pi fun j => box _ ((IsProj.apply j).comp IsProj.id.fst).fst).prodMk
      ((IsProj.pi fun j => box _ ((IsProj.apply j).comp IsProj.id.fst).snd).prodMk (box _ IsProj.id.snd))
  exact .pi fun i => .pi fun r => IsProj.comp (g := (message · i)) (one i) (.apply r)

variable (𝓛) (lam : ℕ)

/-- The number of bits in all the messages and the key. -/
def sessionBits : ℕ := len ((Fin (2 * 𝓛.L + 1) → Fin (𝓛.N lam) → 𝓛.Message) × F2)

section
variable {𝓛 lam} (bob : F2 × (Fin (𝓛.N lam) → Strategy × 𝓛.Bob)) (alice : Fin (𝓛.N lam) → F2 × 𝓛.Alice)

/-- What is sent in each run, for given secrets of the parties. -/
def runs (r : Fin (𝓛.N lam)) : 𝓛.Transcript × F2 := sent bob.1 (alice r).1 (bob.2 r).1 (alice r).2 (bob.2 r).2

theorem next_eq (m : ℕ) : (𝓛.walk lam).next bob alice ((List.range m).map fun i r => message (runs bob alice r) i) =
    fun r => message (runs bob alice r) m := by
  simp only [Protocol.next, walk, ofRun, List.length_map, List.length_range, List.map_map]
  split_ifs with parity
  exacts [funext fun _ => bob_says _ _ _ _ _ parity, funext fun _ => alice_says _ _ _ _ _ parity]

theorem history_eq (m : ℕ) :
    (𝓛.walk lam).history bob alice m = (List.range m).map fun i r => message (runs bob alice r) i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Protocol.history, ih, next_eq, List.range_succ, List.map_append, List.map_singleton]

theorem view_eq : (𝓛.walk lam).view bob alice = layout (runs bob alice) :=
  funext fun i => by rw [Protocol.view, history_eq, next_eq]; rfl

theorem ofRun_transcript (r : Fin (𝓛.N lam)) :
    ofRun r ((𝓛.walk lam).transcript bob alice) = upTo (runs bob alice r) (2 * 𝓛.L + 1) := by
  rw [Protocol.transcript, history_eq, ofRun, List.map_map]
  rfl

end

/-- The runs are independent of each other and of the key. -/
theorem ex_secrets (φ : F2 → (Fin (𝓛.N lam) → F2 × 𝓛.Transcript × F2) → ℝ) :
    ((𝓛.walk lam).secretA.ex fun bob => (𝓛.walk lam).secretB.ex fun alice =>
      φ bob.1 fun r => ((alice r).1, talk (alice r).1 (bob.2 r).1 (alice r).2 (bob.2 r).2)) =
    (unif F2).ex fun κ => (𝓛.run.outcome.iid _).ex (φ κ) := by
  have one : 𝓛.run.outcome = ((randomStrategy 𝓛.L).prod 𝓛.bob).bind fun b =>
      ((unif F2).prod 𝓛.alice).map fun a => (a.1, talk a.1 b.1 a.2 b.2) := by
    ext ψ
    refine Eq.trans ?_ (Law.ex_comm ((unif F2).prod 𝓛.alice) ((randomStrategy 𝓛.L).prod 𝓛.bob) _)
    simp only [Run.outcome, Run.given, Law.ex_bind, Law.ex_map, play_eq, talks, Law.ex_prod]
    exact Law.ex_congr _ fun a => Law.ex_comm ..
  simp only [one, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

theorem session_eq : (𝓛.walk lam).session = (𝓛.run.session lam).map fun p => (layout p.1, p.2) := by
  ext φ
  simp only [Protocol.session, view_eq, Run.session, Run.seen, Law.iid, Law.pi_map]
  exact 𝓛.ex_secrets lam fun κ o => φ (layout fun r => ((o r).2.1, κ + (o r).2.2), κ)

theorem error_eq : (𝓛.walk lam).error = (unif F2).ex fun κ =>
    (𝓛.run.outcome.iid (Fin (𝓛.N lam))).pr fun o => (majority fun r => κ + (o r).2.2 + (o r).1) ≠ κ := by
  simp only [Protocol.error, Law.pr_eq]
  rw [← ex_secrets]
  refine Law.ex_congr _ fun bob => Law.ex_congr _ fun alice => if_congr ?_ rfl rfl
  show bob.1 ≠ (majority fun r => lastIn (ofRun r ((𝓛.walk lam).transcript bob alice)) + (alice r).1) ↔ _
  simp only [ofRun_transcript, lastIn_upTo]
  exact ne_comm

/-! ## Communication -/

/-- Each box is filled once. -/
theorem total_boxes (request reply : 𝓛.Round → ℕ) (last : ℕ) (bob alice) :
    total (fun m => ∑ j, ((if (m.request j).isSome then request j else 0) + if (m.reply j).isSome then reply j else 0) +
      if m.last.isSome then last else 0) ((𝓛.walk lam).transcript bob alice) =
    𝓛.N lam * (∑ j, (request j + reply j) + last) := by
  have sum (f : ℕ → ℕ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := rfl
  have first (j : 𝓛.Round) : 2 * j.val < 2 * 𝓛.L + 1 := by omega
  have second (j : 𝓛.Round) : 2 * j.val + 1 < 2 * 𝓛.L + 1 := by omega
  simp only [total, ofRun_transcript, upTo, List.map_map, sum, Function.comp, message, Option.isSome_ite,
    sum_add_distrib, sum_comm (s := range _) (t := (univ : Finset 𝓛.Round)), sum_ite_eq', mem_range, first, second,
    Nat.lt_add_one, ite_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_add]

theorem total_objects (bob alice) :
    total Message.objects ((𝓛.walk lam).transcript bob alice) = 𝓛.N lam * (𝓛.L + 𝓛.D) := by
  simpa [sum_add_distrib, total, D, funext Message.objects.eq_1] using
    𝓛.total_boxes lam (fun _ => 1) (fun j => Fintype.card (𝓛.Child j)) 0 bob alice

theorem total_bits (bob alice) : total Message.bits ((𝓛.walk lam).transcript bob alice) =
    𝓛.N lam * (∑ j : 𝓛.Round, (len (𝓛.X j) + len (𝓛.Reply j)) + 1) :=
  𝓛.total_boxes lam _ _ 1 bob alice

end TensorIsomorphism.Ladder
