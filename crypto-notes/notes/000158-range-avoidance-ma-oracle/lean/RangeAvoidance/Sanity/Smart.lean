import RangeAvoidance.Sanity.Loose
import Shared.Complexity.Boolean.Basic

/-!
# The relativized classes, and smart access, are not too small

The oracle against smart access would be worthless if smart machines could do nothing, or could not reach the oracle.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Cryptography

variable {A L : Lang}

/-! ## One problem of `prMA ^ A` gives access to `A` and to any other -/

/-- Arthur can look a string up. -/
theorem oracle_mem_prMAWith (A : Lang) : .ofSet A ∈ prMAWith A := by
  refine ⟨{p | p.1 ∈ A}, 0, (OTime.ask (O := fun _ => A.boolIndicator) PTime.self.fst).polyTimeWith,
    fun x (yes : x ∈ A) => ⟨[], Nat.zero_le _, ?_⟩, fun x (no : x ∉ A) _ => ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [coinProb_eq_pr_toBits, Law.pr_eq_one _ fun _ => yes]
    norm_num
  · simp only [Set.mem_ofPred_eq]
    rw [coinProb_eq_pr_toBits, Law.pr_eq_zero _ fun _ => no]
    norm_num

theorem askable_of_mem {Q : Problem} (h : Q ∈ prMAWith A) : (Questions.to A).merlin.Askable enc fun x _ => RightAbout Q x := by
  obtain ⟨V, c, hV, yes, no⟩ := h
  have bits {n} (x : Str n) : (List.ofFn x).map F2.toBool = toBits x := List.map_ofFn
  refine ⟨fun x => poly c (codeLength x) + 1, fun x => poly c (codeLength x),
    fun x _ τ r => V.boolIndicator (x, unpad (ofBits (poly c (codeLength x) + 1) (τ.map F2.toBool)), r.map F2.toBool),
    by ptime, by ptime, computes_of_oTime ((simulates_of_polyTimeWith hV).call (by ptime) fun _ => ()), fun x _ b may => ?_⟩
  simp only [MayAnswer, bits, ofBits_toBits, boolIndicator_eq_true] at may
  simp only [coinProb_eq_pr_toBits] at yes no
  cases b
  · refine ⟨fun hx => ?_, fun _ => rfl⟩
    obtain ⟨w, short, accepted⟩ := yes x hx
    exact ((may (pad _ w)).not_ge (by rwa [unpad_pad (Nat.lt_succ_of_le short)])).elim
  · obtain ⟨τ, h⟩ := may
    exact ⟨fun _ => rfl, fun hx => (h.not_ge (no x hx _)).elim⟩

/-- Any two problems reduce to a third. A reduction keeps the promise, so this serves smart machines too. -/
theorem prMAWith_directed {Q₁ Q₂ : Problem} (h₁ : Q₁ ∈ prMAWith A) (h₂ : Q₂ ∈ prMAWith A) :
    ∃ Q ∈ prMAWith A, Q₁.ReducesTo Q ∧ Q₂.ReducesTo Q := by
  have second {Q} (h : Q ∈ prMAWith A) := (Questions.to A).merlin.pull (e' := (enc : Bool × List Bool → Tree))
    (askable_of_mem h) Prod.snd PTime.self.snd fun _ _ _ h => h
  obtain ⟨Q, hQ, right⟩ := exists_problem (Questions.ite (PDec.eq PTime.self.fst (.const true)) (second h₁) (second h₂))
  exact ⟨Q, hQ,
    reducesTo_of_rightAbout (fun x => encode (true, x)) (PTime.polyTime (by ptime)) fun O hO x => right O hO (true, x),
    reducesTo_of_rightAbout (fun x => encode (false, x)) (PTime.polyTime (by ptime)) fun O hO x => right O hO (false, x)⟩

/-- Relative to the empty oracle, the size of a circuit is the usual one. -/
theorem inSize_of_inOracleSize {m s : ℕ} {f : (Fin m → Bool) → Bool} (h : InOracleSize ∅ f s) : InSize .binary f s := by
  obtain ⟨C, eval, allowed, size⟩ := h
  -- An oracle gate is constant, so every gate can be cut down to its first two arguments.
  let C' : Circuit (Fin m) Unit := ⟨C.size,
    fun j => ⟨min (C.gate j).arity 2, fun y => (C.gate j).fn fun a => if h : a.val < _ then y ⟨a, h⟩ else false⟩,
    fun j a => C.arg j (a.castLE (Nat.min_le_left _ _)), C.out, fun j _ => C.acyclic j _⟩
  have value (x) : C'.value x = C.value x := C'.value_unique x fun j => (C.value_eq x j).trans <| by
    rcases allowed j with binary | oracle
    · refine congrArg (C.gate j).fn (funext fun a => ?_)
      rw [dite_eq_left (show a.val < min (C.gate j).arity 2 by have := a.2; omega)]
      rfl
    · exact ((oracle _).trans (boolIndicator_eq_false.2 id)).trans ((oracle _).trans (boolIndicator_eq_false.2 id)).symm
  refine ⟨C', fun _ => Nat.min_le_right _ _,
    le_trans (by simp [C']) ((Finset.sum_le_sum (f := fun _ => 1) fun j _ => by split <;> omega).trans size),
    funext fun x => funext fun _ => ?_⟩
  rw [← eval, C.eval_eq, C'.eval_eq, Circuit.wire, value]

/-! ## Smart machines -/

variable {C : Set Problem} {advice : ℕ → ℕ}

theorem E_subset_ESmart : E ⊆ ESmart (prMAWith A) advice := fun L h => by
  obtain ⟨M, hM, rounds, run⟩ := exists_silent (x := fun p : List Bool × List Bool => (p.1, p.2, 2 ^ p.1.length))
    (f := fun p => L.boolIndicator p.1) ((mem_E_iff.1 h).pull Prod.fst (PTree.self.fst.node PTree.self.snd.snd))
  exact ⟨_, oracle_mem_prMAWith A, M, hM, fun m => ⟨List.replicate (advice m) false, List.length_replicate,
    fun O _ x eq => ⟨by subst eq; exact run O (x, _), by simp [rounds]⟩⟩⟩

/-- `A` itself, and every language of `MA ^ A`, is decided with smart access. -/
theorem mem_ESmart (h : .ofSet L ∈ C) : L ∈ ESmart C advice := by
  refine ⟨_, h, ⟨fun _ => 1, fun x _ => x.1, fun _ l => l.headD false⟩,
    isPolyTime_of_ptime (.const 1) PTree.self.fst.fst (PTime.var.headD (.const _)),
    fun m => ⟨List.replicate (advice m) false, List.length_replicate, fun O solves x _ => ⟨?_, fun _ _ => em (x ∈ L)⟩⟩⟩
  by_cases mem : x ∈ L
  · exact (solves.1 x mem).trans (boolIndicator_eq_true.2 mem).symm
  · exact (solves.2 x mem).trans (boolIndicator_eq_false.2 mem).symm

/-- The advice is read: one bit decides any language that depends only on the length. -/
theorem mem_ESmart_of_advice (bit : ℕ → Bool) : {x | bit x.length = true} ∈ ESmart (prMAWith A) fun _ => 1 := by
  obtain ⟨M, hM, rounds, run⟩ := exists_silent (x := fun p : List Bool × List Bool × ℕ => p)
    (f := fun p => p.2.1.headD false) (PTime.self.snd.fst.headD (.const _))
  refine ⟨_, oracle_mem_prMAWith A, M, hM, fun m => ⟨[bit m], rfl, fun O _ x eq => ⟨?_, by simp [rounds]⟩⟩⟩
  rw [boolIndicator_setOf fun x : List Bool => bit x.length]
  exact (run O (x, [bit m], 2 ^ m)).trans (congrArg bit eq.symm)

/-- Questions may be exponentially long, and so may Merlin's witnesses. -/
theorem mem_ESmart_of_long :
    {x | ∃ w : List Bool, w.length = 2 ^ x.length ∧ x ++ w ∈ A} ∈ ESmart (prMAWith A) advice := by
  let S : Set (List Bool × ℕ) := {p | ∃ τ : Str p.2, p.1 ++ toBits τ ∈ A}
  have check : Decides (ext enc fun p : List Bool × ℕ => Str p.2 × Str 0) (.to A) fun p _ => p.1.1 ++ toBits p.2.1 ∈ A :=
    ((computes_of_oTime (OTime.ask (q := fun p : Σ p : List Bool × ℕ, Str p.2 × Str 0 => p.1.1 ++ toBits p.2.1)
      (by ptime))).test (fun _ b => b = true) (by ptime)).congr fun _ _ => boolIndicator_eq_true.symm
  have reduces := exists_reducesTo_of_decides (P := .ofSet S) (m := fun _ => 0) (fun p τ _ => p.1 ++ toBits τ ∈ A) check
    (by ptime) (.const 0) (fun p ⟨τ, h⟩ => ⟨τ, by rw [Law.pr_eq_one _ fun _ => h]; norm_num⟩)
    fun p no τ => by rw [Law.pr_eq_zero _ fun _ h => no ⟨τ, h⟩]; norm_num
  refine mem_ESmart_of_reducesTo reduces (M := ⟨fun _ => 1, fun p _ => (p.1, p.2.2), fun _ l => l.headD false⟩)
    (isPolyTime_of_ptime (.const 1) (by ptime) (PTime.var.headD (.const _)))
    fun m => ⟨List.replicate (advice m) false, List.length_replicate, ?_⟩
  rintro O solves x rfl
  refine ⟨?_, fun _ _ => em (_ ∈ S)⟩
  have iff : (x, 2 ^ x.length) ∈ S ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ x ++ w ∈ A :=
    ⟨fun ⟨τ, h⟩ => ⟨_, length_toBits τ, h⟩, fun ⟨w, length, h⟩ => ⟨ofBits _ w, by rwa [toBits_ofBits length]⟩⟩
  by_cases mem : (x, 2 ^ x.length) ∈ S
  · exact (solves.1 _ mem).trans (boolIndicator_eq_true.2 (iff.1 mem)).symm
  · exact (solves.2 _ mem).trans (boolIndicator_eq_false.2 (mt iff.2 mem)).symm

/-- Smart access without advice is a special case of loose access. -/
theorem ESmart_subset_ELoose : (ESmart C fun _ => 0) ⊆ ELoose C := by
  rintro L ⟨Q, hQ, M, hM, smart⟩
  obtain ⟨M', hM', run⟩ := OTime.exists_algorithm (x := Prod.fst) <|
    hM.oTime (e := fun p : (List Bool × ℕ) × (List Bool → Bool) => enc p.1) (O := Prod.snd) (x := fun p => (p.1.1, [], p.1.2))
      (PTree.self.fst.node ((PTree.const .nil).node PTree.self.snd))
  refine ⟨Q, hQ, M', hM', fun O solves x => ?_⟩
  obtain ⟨u, empty, right⟩ := smart x.length
  obtain rfl := List.eq_nil_of_length_eq_zero empty
  exact (run ((x, 2 ^ x.length), O)).trans (right O solves x rfl).1

/-! ## Smart algorithms for a black box -/

variable {X Y : Type}

/-- Whether `y` is in the range is a question with one probe that is never borderline. -/
theorem exists_range_question [Finite X] [Nonempty X] (y : Y) : ∃ V : Question X Y, (∀ τ ω, (V.check τ ω).AtMost 1) ∧
    ∀ G, (y ∈ Set.range G → V.Yes G) ∧ (y ∉ Set.range G → V.No G) := by
  classical
  obtain ⟨n, ⟨point⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ X) :=
    ⟨Nat.card X - 1, by rw [Nat.sub_add_cancel Nat.card_pos]; exact ⟨(Finite.equivFin X).symm⟩⟩
  refine ⟨⟨n, 0, fun τ _ => .ask (point τ) fun y' => .ret (decide (y' = y))⟩, fun _ _ _ => trivial,
    fun G => ⟨fun ⟨x, hx⟩ => ⟨point.symm x, ?_⟩, fun missed τ => ?_⟩⟩
  · rw [Question.accept, Law.pr_eq_one _ fun _ => by simp [QueryAlg.run, hx]]
    norm_num
  · refine le_trans (Law.pr_eq_zero _ fun _ h => ?_).le (by norm_num)
    exact missed ⟨point τ, of_decide_eq_true h⟩

end RangeAvoidance
