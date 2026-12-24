import ShannonKEM.Quantum.Simulation.HashQuery.Checks
import ShannonKEM.Quantum.Simulation.Labels
/-!
# The two queries to the run's own random function

The hash function, the final hash function and the pads are different parts of one random function. So a
single query serves whichever of them is needed, and only its input has to be chosen.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {Ω ι : Type} {P : Params} {u n n' d d' : ℕ} {R : Ω → RandomFunction} {K : Set (Item Ω)}

/-- The part of a run's random function that has the given name, at inputs padded with zeros. -/
def source (F : RunFunction) (name : Bits (Fin 4)) (e : ι ↪ Fin 1200) (x : Bits ι) : Bits (Fin 1088) :=
  part (a := 4) (b := 1200) F name (extend e x 0)

theorem hashInput_withLink {q : Bits P.HashInput} {use block : ℕ}
    (start : ∀ i, q (inl (inl (inl i))) = digits (use + 256 * block) i) (link : Bits (Fin 256)) :
    hashInput use block (seedOf q) link (pointOf q) = ((fun i => q (inl (inl i))) ⧺ link) ⧺ pointOf q := by
  funext p
  rcases p with ((i | _) | _) | _
  exacts [(start i).symm, rfl, rfl, rfl]

theorem relinked_eq (q : Bits P.HashInput) (a : Bits (Fin 1088)) : relinked q a =
    ((fun i => q (inl (inl i))) ⧺ fun i =>
      q (inl (inr i)) + if truth (blockOf q = 0) = 1 then 0 else piece 0 a i) ⧺ pointOf q := by
  rw [relinked, hashInput_withLink (prefix_eq q)]
  refine congrArg (fun link => ((fun i => q (inl (inl i))) ⧺ link) ⧺ pointOf q) (funext fun i => ?_)
  simp only [truth_eq_one, Pi.add_apply, ite_apply, Pi.zero_apply, linkOf]

variable {label : Ω → Label} (known : bitsOf label ⊆ K)
include known

/-- Put the label and a name before an input. -/
theorem makes_labelled {name : Ω → Bits ι → Bits (Fin 4)} {rest : Ω → Bits ι → Bits (Fin 1200)}
    (h : Makes R K n d name) (h' : Makes R K n' d' rest) : ∃ input : Ω → Bits ι → Bits (Fin 1600),
    Makes R K (396 + n + n') (2 + d + d') input ∧ ∀ ω x,
      R ω (input ω x) = part (a := 4) (b := 1200) (runFunction (R ω) (label ω)) (name ω x) (rest ω x) :=
  ⟨_, (((Makes.stored known).pair ((h.pair h').keep _ finSumFinEquiv.symm.injective)).keep _
    (finSumFinEquiv (m := 396) (n := 1204)).symm.injective).le (by count_positions), fun _ _ => rfl⟩

variable (sizes : Sizes P) (constants : HasConstants K) (a b : Bits (Fin 4)) (e : P.HashInput ↪ Fin 1200)
include sizes constants

/-- The first value, from the query and the bit that says whether it asks for a step of a challenge. -/
theorem makes_firstValue (seed : Seed) : ∃ first : Ω → Bits (P.HashInput ⊕ Unit) → Bits (Fin 1088),
    Makes R K 153000 810 first ∧ ∀ ω z,
      (z (inr ()) = 1 → (useOf (z ∘ inl) = 6 ∧ blockOf (z ∘ inl) < P.κ) ∧ seedOf (z ∘ inl) = seed) →
      first ω z = firstValue seed (z ∘ inl) (source (runFunction (R ω) (label ω)) a e)
        (source (runFunction (R ω) (label ω)) b e) (z (inr ())) := by
  have short := sizes.2.1
  obtain ⟨before, circuit, spec⟩ := makes_prefixBefore (R := R) (K := K) sizes
  have step := Decides.bit (R := R) (K := K) (inr () : P.HashInput ⊕ Unit)
  have start := step.ite (circuit.within inl inl_injective)
    (.field (fun i => inl (inl (inl (inl i)))) fun _ _ h => by simpa using h) (by count_positions)
  have link := (step.copies (Fin 256) (by count_positions)).zipField (fun c x => if c = 1 then 0 else x)
    (fun i => inl (inl (inr i))) fun _ _ h => by simpa using h
  have whole : Makes R K 1960 360 fun _ (z : Bits (P.HashInput ⊕ Unit)) => if z (inr ()) = 1
      then ((before (z ∘ inl) ⧺ seedOf (z ∘ inl)) ⧺ 0) ⧺ pointOf (z ∘ inl) else z ∘ inl := by
    refine (((start.pair (.field (fun i : Fin 320 => inl (inl (inl (inr i))))
      fun _ _ h => by simpa using h)).pair link).pair
      (.field (fun p : Fin 256 ⊕ Fin P.m => inl (inr p)) fun _ _ h => by simpa using h)).congr
      (by count_positions) fun _ z p => ?_
    simp only [truth_eq_one]
    split_ifs <;> rcases p with ((_ | _) | _) | _ <;> rfl
  have final : Decides R K 11 18 fun z : Bits (P.HashInput ⊕ Unit) => useOf (z ∘ inl) = 20 :=
    (decides_use 20 (by omega)).reading inl inl_injective
  have name := final.ite (.stored (constants.bits b)) (.stored (constants.bits a)) (by count_positions)
  obtain ⟨input, made, asks⟩ := makes_labelled known name (whole.padded e e.injective)
  refine ⟨fun ω z => R ω (input ω z), (made.into .query).le (by count_positions), fun ω z facts => ?_⟩
  dsimp only
  rw [asks, firstValue, ← source]
  by_cases isStep : z (inr ()) = 1
  · obtain ⟨⟨use, range⟩, same⟩ := facts isStep
    rw [ite_eq_left isStep, ite_eq_left isStep, ite_eq_right (by omega), spec _ use range, same, stepBefore, hashInput]
    unfold digits
    with_reducible rfl
  · rw [ite_eq_right isStep, ite_eq_right isStep]
    split_ifs <;> rfl

/-- The input for the second value, which is a step of a chain or the pad of a tag. -/
theorem makes_secondInput (split : Fin u ⊕ Fin P.m ≃ Fin 1088) (e' : Fin 256 ⊕ Fin u ↪ Fin 1200) :
    ∃ input : Ω → Bits ((P.HashInput ⊕ Unit) ⊕ Fin 1088) → Bits (Fin 1600),
    Makes R K 8400 140 input ∧ ∀ ω z, R ω (input ω z) = if z (inl (inr ())) = 1
      then source (runFunction (R ω) (label ω)) a e (relinked (z ∘ inl ∘ inl) (z ∘ inr))
      else source (runFunction (R ω) (label ω)) b e'
        (pointOf (z ∘ inl ∘ inl) ∘ inl ⧺ restOf split (z ∘ inr)) := by
  have short := sizes.2.1
  have room : 256 + u ≤ 1200 := by simpa using Fintype.card_le_of_injective e' e'.injective
  let ι := (P.HashInput ⊕ Unit) ⊕ Fin 1088
  have step := Decides.bit (R := R) (K := K) (inl (inr ()) : ι)
  have start := (decides_block (P := P) (R := R) (K := K) 0 (by omega)).reading
    (fun i => (inl (inl i) : ι)) fun _ _ h => inl.inj (inl.inj h)
  have link := ((start.copies (Fin 256) (by count_positions)).zipWith (fun c x => if c = 1 then 0 else x)
    ((makes_piece 0 (by omega)).within inr inr_injective)).zipField (fun v x => x + v)
    (fun i => inl (inl (inl (inr i)))) fun _ _ h => by simpa using h
  have ofStep := (((Makes.field (fun i : Fin 64 ⊕ Fin 320 => (inl (inl (inl (inl i))) : ι))
    fun _ _ h => by simpa using h).pair link).pair
    (.field (fun p : Fin 256 ⊕ Fin P.m => inl (inl (inr p))) fun _ _ h => by simpa using h)).congr
    (F' := fun _ z => relinked (z ∘ inl ∘ inl) (z ∘ inr)) ⟨le_rfl, le_rfl⟩
    fun _ z p => (congrFun (relinked_eq (z ∘ inl ∘ inl) (z ∘ inr)) p).symm
  have ofTag := (Makes.field (R := R) (K := K) (fun i : Fin 256 => (inl (inl (inr (inl i))) : ι))
    fun _ _ h => by simpa using h).pair
    (.field (fun i => inr (split (inl i))) fun _ _ h => by simpa using h)
  obtain ⟨input, made, asks⟩ := makes_labelled known
    (step.ite (.stored (constants.bits a)) (.stored (constants.bits b)) (by count_positions))
    (step.ite (ofStep.padded e e.injective) (ofTag.padded e' e'.injective) (by count_positions))
  refine ⟨input, made.le (by count_positions), fun ω z => ?_⟩
  rw [asks]
  split_ifs <;> rfl

end ShannonKEM.KEM.Simulation.HashQuery
