import WorstCaseEquivalence.Background.Queries
import WorstCaseEquivalence.Circuits.Model
import Shared.Complexity.PolyTime.Calculus.Parse
import Shared.Cryptography.Approximate.Loops
import Shared.Cryptography.Spaces

/-!
# From algorithms to circuits

A step that takes polynomial time has a circuit of polynomial size. That is too coarse for the search, whose size must be linear in
the number of guesses. So sizes are kept here as a weight times a polynomial, and loops are unrolled by hand.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography

variable {α : Type} {e : α → Tree}

/-- Data with short codes can be put on wires: write the code, and pad it with zeros. -/
theorem exists_wires {X : α → Type} [∀ a, Coded (X a)] (h : Bounded e X) :
    ∃ (_ : ∀ a, Bits (X a)) (_ : ∀ a, Coded (Idx (X a))), PSpace e X := by
  obtain ⟨b, ⟨c, b_le⟩, le_b⟩ := h
  obtain ⟨l, hl, fits⟩ : ∃ l : α → ℕ, PTime e l ∧ ∀ a (x : X a), (encode x).length ≤ l a :=
    ⟨fun a => ((e a).size + 1) ^ c, by polytime [ptime_size (e := e)],
      fun a x => (codeLength_eq x).trans_le ((le_b a x).trans (b_le a))⟩
  letI wires a : Bits (X a) := ⟨Fin (l a), fun i x => if (encode x).getD i false then 1 else 0⟩
  letI names a : Coded (Idx (X a)) := inferInstanceAs (Coded (Fin (l a)))
  refine ⟨wires, names, Listed.fin hl,
    (by polytime : PTime (ext e fun a => X a × Fin (l a)) fun p => (if (encode p.2.1).getD p.2.2 false then 1 else 0 : F2)), ?_⟩
  have parse : PTime (ext e fun a => Str (l a)) fun p => (Tree.parse (List.ofFn fun i => decide (p.2 i = 1))).fst :=
    PTree.fst (PTree.parse (by polytime))
  refine PTree.congr (PTree.pull parse (fun p : Σ a, X a => ⟨p.1, fun i => if (encode p.2).getD i false then 1 else 0⟩) .self) ?_
  rintro ⟨a, x⟩
  have padded : (List.ofFn fun i : Fin (l a) => decide ((if (encode x).getD i false then 1 else 0 : F2) = 1)) =
      encode x ++ List.replicate (l a - (encode x).length) false := by
    refine List.ext_getElem (by simpa using (Nat.add_sub_cancel' (fits a x)).symm) fun i _ _ => ?_
    by_cases lt : i < (encode x).length <;> simp [List.getElem_append, lt]
  show enc x = (Tree.parse _).fst
  rw [padded, encode, Tree.parse_word_append]
  rfl

variable (e) in
/-- `f a` has a circuit of the kind `M a` whose size is `w a` times a polynomial in the length of `e a`. -/
def PCircuit {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Bits (Y a)] (M : α → CircuitModel) (w : α → ℕ)
    (f : ∀ a, X a → Law (Y a)) : Prop :=
  ∃ s, PBound e s ∧ ∀ a, (M a).Has (f a) ((w a + 1) * s a)

variable {X Y Z : α → Type} [∀ a, Bits (X a)] [∀ a, Bits (Y a)] [∀ a, Bits (Z a)] {M : α → CircuitModel} {w w' : α → ℕ}
  {f f' : ∀ a, X a → Law (Y a)}

namespace PCircuit

theorem congr (h : PCircuit e M w f) (eq : ∀ a x, f' a x = f a x) : PCircuit e M w f' :=
  (funext₂ eq : f' = f) ▸ h

theorem mono (h : PCircuit e M w f) (le : ∀ a, w a ≤ w' a) : PCircuit e M w' f :=
  h.imp fun _ h => ⟨h.1, fun a => (M a).mono (h.2 a) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le a)))⟩

/-- A polynomial in the length of `e a` and in two numbers is a power of their sum times a polynomial in the length. -/
theorem exists_weight (h : PCircuit (fun a => .node (e a) (enc (w a, w' a))) M (fun _ => 0) f) :
    ∃ c, PCircuit e M (fun a => (w a + w' a) ^ c) f := by
  obtain ⟨s, ⟨c, le⟩, has⟩ := h
  refine ⟨c, _, (PBound.size.add (.const 7)).pow c, fun a => (M a).mono (has a) ?_⟩
  rw [zero_add, one_mul]
  refine (le a).trans ?_
  show ((e a).size + ((enc (w a)).size + (enc (w' a)).size + 1) + 1 + 1) ^ c ≤ _
  simp only [size_enc_nat]
  generalize sum : w a + w' a = t
  rcases t.eq_zero_or_pos with zero | pos
  · exact (Nat.pow_le_pow_left (by omega) c).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) c

variable [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (Z a)]
  [∀ a, Coded (Idx (Z a))]

private theorem short (h : PSpace e X) : PBound e fun a => len (X a) := h.idx.pbound_card

/-- A step in polynomial time that uses coins. -/
theorem random {r : α → ℕ} {g : ∀ a, X a × Str (r a) → Y a} (hr : PTime e r)
    (hg : PTime (ext e fun a => X a × Str (r a)) fun p => g p.1 p.2) (hX : PSpace e X) (hY : PSpace e Y) :
    PCircuit e M w fun a x => law fun ρ => g a (x, ρ) := by
  obtain ⟨s, hs, circuit⟩ := hg.hasCirc (hX.prod (.cube hr)) hY
  refine ⟨_, (((PBound.const 13).mul (hr.pbound.add hs)).add ((PBound.const 4).mul (short hX))).add
    ((PBound.const 2).mul (short hY)), fun a => (M a).mono ((M a).ofClassical ?_) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  exact ⟨r a, Nat.le_add_right .., g a, (circuit a).mono (Nat.le_add_left ..), fun _ => rfl⟩

/-- A deterministic step in polynomial time. -/
theorem pure (g : ∀ a, X a → Y a) (hg : PTime (ext e X) fun p => g p.1 p.2 := by ptime) (hX : PSpace e X := by ptime)
    (hY : PSpace e Y := by ptime) : PCircuit e M w fun a x => .pure (g a x) :=
  (random (g := fun a p => g a p.1) (.const 0) (by ptime) hX hY).congr fun _ _ => (law_const _).symm

omit [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Z a)] [∀ a, Coded (Idx (Z a))] in
theorem bind {g : ∀ a, Y a → Law (Z a)} (hf : PCircuit e M w f) (hg : PCircuit e M w g) (hY : PSpace e Y := by ptime) :
    PCircuit e M w fun a x => (f a x).bind (g a) := by
  obtain ⟨s, hs, first⟩ := hf
  obtain ⟨t, ht, second⟩ := hg
  refine ⟨_, (hs.add ht).add ((PBound.const 2).mul (short hY)), fun a => (M a).mono ((M a).bind (first a) (second a)) ?_⟩
  nlinarith [Nat.zero_le (w a * len (Y a))]

omit [∀ a, Coded (Z a)] [∀ a, Coded (Idx (Z a))] in
theorem andThen {g : ∀ a, X a × Y a → Law (Z a)} (hf : PCircuit e M w f) (hg : PCircuit e M w g) (hX : PSpace e X := by ptime)
    (hY : PSpace e Y := by ptime) : PCircuit e M w fun a x => (f a x).bind fun y => g a (x, y) := by
  obtain ⟨s, hs, first⟩ := hf
  obtain ⟨t, ht, second⟩ := hg
  refine ⟨_, ((hs.add ht).add ((PBound.const 4).mul (short hX))).add ((PBound.const 2).mul (short hY)),
    fun a => (M a).mono ((M a).andThen (first a) (second a)) ?_⟩
  nlinarith [Nat.zero_le (w a * len (X a)), Nat.zero_le (w a * len (Y a))]

/-- Polynomially many rounds. -/
theorem rounds {t : α → ℕ} {start : ∀ a, X a → Y a} {round : ∀ a, X a × Y a → Law (Y a)} (ht : PBound e t)
    (hstart : PTime (ext e X) fun p => start p.1 p.2) (hround : PCircuit e M w round) (hX : PSpace e X) (hY : PSpace e Y) :
    PCircuit e M w fun a x => randomSteps (fun (_ : Fin (t a)) y => round a (x, y)) (start a x) (t a) := by
  obtain ⟨s₀, hs₀, first⟩ := pure (M := M) (w := w) start hstart hX hY
  obtain ⟨s, hs, next⟩ := hround
  have upTo a : ∀ i ≤ t a, (M a).Has (fun x => randomSteps (fun (_ : Fin (t a)) y => round a (x, y)) (start a x) i)
      ((w a + 1) * (s₀ a + i * (s a + 4 * len (X a) + 2 * len (Y a)))) := fun i => by
    induction i with
    | zero => exact fun _ => (M a).mono (first a) (by simp)
    | succ i ih =>
      intro le
      simp only [randomSteps, dite_eq_left (Nat.lt_of_succ_le le)]
      exact (M a).mono ((M a).andThen (ih (by omega)) (next a))
        (by nlinarith [Nat.zero_le (w a * len (X a)), Nat.zero_le (w a * len (Y a))])
  exact ⟨_, hs₀.add (ht.mul ((hs.add ((PBound.const 4).mul (short hX))).add ((PBound.const 2).mul (short hY)))),
    fun a => upTo a _ le_rfl⟩

omit [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))] in
/-- **A loop over a fixed list has a size linear in its length,** however long the list is. -/
theorem loop (l : ∀ a, List (Z a)) {start : ∀ a, Y a} {step : ∀ a, X a → Y a → Z a → Y a} (hstart : PTime e start)
    (hstep : PTime (ext (ext e Z) fun p => X p.1 × Y p.1) fun p => step p.1.1 p.2.1 p.2.2 p.1.2) (hX : PSpace e X) (hY : PSpace e Y)
    (hZ : Bounded e Z) : PCircuit e M (fun a => (l a).length) fun a x => .pure ((l a).foldl (step a x) (start a)) := by
  obtain ⟨s₀, hs₀, first⟩ := pure (M := M) (w := fun _ => 0) (fun a (_ : X a) => start a) hstart.weaken hX hY
  obtain ⟨s', hs', next⟩ := pure (M := fun p : Σ a, Z a => M p.1) (w := fun _ => 0)
    (fun p (x : X p.1 × Y p.1) => step p.1 x.1 x.2 p.2) hstep ((hX.prod hY).pull _ ptree_ext) (hY.pull _ ptree_ext)
  obtain ⟨s, hs, le⟩ := hs'.exists_forall_le hZ
  have any a (l : List (Z a)) : (M a).Has (fun x => .pure (l.foldl (step a x) (start a)))
      (s₀ a + l.length * (s a + 4 * len (X a) + 2 * len (Y a))) := by
    induction l using List.reverseRecOn with
    | nil => exact (M a).mono (first a) (by simp)
    | append_singleton l z ih =>
      simp only [List.foldl_append, List.length_append, List.length_singleton]
      exact (M a).mono ((M a).andThen ih (next ⟨a, z⟩)) (by nlinarith [le ⟨a, z⟩])
  refine ⟨_, hs₀.add ((hs.add ((PBound.const 4).mul (short hX))).add ((PBound.const 2).mul (short hY))),
    fun a => (M a).mono (any a (l a)) ?_⟩
  nlinarith [Nat.zero_le ((l a).length * s₀ a)]

end PCircuit

/-- **An algorithm that calls a test becomes a circuit,** with one copy of the test for each call. -/
theorem PQueries.exists_circuit [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]
    {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] {n precision : α → ℕ} {T : ∀ a, Test (n a)}
    {f : ∀ p : Σ a, X a, Test (n p.1) → Law (Y p.1)} (hf : PQueries (ext e X) (fun p => ι p.1) f)
    (hT : PCircuit e M (fun _ => 0) T) (hprecision : PTime e precision) (hι : Listed e ι)
    (hkeys : PSpace e fun a => KeyMatrix (n a)) (bounded : Bounded e X) (hX : PSpace e X) (hY : PSpace e Y) :
    ∃ g : ∀ a, X a → Law (Y a), PCircuit e M (fun _ => 0) g ∧ ∀ a x, Close (1 / 2 ^ precision a) (g a x) (f ⟨a, x⟩ (T a)) := by
  obtain ⟨Plan, _, plan, ask, conclude, hplan, hask, hconclude, eq⟩ := hf
  obtain ⟨sample, hsample, close⟩ := hplan.exists_sample (hprecision.weaken (ι := X))
  obtain ⟨r, draw, hr, hdraw, drawn⟩ := PSample.common (f := fun a x => sample ⟨a, x⟩) hsample bounded
  have planned : PTree (ext e fun a => X a × Str (r a)) fun p => ext (ext e X) Plan ⟨⟨p.1, p.2.1⟩, draw p.1 p.2.1 p.2.2⟩ :=
    .node (by ptree) (by ptime : PTime _ fun p : Σ a, X a × Str (r a) => draw p.1 p.2.1 p.2.2)
  have toss := PCircuit.random (M := M) (w := fun _ => 0) (g := fun a (p : X a × Str (r a)) => p.2) hr (by ptime) hX (.cube hr)
  have questions := PCircuit.pure (M := M) (w := fun _ => 0) (fun a (p : X a × Str (r a)) => ask ⟨a, p.1⟩ (draw a p.1 p.2))
    (hask.pull _ planned) (by ptime) (.arrow hι hkeys)
  have tests : PCircuit e M (fun _ => 0) fun a (keys : ι a → KeyMatrix (n a)) => Law.pi fun i => T a (keys i) := by
    obtain ⟨s, hs, has⟩ := hT
    exact ⟨_, (PTime.fintypeCard hι).pbound.mul ((hs.add ((PBound.const 4).mul hkeys.idx.pbound_card)).add (.const 2)),
      fun a => (M a).mono ((M a).copies (ι a) (has a)) (by simp [len])⟩
  have conclusion := PCircuit.pure (e := e) (M := M) (w := fun _ => 0)
    (fun a (p : (X a × Str (r a)) × (ι a → F2)) => conclude ⟨a, p.1.1⟩ (draw a p.1.1 p.1.2) p.2)
    (hconclude.pull (fun p : Σ a, (X a × Str (r a)) × (ι a → F2) => ⟨⟨⟨p.1, p.2.1.1⟩, draw p.1 p.2.1.1 p.2.1.2⟩, p.2.2⟩)
      (.node (planned.pull (fun p : Σ a, (X a × Str (r a)) × (ι a → F2) => ⟨p.1, p.2.1⟩) (by ptree))
        (PTime.var (ι := fun a => (X a × Str (r a)) × (ι a → F2))).snd))
  refine ⟨_, toss.andThen ((questions.bind tests (.arrow hι hkeys)).andThen conclusion), fun a x => ?_⟩
  rw [eq]
  exact (drawn a x ▸ close ⟨a, x⟩ : Close _ (law (draw a x)) _).bind_left
    fun p => (Law.pi fun i => T a (ask ⟨a, x⟩ p i)).map (conclude ⟨a, x⟩ p)

end WorstCaseEquivalence
