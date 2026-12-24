import MALowerBound.Background.Oracles

/-!
# The census technique

An NP machine can answer a round of nonadaptive queries to NP by itself, if it is told how many of the answers are yes.
It guesses that many queries, with a witness for each, and is then sure that the other answers are no. Told a larger
number, it gets stuck. These are properties (i) and (ii) in Step 3 of the proof of Proposition 9.3.

We take them as the definition of an algorithm with nonadaptive queries, since they are what the proof uses and since
they compose well: side by side the counts are added, and one round after another they are the two digits of one count.
`Census/Parallel.lean` shows that the notion is the usual one.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {O : Lang} {α α' X : Type} [Coded X] {e : α → Tree} {e' : α' → Tree}
  {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-- `f` is computed by census. An NP machine has runs, each with an input, a count and a result. On the input `e a` the
largest count is `count a`, and the only result with that count is `f a`. -/
def ByCensus (O : Lang) (e : α → Tree) (f : ∀ a, β a) : Prop :=
  ∃ (Run : Set (Tree × ℕ × Tree)) (count : α → ℕ), PIn enc (· ∈ Run) (NPWith O) ∧ PSize e count ∧ PSize e f ∧
    (∀ a, (e a, count a, enc (f a)) ∈ Run) ∧
    ∀ a N y, (e a, N, y) ∈ Run → count a ≤ N → N = count a ∧ y = enc (f a)

@[ptime] theorem ptime_code {f : ∀ a, β a} (h : PTime e f) : PTime e fun a => enc (f a) := h

/-- An NP machine may guess any short data. -/
theorem guess {q : α → X → Prop} {b : α → ℕ} (hb : PTime e b)
    (hq : PIn (ext e fun _ => X) (fun p => q p.1 p.2) (NPWith O)) (hX : Recognized e fun _ => X := by ptime) :
    PIn e (fun a => ∃ w, codeLength w ≤ b a ∧ q a w) (NPWith O) :=
  (PIn.exists_short (q := fun a w => codeLength w ≤ b a ∧ q a w) hX (.guard (by ptime) hq) hb.pbound
    fun _ w h => ⟨w, codeLength_eq w ▸ h.1, h⟩).mono withWitness_withWitness.subset

namespace ByCensus

variable {f : ∀ a, β a}

theorem congr {g : ∀ a, β a} (h : ByCensus O e f) (eq : ∀ a, g a = f a) : ByCensus O e g := funext eq ▸ h

/-- A machine that makes a guess, checks it, and reads the count and the result off the guess. -/
theorem of_guess (Valid : Tree → X → Prop) (count : Tree → X → ℕ) (result : X → Tree) (best : α → X)
    (check : PIn enc (fun p : Tree × X => Valid p.1 p.2) (NPWith O))
    (read : PTime enc fun p : Tree × X => (count p.1 p.2, result p.2)) (small : PSize e best)
    (valid : ∀ a, Valid (e a) (best a))
    (sound : ∀ a w, Valid (e a) w → count (e a) (best a) ≤ count (e a) w →
      count (e a) w = count (e a) (best a) ∧ result w = enc (f a))
    (hX : Recognized (enc : Tree × ℕ × Tree → Tree) fun _ => X := by ptime) : ByCensus O e f := by
  have right (a : α) := (sound a _ (valid a) le_rfl).2
  have short : PSize e fun a => (e a, best a) := PSize.pair (f := e) PBound.size small
  obtain ⟨c, hc⟩ := small.le_poly_size
  have both : PTime (ext enc fun _ : Tree × ℕ × Tree => X) fun p => (p.1.1, p.2) := by ptime
  refine ⟨{r | ∃ w, codeLength w ≤ poly c (codeLength r.1) ∧ (count r.1 w, result w) = r.2 ∧ Valid r.1 w},
    fun a => count (e a) (best a),
    guess (by ptime) (.guard (.eq (read.pull _ both) (by ptime)) (check.pull _ both)) hX,
    read.fst.size.pull_of_size _ short, (read.snd.size.pull_of_size _ short).of_le fun a => (right a) ▸ le_rfl,
    fun a => ⟨best a, (codeLength_eq _).trans_le (hc a), by rw [right], valid a⟩, ?_⟩
  rintro a N y ⟨w, -, eq, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (count (e a) w, result w) = (N, y) from eq)
  exact sound a w h

theorem pull (h : ByCensus O e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    ByCensus O e' fun a => f (φ a) := by
  obtain ⟨Run, count, inNP, few, small, run, sound⟩ := h
  obtain ⟨G, hG, eq⟩ := PTime.exists_on_trees (f := fun a => e (φ a)) hφ .nil
  exact ⟨{r | (G r.1, r.2) ∈ Run}, fun a => count (φ a),
    inNP.pull _ ((hG.pull _ PTime.self.fst).pair PTime.self.snd), few.pull φ hφ, small.pull φ hφ,
    fun a => by simpa [eq] using run (φ a), fun a => by simpa [eq] using sound (φ a)⟩

theorem of_ptimeWith (h : PTimeWith O e f) : ByCensus O e f := by
  obtain ⟨L, hL, graph⟩ := (PTimeWith.test (e := ext e fun _ => Tree) (f := fun p => enc (f p.1))
    (OTime.pull h _ ptree_ext) fun p y => p.2 = y).exists_lang
  exact of_guess (fun x y => encode (x, y) ∈ L) (fun _ _ => 0) (fun y => y) (fun a => enc (f a))
    (.of_mem (subset_withWitness hL) (by ptime)) (by ptime) h.size (fun a => (graph ⟨a, _⟩).1 rfl)
    fun a y h _ => ⟨rfl, (graph ⟨a, y⟩).2 h⟩

theorem of_ptime (h : PTime e f) : ByCensus O e f := of_ptimeWith h.oTime

/-- One query. The machine may always say no, and says yes only with a witness. -/
theorem ask {p : α → Prop} [∀ a, Decidable (p a)] (h : PIn e p (NPWith O)) : ByCensus O e fun a => decide (p a) := by
  obtain ⟨L, hL, iff⟩ := h.exists_lang
  replace iff : ∀ a, encode (e a) ∈ L ↔ p a := fun a => (iff a).symm
  refine of_guess (fun x b => b = false ∨ encode x ∈ L) (fun _ b => if b then 1 else 0) enc (fun a => decide (p a))
    (.or (PDec.pIn (by ptime)) (.of_mem hL (by ptime))) (by ptime) ((Bounded.const Bool).psize _)
    (fun a => ?_) fun a b => ?_
  · by_cases h : p a <;> simp [iff, h]
  · by_cases h : p a <;> cases b <;> simp [iff, h]

/-- One round after another. The first count is the leading digit of the combined count. -/
theorem bind (hf : ByCensus O e f) (g : ∀ a, β a → γ a) (hg : ByCensus O (ext e β) fun p => g p.1 p.2) :
    ByCensus O e fun a => g a (f a) := by
  obtain ⟨Run, count, inNP, few, small, run, sound⟩ := hf
  obtain ⟨Run', count', inNP', few', small', run', sound'⟩ := hg
  have short : PBound e fun a => (ext e β ⟨a, f a⟩).size := PSize.pair (f := e) PBound.size small
  replace few' : PSize e fun a => count' ⟨a, f a⟩ := few'.pull_of_size _ short
  obtain ⟨c, hc⟩ := few'.le_poly_size
  have digit (a : α) : count' ⟨a, f a⟩ < poly c (codeLength (e a)) :=
    lt_of_lt_of_le (by simp only [size_enc_nat]; omega) (hc a)
  refine of_guess (X := (ℕ × Tree) × ℕ × Tree)
    (fun x w => w.2.1 < poly c (codeLength x) ∧ (x, w.1) ∈ Run ∧ (.node x w.1.2, w.2) ∈ Run')
    (fun x w => w.1.1 * poly c (codeLength x) + w.2.1) (fun w => w.2.2)
    (fun a => ((count a, enc (f a)), count' ⟨a, f a⟩, enc (g a (f a))))
    (.guard (by ptime) (.and (inNP.pull _ (PTime.self.fst.pair PTime.self.snd.fst))
      (inNP'.pull _ ((PTree.self.fst.node PTree.self.snd.fst.snd).node PTree.self.snd.snd))))
    (by ptime) ((few.pair small).pair (few'.pair (g := fun a => g a (f a)) (small'.pull_of_size _ short)))
    (fun a => ⟨digit a, run a, run' ⟨a, f a⟩⟩) ?_
  rintro a ⟨⟨N, y⟩, N', z⟩ ⟨lt, first, second⟩ le
  dsimp only at lt le ⊢
  obtain ⟨rfl, rfl⟩ := sound a N y first <| Nat.le_of_lt_succ <|
    Nat.lt_of_mul_lt_mul_right (a := poly c (codeLength (e a))) (by rw [Nat.succ_mul]; omega)
  simpa using sound' ⟨a, f a⟩ N' z second (by omega)

/-- The result is processed without queries. -/
theorem apply (hf : ByCensus O e f) (g : ∀ a, β a → γ a) (hg : PTime (ext e β) fun p => g p.1 p.2 := by polytime) :
    ByCensus O e fun a => g a (f a) := hf.bind g (of_ptime hg)

/-- One query, about the negation. -/
theorem ask_not {p : α → Prop} [∀ a, Decidable (p a)] (h : PIn e (fun a => ¬p a) (NPWith O)) :
    ByCensus O e fun a => decide (p a) := ((ask h).apply fun _ b => !b).congr (by simp)

theorem pair {g : ∀ a, γ a} (hf : ByCensus O e f) (hg : ByCensus O e g) : ByCensus O e fun a => (f a, g a) :=
  hf.bind (fun a x => (x, g a)) ((hg.pull _ (ptree_ext (ι := β))).apply fun p y => (p.2, y))

/-- If no run can beat its counterpart in `best`, then the only way to reach the total count is to equal them all. -/
private theorem eq_of_sum_le {Run : Set (Tree × ℕ × Tree)} {best runs : List (Tree × ℕ × Tree)}
    (sound : ∀ b ∈ best, ∀ r ∈ Run, r.1 = b.1 → b.2.1 ≤ r.2.1 → r = b)
    (inputs : runs.map (·.1) = best.map (·.1)) (valid : ∀ r ∈ runs, r ∈ Run)
    (le : (best.map (·.2.1)).sum ≤ (runs.map (·.2.1)).sum) : runs = best := by
  induction best generalizing runs with
  | nil => simpa using inputs
  | cons b best ih =>
    obtain ⟨r, runs, rfl, same, rest⟩ := List.map_eq_cons_iff.1 inputs
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at sound valid le
    have head := sound.1 r valid.1 same
    have tail := ih sound.2 rest valid.2
    grind

/-- Polynomially many computations side by side. -/
theorem map {g : ∀ a, β a → γ a} {l : ∀ a, List (β a)} (hl : PTime e l)
    (hg : ByCensus O (ext e β) fun p => g p.1 p.2) : ByCensus O e fun a => (l a).map (g a) := by
  obtain ⟨Run, count, inNP, few, small, run, sound⟩ := hg
  have : PTime (ext e β) fun p => ext e β ⟨p.1, p.2⟩ := PTree.self
  obtain ⟨inputs, fast, eq⟩ := PTime.exists_on_trees (PTime.map (f := fun a b => ext e β ⟨a, b⟩) hl this) []
  obtain ⟨k, hk, le⟩ := PBound.uniform (m := fun a b => (enc (ext e β ⟨a, b⟩, count ⟨a, b⟩, enc (g a b))).size)
    (this.size.pair (few.pair small)) hl.size
  refine of_guess (X := List (Tree × ℕ × Tree)) (fun x runs => runs.map (·.1) = inputs x ∧ ∀ r ∈ runs, r ∈ Run)
    (fun _ runs => (runs.map (·.2.1)).sum) (fun runs => enc (runs.map (·.2.2)))
    (fun a => (l a).map fun b => (ext e β ⟨a, b⟩, count ⟨a, b⟩, enc (g a b)))
    (.guard (.eq (by ptime) (fast.pull _ PTime.self.fst)) (.ballList PTime.self.snd (inNP.pull _ PTime.var)))
    (by ptime) (PBound.of_le (n := fun a => (l a).length * (k a + 1) + 1) (by ptime) fun a => ?_)
    (fun a => ⟨by simp [eq, Function.comp_def], List.forall_mem_map.2 fun b _ => run ⟨a, b⟩⟩) ?_
  · exact (size_enc_list_le (List.forall_mem_map.2 fun b hb => le a b (size_enc_le_of_mem hb))).trans (by simp)
  rintro a runs ⟨same, valid⟩ le
  obtain rfl := eq_of_sum_le (List.forall_mem_map.2 fun b _ => by
    rintro ⟨_, N, y⟩ hr ⟨⟩ le
    simpa [ext] using sound ⟨a, b⟩ N y hr le) (by simp [same, eq, Function.comp_def]) valid le
  exact ⟨rfl, by simp [enc, Function.comp_def]⟩

theorem table [∀ a, Finite (β a)] {g : ∀ a, β a → γ a} (hβ : Listed e β)
    (hg : ByCensus O (ext e β) fun p => g p.1 p.2) : ByCensus O e g :=
  map (g := fun a b => (⟨b, g a b⟩ : Σ _, γ a)) hβ (hg.apply fun p y => (⟨p.2, y⟩ : Σ _, γ p.1))

theorem filter {r : ∀ a, β a → Prop} [∀ a, DecidablePred (r a)] {s : ∀ a, Finset (β a)} (hs : PTime e s)
    (hr : ByCensus O (ext e β) fun p => decide (r p.1 p.2)) : ByCensus O e fun a => (s a).filter (r a) := by
  classical
  have answers := map (g := fun a b => (b, decide (r a b))) hs.sorted (hr.apply fun p y => (p.2, y))
  exact (answers.apply fun a l => (s a).filter fun b => (b, true) ∈ l).congr fun a => by ext; simp

end ByCensus

end MALowerBound
