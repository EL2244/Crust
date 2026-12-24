import PolynomialFactoring.Algorithm.State

/-!
# The procedure and its running time

In each round: if the points are no longer one class, return a split. Otherwise, if counting or a permutation splits a
class, split it. Otherwise there is a subproblem; solve it by a recursive call and split a class by the answer.

Every round adds a class. A call is made only while every class meets every fiber, and so fewer than `d ^ (2 w + 1)`
times, however many fibers there are. The degrees `d` fall so fast that the product of these numbers is `n ^ O(w)`.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Classical

namespace State

section Cost

variable {K : Type} [Field K] {q : ℕ} {b : Bounds K} (s : State q b)

/-- A bound on the number of rounds of one recursive call, with all the calls below it. -/
def callCost : ℕ := (b.N + 1) * (s.degree ^ q) ^ (2 * b.w + 2)

/-- A bound on the number of rounds that remain: those of this call, and those of the calls that it can still make. -/
def cost : ℕ := (b.N - s.classes) + (s.degree ^ (2 * b.w + 1) - s.classes) * s.callCost

/-- The bound `callCost` reproduces itself, one level up. -/
theorem cost_le : s.cost ≤ (b.N + 1) * (s.degree ^ (q + 1)) ^ (2 * b.w + 2) := by
  have pos := Nat.zero_lt_of_lt s.two_le
  have own : b.N + 1 ≤ s.degree ^ (2 * b.w + 1) * s.callCost :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos pos))).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))
  have calls := Nat.mul_le_mul_right s.callCost (Nat.sub_le (s.degree ^ (2 * b.w + 1)) s.classes)
  calc s.cost ≤ 2 * (s.degree ^ (2 * b.w + 1) * s.callCost) := by unfold cost; omega
    _ ≤ s.degree * (s.degree ^ (2 * b.w + 1) * s.callCost) := Nat.mul_le_mul_right _ s.two_le
    _ = _ := by rw [callCost, pow_succ _ q, mul_pow, pow_succ s.degree (2 * b.w + 1)]; ac_rfl

theorem cost_le_cube : s.cost ≤ (b.N + 1) * b.N ^ 2 := by
  have size := (Nat.le_mul_of_pos_left _ (card_pos.2 s.nonempty)).trans s.size_le
  rw [sq]
  exact s.cost_le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul size ((Nat.le_self_pow (by omega) _).trans size)))

theorem cost_call_le {G : Family K} {name : List K → K} (h : G.IsSubproblem s.nextDegree s.tuples s.color name)
    (nonempty : G.points.Nonempty) : (s.call h nonempty).cost ≤ s.callCost :=
  (cost_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (s.le_nextDegree.1 le_rfl) _))

variable {s} in
theorem Refines.family_eq {t : State q b} (h : t.Refines s) : t.family = s.family := by
  obtain ⟨P, k, -, rfl⟩ := h
  rfl

variable {s} in
/-- A new class pays for a round, and while there are few classes it pays for a recursive call too. -/
theorem Refines.cost_lt {t : State q b} (h : t.Refines s) :
    t.cost < s.cost ∧ (s.classes < s.degree ^ (2 * b.w + 1) → s.callCost + t.cost < s.cost) := by
  obtain ⟨P, k, cuts, rfl⟩ := h
  have classes : (s.cut P k).classes = s.classes + 1 := ite_eq_left cuts
  have le := (s.cut P k).classes_le.trans (s.cut P k).tuples_le
  have eq : (s.cut P k).cost = (b.N - (s.classes + 1)) + (s.degree ^ (2 * b.w + 1) - (s.classes + 1)) * s.callCost := by
    rw [cost, classes]; rfl
  rw [eq, cost]
  generalize s.degree ^ (2 * b.w + 1) = A
  refine ⟨?_, fun few => ?_⟩
  · have := Nat.mul_le_mul_right s.callCost (show A - (s.classes + 1) ≤ A - s.classes by omega)
    omega
  · rw [show A - s.classes = A - (s.classes + 1) + 1 by omega, Nat.succ_mul]
    omega

/-- Neither counting nor a permutation splits a class. -/
structure Stable : Prop where
  coherent : s.family.Coherent (2 * b.w) s.color
  noMatching : ∀ l k, ¬s.family.IsMatching (2 * b.w) s.color l k

/-- Whenever a recursive call is made, there are few classes. -/
theorem classes_lt (stable : s.Stable) (one : s.family.OneClass s.color) : s.classes < s.degree ^ (2 * b.w + 1) := by
  obtain ⟨x, hx⟩ := s.nonempty
  have := (stable.coherent.card_classes_le one hx).trans_lt (card_wordsUpTo_lt s.two_le (s.hasDegree x hx).2)
  rwa [s.colors, card_range] at this

/-- A small index is within the degree of a recursive call. -/
theorem le_nextDegree_of_le_rpow {η : ℝ} (hq : 1 ≤ η * (q + 1)) {i m : ℕ} (pos : 1 ≤ m) (le : m ≤ s.degree)
    (h : i ≤ (m : ℝ) ^ (1 - η)) : i ≤ s.nextDegree := by
  have one : (1 : ℝ) ≤ m := by exact_mod_cast pos
  have : (i : ℝ) ^ (q + 1) ≤ (m : ℝ) ^ q := (pow_le_pow_left₀ (Nat.cast_nonneg i) h _).trans <| by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    exact Real.rpow_le_rpow_of_exponent_le one (by push_cast; linarith)
  exact s.le_nextDegree.2 (le_trans (by exact_mod_cast this) (Nat.pow_le_pow_left le q))

end Cost

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {q : ℕ} {b : ∀ a, Bounds (K a)}
  {s : ∀ a, State q (b a)} {η : ℝ}

/-- **The first two rules.** The machine cuts a class in two, or else sees that the state is stable. -/
theorem exists_refinement (hs : PTime e s) (h : Implicit e s) (hyp : HasNonresidues e K) :
    ∃ (fails : α → Prop) (refined : ∀ a, State q (b a)), PDec e fails ∧ PTime e refined ∧
      (∀ a, fails a → (s a).Stable) ∧ ∀ a, ¬fails a → (refined a).Refines (s a) :=
  let ⟨_, hP, stable⟩ := h.both h.counting_rule (h.permutation_rule hyp)
  let ⟨refined, time, refines⟩ := exists_cut hs h hP
  ⟨_, refined, h.decide_determines hP, time, fun a whole => ⟨(stable a whole).1, (stable a whole).2⟩, refines⟩

/-- **The third rule.** In a stable state whose points are one class, the machine sets up a cheap recursive call, and
cuts a class in two by whatever split that call returns. -/
theorem exists_call (hs : PTime e s) (h : Implicit e s) (hq : 1 ≤ η * (q + 1))
    (enough : ∀ a, ∀ m ≤ (b a).n, WidthSuffices η (b a).w m) :
    ∃ (call : ∀ a, State q (b a)) (resume : ∀ a, (K a)[X] → State q (b a)),
      PTime e call ∧ (PTime (ext e fun a => (K a)[X]) fun p => resume p.1 p.2) ∧
      ∀ a, (s a).Stable → (s a).family.OneClass (s a).color →
        (call a).cost ≤ (s a).callCost ∧ ∀ g, Separates g (call a).family.points → (resume a g).Refines (s a) := by
  have degree : PTime e fun a => (s a).nextDegree := ((ptime_iff.1 hs).fst.powConst q).nthRoot (q + 1)
  obtain ⟨G, name, names, points, base, valid, found⟩ := h.recursion_rule degree fun a x hx =>
    have ⟨two, le⟩ := (s a).hasDegree x hx
    ⟨two, enough _ _ (le.trans (s a).degree_le), fun _ => (s a).le_nextDegree_of_le_rpow hq (Nat.le_of_succ_le two) le⟩
  have nonempty : PDec e fun a => 0 < #(G a).points :=
    .ltNat (.const 0) ((PTime.natDegree points).congr fun _ => (natDegree_vanishing _).symm)
  have h' := h.pull (e' := ext e fun a => (K a)[X]) Sigma.fst ptree_ext
  obtain ⟨resume, resume_time, refines⟩ :=
    exists_cut hs.weaken h' (((names.pull Sigma.fst ptree_ext).eval PTime.var).eq h'.color.set.zero)
  refine ⟨fun a => if pos : 0 < #(G a).points then (s a).call (valid a) (card_pos.1 pos) else s a,
    fun a g => resume ⟨a, g⟩,
    .dite nonempty (ptime_start (h.family.field.pull _ ptree_sub) degree.restrict points.restrict base.restrict)
      hs.restrict, resume_time, fun a stable one => ?_⟩
  have found := found a ⟨stable.coherent, stable.noMatching, one⟩
  simp only [dite_eq_left (card_pos.2 found)]
  exact ⟨(s a).cost_call_le (valid a) found, fun g splits => refines ⟨a, g⟩ ((valid a).splits splits)⟩

/-- **From any state, the procedure splits the points in time polynomial in `N`.** -/
theorem exists_split (hK : Effective e K) (hyp : HasNonresidues e K) (hw : PTime e fun a => (b a).w)
    (hN : PTime e fun a => (b a).N) (hq : 1 ≤ η * (q + 1)) (enough : ∀ a, ∀ m ≤ (b a).n, WidthSuffices η (b a).w m)
    (hs : PTime e s) : ∃ g : ∀ a, (K a)[X], PTime e g ∧ ∀ a, Separates (g a) (s a).family.points := by
  -- The parts of a round, for an arbitrary state `p.2` that the machine is given.
  have given : PTime (ext e fun a => State q (b a)) fun p => p.2 := PTime.var
  have h := implicit (hK.pull Sigma.fst ptree_ext) hw.weaken hN.weaken given
  obtain ⟨answer, answer_time, answers⟩ := h.read_off
  obtain ⟨fails, refined, fails_time, refined_time, stable, refines⟩ :=
    exists_refinement given h (hyp.pull Sigma.fst ptree_ext)
  obtain ⟨call, resume, call_time, resume_time, recurses⟩ := exists_call given h hq fun p => enough p.1
  let procedure (a : α) : Procedure (State q (b a)) (K a)[X] :=
    { done t := Separates (answer ⟨a, t⟩) t.family.points
      answer t := answer ⟨a, t⟩
      calls t := fails ⟨a, t⟩
      next t := if fails ⟨a, t⟩ then call ⟨a, t⟩ else refined ⟨a, t⟩
      resume t := resume ⟨a, t⟩ }
  have correct (a : α) : (procedure a).Correct (fun t g => Separates g t.family.points) cost := by
    refine ⟨fun _ done => done, fun t _ applies => ?_, fun t unsolved calls => ?_⟩
    · rw [show (procedure a).next t = refined ⟨a, t⟩ from ite_eq_right applies]
      have step : (refined ⟨a, t⟩).Refines t := refines ⟨a, t⟩ applies
      exact ⟨step.cost_lt.1, fun _ solves => step.family_eq ▸ solves⟩
    · rw [show (procedure a).next t = call ⟨a, t⟩ from ite_eq_left calls]
      have one := by_contra fun several => unsolved (answers ⟨a, t⟩ several)
      obtain ⟨cheap, step⟩ := recurses ⟨a, t⟩ (stable _ calls) one
      have paid (g) (splits : Separates g (call ⟨a, t⟩).family.points) :=
        (Nat.add_le_add_right cheap _).trans_lt ((step g splits).cost_lt.2 (t.classes_lt (stable ⟨a, t⟩ calls) one))
      obtain ⟨g, splits⟩ := (call ⟨a, t⟩).exists_separates
      exact ⟨(Nat.le_add_right ..).trans_lt (paid g splits), fun g splits =>
        ⟨paid g splits, fun _ solves => Refines.family_eq (s := t) (step g splits) ▸ solves⟩⟩
  exact Procedure.exists_ptime procedure correct (bounded hK hN)
    (PDec.separates h.family.field answer_time h.family.polynomial) answer_time fails_time
    (.ite fails_time call_time refined_time) resume_time hs
    ((hN.succ.pbound.mul (hN.pbound.pow 2)).of_le fun a => (s a).cost_le_cube)

end State

end PolynomialFactoring
