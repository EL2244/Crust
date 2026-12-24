import Shared.Complexity.PolyTime.Circuit.GateGraphOps
import Shared.Complexity.PolyTime.Machine.Gates

/-! Treats size-bounded circuits written in polynomial time: they are evaluated in polynomial time, and
polynomial-time maps have such circuits of polynomial size. Also covers relabelling, iteration, sums and
affine maps. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {W X Y Z ι : α → Type} [∀ a, Bits (W a)]
  [∀ a, Coded (Idx (W a))] [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]
  [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))] [∀ a, Coded (ι a)] {s t : α → ℕ}

/-- There is a computed list of at most `s a` gates that evaluates `f a`. -/
def UCirc (e : α → Tree) (f : ∀ a, X a → Y a) (s : α → ℕ) : Prop :=
  ∃ (g : α → ℕ) (C : ∀ a, Gates (Idx (X a)) (Idx (Y a)) (g a)), UGates e C ∧
    ∀ a, g a ≤ s a ∧ ∀ x, (C a).run (bits x) = bits (f a x)

variable {f : ∀ a, X a → Y a}

theorem UCirc.hasCirc (h : UCirc e f s) (a : α) : HasCirc (f a) (s a) :=
  let ⟨_, C, _, hC⟩ := h
  (hasCirc_iff_gates.2 ⟨C a, (hC a).2⟩).mono (hC a).1
theorem UCirc.mono (h : UCirc e f s) (le : ∀ a, s a ≤ t a) : UCirc e f t :=
  let ⟨g, C, written, hC⟩ := h
  ⟨g, C, written, fun a => ⟨(hC a).1.trans (le a), (hC a).2⟩⟩
theorem UCirc.congr {g : ∀ a, X a → Y a} (h : UCirc e f s) (eq : ∀ a x, g a x = f a x) : UCirc e g s :=
  (funext₂ eq : g = f) ▸ h
theorem UCirc.pull (h : UCirc e f s) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UCirc e' (fun a => f (φ a)) fun a => s (φ a) :=
  let ⟨g, C, written, hC⟩ := h
  ⟨fun a => g (φ a), fun a => C (φ a), written.pull φ hφ, fun a => hC (φ a)⟩
section Time
variable [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
/-- A circuit written in polynomial time is evaluated in polynomial time. -/
theorem UCirc.ptime (h : UCirc e f s) (hX : PSpace e X) (hY : PSpace e Y) :
    PTime (ext e X) fun p => f p.1 p.2 := by
  obtain ⟨g, C, written, hC⟩ := h
  have input : PTime (ext e X) fun p => bits p.2 := .bits (hX.read.pull _ ptree_ext) (hX.idx.pull _ ptree_ext) .var
  have output := (written.run hY.idx).substAlong (f := fun a => (C a).run) _ ptree_ext input
  exact (hY.pull _ ptree_ext).of_bits (output.unlam.congr fun p => (congrFun ((hC _).2 _) p.2).symm)
/-- A map computed in polynomial time has a circuit of polynomial size that is written in polynomial time. -/
theorem PTime.uCirc (h : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X) (hY : PSpace e Y) :
    ∃ s, PBound e s ∧ UCirc e f s := by
  have base : PTree (fun p : Σ a, X a => .node (e p.1) (enc (Complexity.bits p.2))) fun p => e p.1 := PTree.self.fst
  obtain ⟨s, C, hC, run⟩ := exists_uGates_on (val := fun _ => Complexity.bits) (f := fun a x => Complexity.bits (f a x))
    (.bits (hY.read.pull _ base) (hY.idx.pull _ base) (h.pull (fun p => p) (base.node hX.write))) hX.idx hY.idx
  exact ⟨s, hC.size.pbound, s, C, hC, fun a => ⟨le_rfl, run a⟩⟩
end Time

/-! ## Gate graphs -/

/-- It suffices to give the gates as a listed type together with a computed rank. -/
theorem UCirc.of_graph {G : α → Type} [∀ a, Coded (G a)] [∀ a, Fintype (G a)]
    {N : ∀ a, GateGraph (Idx (X a)) (Idx (Y a)) (G a) Bool} (hN : UGateGraph e N) {rk : ∀ a, G a → ℕ}
    (hrk : PTime (ext e G) fun p => rk p.1 p.2) {F : ∀ a, (Idx (X a) → F2) → Idx (Y a) → F2}
    (hF : ∀ a, (N a).Computes (rk a) (F a)) (card : ∀ a, Fintype.card (G a) ≤ s a)
    (eq : ∀ a x, F a (bits x) = bits (f a x)) : UCirc e f s :=
  let ⟨_, hφ, hφ', mono⟩ := hN.nodes.exists_equivFin_rank hrk
  ⟨_, _, hN.number hφ hφ', fun a => ⟨card a, fun x => by rw [(hF a).run_number (mono a), eq]⟩⟩

/-- Renaming of the inputs and the outputs. -/
theorem UGates.relabel {κ ι' κ' : α → Type} [∀ a, Coded (κ a)] [∀ a, Coded (ι' a)] [∀ a, Coded (κ' a)]
    {C : ∀ a, Gates (ι a) (κ a) (s a)} (h : UGates e C) {φ : ∀ a, ι a → ι' a} {ψ : ∀ a, κ' a → κ a}
    (hφ : PTime (ext e ι) fun p => φ p.1 p.2) (hψ : PTime (ext e κ') fun p => ψ p.1 p.2) :
    UGates e fun a => (C a).rename (φ a) (ψ a) :=
  let ⟨size, op, left, right, out⟩ := h.rename hφ
  ⟨size, op, left, right, .substAlong (f := fun a => ((C a).rename (φ a) id).out) out _ ptree_ext hψ⟩

/-- Every bit of `g` occurs among the bits of `f`. -/
theorem UCirc.reindex {g : ∀ a, X a → Z a} (h : UCirc e f s) {σ : ∀ a, Idx (Z a) → Idx (Y a)}
    (hσ : PTime (ext e fun a => Idx (Z a)) fun p => σ p.1 p.2) (eq : ∀ a x j, bit j (g a x) = bit (σ a j) (f a x)) :
    UCirc e g s := by
  obtain ⟨n, C, written, hC⟩ := h
  refine ⟨n, _, written.relabel (φ := fun _ i => i) .var hσ, fun a => ⟨(hC a).1, fun x => ?_⟩⟩
  rw [Gates.run_rename]
  exact funext fun j => (congrFun ((hC a).2 x) (σ a j)).trans (eq a x j).symm

/-- The second circuit takes its input from bits of the input and of the output of the first circuit. -/
theorem UCirc.append {g : ∀ a, W a → Z a} {u : ∀ a, X a → W a} (hf : UCirc e f s) (hg : UCirc e g t)
    {σ : ∀ a, Idx (W a) → Idx (X a × Y a)} (hσ : PTime (ext e fun a => Idx (W a)) fun p => σ p.1 p.2)
    (eq : ∀ a x i, bit i (u a x) = bit (σ a i) (x, f a x)) :
    UCirc e (fun a x => (f a x, g a (u a x))) fun a => s a + t a := by
  obtain ⟨m, C, hC, run⟩ := hf
  obtain ⟨n, D, hD, run'⟩ := hg
  have size := hC.size
  refine .of_graph (hC.toGraph.append hD.toGraph hσ) (by ptime)
    (fun a => (C a).computes_toGraph.append (D a).computes_toGraph (σ a) Fin.is_lt) (fun a => ?_) fun a x => ?_
  · simpa using Nat.add_le_add (run a).1 (run' a).1
  · have feed : (fun i => (σ a i).elim (bits x) (bits (f a x))) = bits (u a x) := funext fun i => by
      refine .trans ?_ (eq a x i).symm
      cases σ a i <;> rfl
    rw [(run a).2, feed, (run' a).2]
    exact funext fun j => by cases j <;> rfl

/-! ## Composing circuits and forming tuples -/

theorem UProj.uCirc (h : UProj e f) : UCirc e f s := by
  obtain ⟨w, hw, eq⟩ := h
  refine ⟨fun _ => 0, fun a => ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun j => (w a j).elim .inl fun c => .inr (.inl c)⟩,
    ⟨.const 0, .elim0 (i := (·.2)), .elim0 (i := (·.2)), .elim0 (i := (·.2)),
      hw.sumElim PTime.var.inl PTime.var.inl.inr⟩,
    fun a => ⟨Nat.zero_le _, fun x => funext fun j => .trans ?_ (eq a x j).symm⟩⟩
  simp only [Gates.run_apply]
  cases w a j <;> rfl
theorem UCirc.snd {f : ∀ a, X a → Y a × Z a} (h : UCirc e f s) : UCirc e (fun a x => (f a x).2) s :=
  h.reindex (σ := fun _ => .inr) PTime.var.inr fun _ _ _ => rfl
theorem uCirc_bits : UCirc e (fun a x => bits (f a x)) s ↔ UCirc e f s :=
  ⟨fun h => h.reindex (σ := fun _ j => ⟨j, ()⟩) (PTime.var.sigmaMk (δ := fun _ _ => Idx F2) (.const ()))
    fun _ _ _ => rfl, fun h => h.reindex (σ := fun _ => Sigma.fst) PTime.var.sigmaFst fun _ _ _ => rfl⟩
theorem UCirc.comp {g : ∀ a, Y a → Z a} (hg : UCirc e g s) (hf : UCirc e f t) :
    UCirc e (fun a x => g a (f a x)) fun a => s a + t a :=
  (hf.append hg (σ := fun _ => .inr) PTime.var.inr fun _ _ _ => rfl).snd.mono fun _ => (Nat.add_comm ..).le
theorem UCirc.comp_proj {g : ∀ a, Y a → Z a} (hg : UCirc e g s) (hf : UProj e f) :
    UCirc e (fun a x => g a (f a x)) s := hg.comp (hf.uCirc (s := fun _ => 0))
theorem UProj.comp_circ {g : ∀ a, Y a → Z a} (hg : UProj e g) (hf : UCirc e f s) :
    UCirc e (fun a x => g a (f a x)) s := ((hg.uCirc (s := fun _ => 0)).comp hf).mono fun _ => (Nat.zero_add _).le
theorem UCirc.prodMk {g : ∀ a, X a → Z a} (hf : UCirc e f s) (hg : UCirc e g t) :
    UCirc e (fun a x => (f a x, g a x)) fun a => s a + t a :=
  hf.append hg (u := fun _ x => x) (σ := fun _ => .inl) PTime.var.inl fun _ _ _ => rfl
/-- The value of `f` is computed a single time and then used together with the input. -/
theorem UCirc.share {g : ∀ a, X a × Y a → Z a} (hf : UCirc e f s) (hg : UCirc e g t) :
    UCirc e (fun a x => g a (x, f a x)) fun a => s a + t a :=
  (hf.append hg (σ := fun _ i => i) .var fun _ _ _ => rfl).snd
/-- Applying a function of two arguments to two computed values. -/
theorem UCirc.comp₂ {u : α → ℕ} {φ : ∀ a, Y a → Z a → W a} {g : ∀ a, X a → Z a}
    (h : UCirc e (fun a (p : Y a × Z a) => φ a p.1 p.2) u) (hf : UCirc e f s) (hg : UCirc e g t) :
    UCirc e (fun a x => φ a (f a x) (g a x)) fun a => s a + t a + u a :=
  (h.comp (hf.prodMk hg)).mono fun _ => (Nat.add_comm ..).le

section Pi
variable {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (Idx (δ a i))]
theorem UCirc.pi [∀ a, Fintype (ι a)] {f : ∀ a, X a → ∀ i, δ a i} {s : ∀ a, ι a → ℕ} (hι : Listed e ι)
    (h : UCirc (ext e ι) (fun p x => f p.1 x p.2) fun p => s p.1 p.2) : UCirc e f fun a => ∑ i, s a i := by
  obtain ⟨n, C, hC, run⟩ := h
  refine .of_graph (UGateGraph.sigma (N := fun a i => (C ⟨a, i⟩).toGraph) hι hC.toGraph)
    (by exact PTree.self.snd.snd) (fun a => .sigma fun i => (C ⟨a, i⟩).computes_toGraph) (fun a => ?_)
    fun a x => funext fun j => congrFun ((run ⟨a, j.1⟩).2 x) j.2
  simpa using Finset.sum_le_sum fun i _ => (run ⟨a, i⟩).1
theorem UCirc.pi_const [∀ a, Fintype (ι a)] {f : ∀ a, X a → ∀ i, δ a i} (hι : Listed e ι)
    (h : UCirc (ext e ι) (fun p x => f p.1 x p.2) fun p => s p.1) :
    UCirc e f fun a => Fintype.card (ι a) * s a := (UCirc.pi (s := fun a _ => s a) hι h).mono (by simp)
end Pi

theorem UCirc.of_bits (hY : Listed e fun a => Idx (Y a))
    (h : UCirc (ext e fun a => Idx (Y a)) (fun p x => Bits.bit p.2 (f p.1 x)) fun p => s p.1) :
    UCirc e f fun a => len (Y a) * s a :=
  (uCirc_bits.1 (UCirc.pi_const hY h)).mono fun _ => by rw [card_idx]

/-- A circuit that is present only when a condition on the parameters holds. -/
private theorem UCirc.guarded {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → X a → Y a} (hc : PDec e c)
    (hf : UCirc (sub e c) (fun p => f p.1 p.2) fun p => s p.1) :
    UCirc e (fun a x (u : {_u : Unit // c a}) => f a u.2 x) fun a => if c a then s a else 0 :=
  (UCirc.pi_const (.subtype (.const Unit) hc.weaken)
    (hf.pull (fun p : Σ a, {_u : Unit // c a} => ⟨p.1, p.2.2⟩) ptree_ext)).mono fun a => by
      by_cases h : c a <;> simp [h]
/-- A choice between two circuits, made by a condition on the parameters. -/
theorem UCirc.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → X a → Y a} {g : ∀ a, ¬c a → X a → Y a}
    (hc : PDec e c) (hf : UCirc (sub e c) (fun p => f p.1 p.2) fun p => s p.1)
    (hg : UCirc (sub e fun a => ¬c a) (fun p => g p.1 p.2) fun p => s p.1) :
    UCirc e (fun a x => if h : c a then f a h x else g a h x) s := by
  have select : UProj e fun a (p : ({_u : Unit // c a} → Y a) × ({_u : Unit // ¬c a} → Y a)) =>
      if h : c a then p.1 ⟨(), h⟩ else p.2 ⟨(), h⟩ := by
    ptime <;> exact PTree.const .nil
  exact (select.comp_circ ((hf.guarded hc).prodMk (hg.guarded hc.not))).mono fun a => by split_ifs <;> simp
theorem UCirc.pdecIte {c : α → Prop} [∀ a, Decidable (c a)] {g : ∀ a, X a → Y a} (hc : PDec e c) (hf : UCirc e f s)
    (hg : UCirc e g s) : UCirc e (fun a x => if c a then f a x else g a x) s :=
  .dite hc (hf.pull _ ptree_sub) (hg.pull _ ptree_sub)

/-! ## Gates -/

theorem UCirc.op {op : α → F2 → F2 → F2} (hop : PTime e op) {f g : ∀ a, X a → F2} (hf : UCirc e f s)
    (hg : UCirc e g t) : UCirc e (fun a x => op a (f a x) (g a x)) fun a => s a + t a + 1 := by
  refine .comp₂ (u := fun _ => 1) ⟨fun _ => 1,
    fun a => ⟨fun _ => op a, fun _ => .inl (.inl ()), fun _ => .inl (.inr ()), fun _ => .inr (.inr 0)⟩,
    ⟨.const 1, hop.weaken, .const _, .const _, .const _⟩, fun a => ⟨le_rfl, fun x => funext fun _ => ?_⟩⟩ hf hg
  exact Gates.value_eq ..
/-- A binary operation applied to two projections takes a single gate. -/
theorem UProj.op {op : α → F2 → F2 → F2} (hop : PTime e op) {f g : ∀ a, X a → F2} (hf : UProj e f) (hg : UProj e g) :
    UCirc e (fun a x => op a (f a x) (g a x)) fun _ => 1 :=
  (hf.uCirc (s := fun _ => 0)).op hop (hg.uCirc (s := fun _ => 0))
theorem UCirc.mul {f g : ∀ a, X a → F2} (hf : UCirc e f s) (hg : UCirc e g t) :
    UCirc e (fun a x => f a x * g a x) fun a => s a + t a + 1 := hf.op (.const (· * ·)) hg
/-! ## Rules for loops -/

/-- A state that is updated in `n` successive steps. -/
theorem UCirc.iterate {n : α → ℕ} (hn : PTime e n) (hY : Listed e fun a => Idx (Y a)) {st : ∀ a, ℕ → X a → Y a}
    {step : ∀ a, Fin (n a) → X a × Y a → Y a} (start : UCirc e (fun a => st a 0) t)
    (hstep : UCirc (ext e fun a => Fin (n a)) (fun p => step p.1 p.2) fun p => s p.1)
    (eq : ∀ a (i : Fin (n a)) x, st a (i + 1) x = step a i (x, st a i x)) :
    UCirc e (fun a => st a (n a)) fun a => t a + n a * s a := by
  obtain ⟨m, C, hC, run⟩ := hstep
  -- the state reached after some steps from any start, both as an element and as a bit string
  let val (a) (i : ℕ) (p : X a × Y a) : Y a :=
    i.rec p.2 fun i y => if h : i < n a then step a ⟨i, h⟩ (p.1, y) else y
  let str (a) (i : ℕ) (z : Idx (X a) ⊕ Idx (Y a) → F2) : Idx (Y a) → F2 := i.rec (fun j => z (.inr j)) fun i y =>
    if h : i < n a then (C ⟨a, ⟨i, h⟩⟩).run (Sum.elim (fun v => z (.inl v)) y) else y
  have same (a i p) : str a i (bits p) = bits (val a i p) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [str, val] at ih ⊢
      split_ifs with h
      · rw [ih, ← (run ⟨a, ⟨i, h⟩⟩).2]
        exact congrArg _ (funext fun j => by cases j <;> rfl)
      · exact ih
  have follows (a x i) (hi : i ≤ n a) : st a i x = val a i (x, st a 0 x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < n a := hi
      rw [eq a ⟨i, lt⟩, ih lt.le]
      simp only [val, lt, dite_true]
  have size := hC.size
  have steps : UCirc e (fun a => val a (n a)) fun a => n a * s a := by
    refine .of_graph (UGateGraph.chain (N := fun a i => (C ⟨a, i⟩).toGraph) hn hY hC.toGraph) ?_
      (fun a => .chain (b := ∑ i, m ⟨a, i⟩) (st := str a) (fun i => (C ⟨a, i⟩).computes_toGraph)
        (fun i v => v.2.trans_le (Finset.single_le_sum (f := fun i => m ⟨a, i⟩) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (fun _ _ => rfl) fun i _ => dite_eq_left i.2) (fun a => ?_) fun a => same a _
    · ptime
    · simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (run ⟨a, i⟩).1
  exact (start.share steps).congr fun a x => follows a x _ le_rfl
/-- Iteration over a computed list. -/
theorem UCirc.foldl {l : ∀ a, List (ι a)} (hl : PTime e l) (hY : Listed e fun a => Idx (Y a))
    {step : ∀ a, ι a → X a × Y a → Y a} (start : UCirc e f t)
    (hstep : UCirc (ext e ι) (fun p => step p.1 p.2) fun p => s p.1) :
    UCirc e (fun a x => (l a).foldl (fun y i => step a i (x, y)) (f a x)) fun a => t a + (l a).length * s a := by
  have entry : PTime (ext e fun a => Fin (l a).length) fun p => (l p.1)[p.2.1] := by ptime
  refine (UCirc.iterate (st := fun a i x => ((l a).take i).foldl (fun y i => step a i (x, y)) (f a x))
    (step := fun a i => step a (l a)[i.1]) hl.length hY start
    (hstep.pull (fun p : Σ a, Fin (l a).length => ⟨p.1, (l p.1)[p.2.1]⟩) (ptree_ext.node entry))
    fun a i x => ?_).congr fun a x => by rw [List.take_length]
  simp only [List.take_succ_eq_append_getElem i.2, List.foldl_append, List.foldl_cons, List.foldl_nil]
section Linear
variable [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)]
theorem UProj.zero : UProj e fun a (_ : X a) => (0 : Y a) :=
  ⟨fun _ _ => .inr 0, (PTime.const 0).inr, fun _ _ _ => bit_zero _⟩
variable (hY : Listed e fun a => Idx (Y a))
include hY
theorem UCirc.add {g : ∀ a, X a → Y a} (hf : UCirc e f s) (hg : UCirc e g t) :
    UCirc e (fun a x => f a x + g a x) fun a => s a + t a + len (Y a) := by
  refine .comp₂ (φ := fun _ => (· + ·)) ((UCirc.of_bits (s := fun _ => 1) hY ?_).mono fun _ => (Nat.mul_one _).le) hf hg
  simp only [LinearBits.bit_add]
  exact UProj.op (.const (· + ·)) (by ptime) (by ptime)
theorem UCirc.sum {S : ∀ a, Finset (ι a)} (hS : PTime e S) {f : ∀ a, ι a → X a → Y a}
    (h : UCirc (ext e ι) (fun p => f p.1 p.2) fun p => s p.1) :
    UCirc e (fun a x => ∑ i ∈ S a, f a i x) fun a => (S a).card * (s a + len (Y a)) := by
  have term : UCirc (ext e ι) (fun p (q : X p.1 × Y p.1) => q.2 + f p.1 p.2 q.1) fun p => 0 + s p.1 + len (Y p.1) :=
    .add (hY.pull _ ptree_ext) UProj.id.snd.uCirc (h.comp_proj UProj.id.fst)
  refine ((UCirc.foldl (s := fun a => 0 + s a + len (Y a)) (step := fun a i q => q.2 + f a i q.1) hS.sorted hY
    (UProj.zero.uCirc (s := fun _ => 0)) term).congr fun a x => ?_).mono (by simp)
  rw [← sum_map_sorted, List.sum_eq_foldl, List.foldl_map]
theorem UCirc.sum_univ [∀ a, Fintype (ι a)] (hι : Listed e ι) {f : ∀ a, ι a → X a → Y a}
    (h : UCirc (ext e ι) (fun p => f p.1 p.2) fun p => s p.1) :
    UCirc e (fun a x => ∑ i, f a i x) fun a => Fintype.card (ι a) * (s a + len (Y a)) := .sum hY (.univ hι) h
end Linear

theorem UAffine.uCirc (h : UAffine e f) (hY : Listed e fun a => Idx (Y a)) :
    UCirc e f fun a => len (Y a) * (len (X a) + 1) := by
  obtain ⟨c, hc, eq⟩ := h.exists_coeff
  -- each coefficient chooses either a wire or zero
  have term : UProj (ext (ext e fun a => Idx (Y a)) fun p => Option (Idx (X p.1))) fun q (x : X q.1.1) =>
      if c q.1.1 q.1.2 q.2 = 1 then q.2.elim (1 : F2) fun i => Bits.bit i x else 0 :=
    .ite (.eq hc.unlam (.const 1)) (.optionElim .var (.fixed (.const F2) (.const 1)) (UProj.id.bit .var)) .zero
  refine .of_bits (s := fun a => len (X a) + 1) hY (((UCirc.sum_univ (s := fun _ => 0) (.const _) hc.listed
    (f := fun p o x => if c p.1 p.2 o = 1 then o.elim (1 : F2) fun i => Bits.bit i x else 0) term.uCirc).congr
      fun p x => ?_).mono (by simp [card_idx]))
  refine (eq ..).trans (Finset.sum_congr rfl fun o _ => ?_)
  rcases F2.eq_zero_or_one (c p.1 p.2 o) with z | z <;> simp [z]
  rfl

/-- The gate list, with inputs and outputs indexed by numbers. -/
theorem UCirc.exists_gates {m r b : α → ℕ} {f : ∀ a, V (m a) × V (r a) → V (b a)} (h : UCirc e f s) (hm : PTime e m) :
    ∃ (g : α → ℕ) (C : ∀ a, Gates (Fin (m a + r a)) (Fin (b a)) (g a)), UGates e C ∧
      ∀ a, g a ≤ s a ∧ ∀ x ρ, (C a).run (Fin.append x ρ) = f a (x, ρ) := by
  obtain ⟨g, C, hC, run⟩ := h
  let φ (a) : (Σ _ : Fin (m a), Idx F2) ⊕ (Σ _ : Fin (r a), Idx F2) → Fin (m a + r a) :=
    Sum.elim (fun i => i.1.castAdd _) fun j => j.1.natAdd _
  refine ⟨g, _, hC.relabel (φ := φ) (ψ := fun a j => ⟨j, ()⟩) (by unfold φ; ptime)
    (PTime.var.sigmaMk (δ := fun _ _ => Idx F2) (.const ())), fun a => ⟨(run a).1, fun x ρ => ?_⟩⟩
  have input : (fun i => Fin.append x ρ (φ a i)) = bits (x, ρ) := funext fun i => by
    cases i
    exacts [Fin.append_left .., Fin.append_right ..]
  rw [Gates.run_rename]
  exact funext fun j => congrFun ((congrArg _ input).trans ((run a).2 _)) ⟨j, ()⟩

end Complexity
