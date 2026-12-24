import ConstantNoise.Programming.Loops

/-! # The rules that the solvers are built with

From here on there is no machine code. Each rule builds a routine from smaller ones, and says what it computes and what it
costs. The rules come in parallel versions, with and without a state, and with and without randomness. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {σ τ α β γ ι : Type} [Store σ] [Store τ] [Bits α] [Bits β] [Bits γ] {c d e : Cost} {r t u n : ℕ}

/-! ## Routines -/

theorem Routine.comp_proj {f : σ → β → Law (σ × γ)} {g : α → β} (h : Routine f c) (hg : IsProj g) :
    Routine (fun s a => f s (g a)) c := fun lay top start input two low ok => by
  choose source spec using fun j => mem_inputs_iff.1 (hg j)
  have available (j) : Available input top 0 ((source j).elim input ZMod.val) := by
    rcases source j with i | b
    exacts [.inr (.inl ⟨i, rfl⟩), .inl (ZMod.val_lt b)]
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ :=
    h lay top start (fun j => (source j).elim input ZMod.val) two (fun j => (available j).lt two low) ok
  refine ⟨code, used, room, output, sizes, fun j => ?_, trivial,
    fun P text src stack s a m ready wires => run P text src stack s (g a) m ready fun j => ?_⟩
  · rcases high j with h | ⟨i, e⟩ | h
    exacts [.inl h, e ▸ (available i).imp_right (.imp_right fun h => absurd h.1 (Nat.not_le.2 h.2)), .inr (.inr h)]
  · refine Eq.trans ?_ (congrFun (spec j) a)
    dsimp only
    rcases source j with i | b
    exacts [wires i, ready.constants b]

theorem Routine.map_proj {f : σ → α → Law (σ × β)} {g : α × β → γ} (h : Routine f c) (hg : IsProj g) :
    Routine (fun s a => (f s a).map fun y => (y.1, g (a, y.2))) c :=
  (h.bind (.wiring hg)).mono (by simp [Cost.le_iff])

/-- A map that only rearranges the bits of the outputs that occur. -/
theorem Routine.map_bits {f : σ → α → Law (σ × β)} (h : Routine f c) (g : α → β → γ) (source : Idx γ → Idx β)
    (same : ∀ s a, ∀ y ∈ (f s a).support, ∀ j, bit j (g a y.2) = bit (source j) y.2) :
    Routine (fun s a => (f s a).map fun y => (y.1, g a y.2)) c := fun lay top start input two low ok => by
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ := h lay top start input two low ok
  exact ⟨code, used, room, fun j => output (source j), sizes, fun _ => high _, trivial,
    fun P text src stack s a m ready wires => (run P text src stack s a m ready wires).map _
      fun y hy _ _ now => ⟨now.1, fun j => (now.2 _).trans (same s a y hy j).symm⟩⟩

/-- A gate is one instruction. -/
theorem Routine.circuit {f : α → β} (h : HasCirc f t) : Routine (fun (s : σ) a => .pure (s, f a)) ⟨t, t, t, 0⟩ := by
  obtain ⟨n, le, S, gates, outputs⟩ := h
  have all : ∃ (ι : Type) (_ : Finite ι) (g : α → ι → F2),
      Routine (fun (s : σ) a => .pure (s, g a)) ⟨n, n, n, 0⟩ ∧ ∀ w ∈ S, ∃ i, ∀ a, w a = g a i := by
    clear le outputs
    induction gates with
    | start =>
      exact ⟨Idx α ⊕ F2, inferInstance, fun a i => wire i a, .wiring fun j => wire_mem_inputs j.1,
        fun w hw => (mem_inputs_iff.1 hw).imp fun i e a => (congrFun e a).symm⟩
    | gate op _ ha hb ih =>
      obtain ⟨ι, _, g, routine, has⟩ := ih
      obtain ⟨i, hi⟩ := has _ ha
      obtain ⟨j, hj⟩ := has _ hb
      have last := ((Routine.gate (σ := σ) op).comp_proj (g := fun p : α × (ι → F2) => (p.2 i, p.2 j))
        (by fun_prop)).map_proj (IsProj.sumElim (IsProj.id (α := (α × (ι → F2)) × Str 1)).fst.snd IsProj.id.snd)
      refine ⟨ι ⊕ Fin 1, inferInstance, fun a => Sum.elim (g a) fun _ => op (g a i) (g a j), routine.bind last, ?_⟩
      rintro w (rfl | hw)
      · exact ⟨.inr 0, fun a => congrArg₂ op (hi a) (hj a)⟩
      · exact (has w hw).elim fun i h => ⟨.inl i, h⟩
  obtain ⟨ι, _, g, routine, has⟩ := all
  choose source spec using fun j => has _ (outputs j)
  exact (Routine.reinterpret (g := fun s a => (s, f a)) routine (fun j => ⟨source j, ()⟩) fun _ a j => spec j a).mono
    ⟨le, le, le, le_rfl⟩

theorem Routine.ite {p : α → Prop} [DecidablePred p] {test : α → F2} {f g : σ → α → Law (σ × β)} (hf : Routine f c)
    (hg : Routine g d) (wiring : IsProj test) (iff : ∀ a, p a ↔ test a = 1) :
    Routine (fun s a => if p a then f s a else g s a)
      ⟨max c.time d.time + len β + 2, c.length + d.length + 2 * len β + 2, max c.wires d.wires + len β,
        max c.room d.room⟩ := by
  have both := (RoutineOn.pack (hf.comp_proj (IsProj.id (α := α × F2)).fst) (someOrder β)).branch (Sum.inr ())
    (RoutineOn.pack (hg.comp_proj (IsProj.id (α := α × F2)).fst) (someOrder β))
  refine ((both.routine.comp_proj (IsProj.id.prodMk wiring)).mono ?_).congr fun s a => if_congr (iff a) rfl rfl
  unfold_costs
  omega

/-! ## Procedures -/

namespace Procedure
variable {f f' : α → Law β}

theorem mono (h : Procedure f c) (le : c ≤ d) : Procedure f d := Routine.mono h le

theorem congr (h : Procedure f c) (e : ∀ a, f' a = f a) : Procedure f' c := (funext e : f' = f) ▸ h

theorem bind {g : α × β → Law γ} (hf : Procedure f c) (hg : Procedure g d) :
    Procedure (fun a => (f a).bind fun b => g (a, b)) (c + d) := Routine.bind hf hg

theorem comp_proj {g : γ → α} (h : Procedure f c) (hg : IsProj g) : Procedure (fun a => f (g a)) c :=
  Routine.comp_proj h hg

theorem circuit {g : α → β} (h : HasCirc g t) : Procedure (fun a => .pure (g a)) ⟨t, t, t, 0⟩ := Routine.circuit h

theorem loop {f : γ × α → Law α} (h : Procedure f c) (lt : n < 2 ^ 256) :
    Procedure (fun p : γ × α => repeated (fun a => f (p.1, a)) n p.2)
      ⟨(n + 1) * (c.time + 2 * len α + 12), c.length + 2 * len α + 1030, c.wires + 2 * len α, c.room + 257⟩ :=
  (Routine.loop h lt).congr fun s p => (repeated_map (fun a => f (p.1, a)) (s, ·) (by exact fun _ => rfl) n p.2).symm

theorem samples (h : Procedure f c) (time : c.time ≤ t) (length : c.length ≤ 2 ^ 66 * t)
    (wires : c.wires ≤ t := by unfold_costs <;> omega) : Samples f t :=
  Routine.performs h time length wires

end Procedure

/-! ## Short computations with a state -/

namespace Performs
variable {f f' : σ → α → Law (σ × β)}

theorem routine (h : Performs f t) : Routine f (.ofTime t) := h

theorem mono (h : Performs f t) (le : t ≤ u) : Performs f u :=
  h.routine.performs le (by rw [Cost.ofTime_length]; omega)

theorem congr (h : Performs f t) (e : ∀ s a, f' s a = f s a) : Performs f' t := h.routine.congr e

theorem bind {g : σ → α × β → Law (σ × γ)} (hf : Performs f t) (hg : Performs g u) :
    Performs (fun s a => (f s a).bind fun y => g y.1 (a, y.2)) (t + u) :=
  (hf.routine.bind hg).performs le_rfl (by simp only [Cost.add_length, Cost.ofTime_length]; omega)

theorem comp_proj {g : γ → α} (h : Performs f t) (hg : IsProj g) : Performs (fun s a => f s (g a)) t :=
  h.routine.comp_proj hg

theorem map_proj {g : α × β → γ} (h : Performs f t) (hg : IsProj g) :
    Performs (fun s a => (f s a).map fun y => (y.1, g (a, y.2))) t := h.routine.map_proj hg

theorem zoom {get : τ → σ} {set : τ → σ → τ} (h : Performs f t) (part : IsPart get set) :
    Performs (fun s a => (f (get s) a).map fun y => (set s y.1, y.2)) t := h.routine.zoom part

theorem ite {p : α → Prop} [DecidablePred p] {test : α → F2} (hf : Performs f t) (hg : Performs f' u)
    (wiring : IsProj test) (iff : ∀ a, p a ↔ test a = 1) :
    Performs (fun s a => if p a then f s a else f' s a) (t + u + len β + 2) :=
  (hf.routine.ite hg wiring iff).performs (by simp only [Cost.ofTime_time]; omega)
    (by simp only [Cost.ofTime_length]; omega)

theorem loop {f : σ → γ × α → Law (σ × α)} (h : Performs f t) (lt : n < 2 ^ 256) :
    Performs (fun s (p : γ × α) => repeated (fun y => f y.1 (p.1, y.2)) n (s, p.2)) ((n + 1) * (t + 2 * len α + 12)) :=
  (h.routine.loop lt).performs le_rfl (by simp only [Cost.ofTime_length, Nat.succ_mul n]; omega)
    (by simp only [Cost.ofTime_wires, Nat.succ_mul n]; omega)

end Performs

/-! ## Short computations without a state -/

namespace Samples
variable {f f' : α → Law β}

theorem procedure (h : Samples f t) : Procedure f (.ofTime t) := h

theorem performs (h : Samples f t) : Performs (fun (s : σ) a => (f a).map fun b => (s, b)) t := Procedure.routine h

theorem mono (h : Samples f t) (le : t ≤ u) : Samples f u := Performs.mono h le

theorem congr (h : Samples f t) (e : ∀ a, f' a = f a) : Samples f' t := Procedure.congr h e

theorem bind {g : α × β → Law γ} (hf : Samples f t) (hg : Samples g u) :
    Samples (fun a => (f a).bind fun b => g (a, b)) (t + u) := Performs.bind hf hg

theorem map {g : α × β → γ} (hf : Samples f t) (hg : Computes g u) :
    Samples (fun a => (f a).map fun b => g (a, b)) (t + u) := hf.bind hg

theorem comp_proj {g : γ → α} (h : Samples f t) (hg : IsProj g) : Samples (fun a => f (g a)) t :=
  Procedure.comp_proj h hg

theorem map_proj {g : α × β → γ} (h : Samples f t) (hg : IsProj g) : Samples (fun a => (f a).map fun b => g (a, b)) t :=
  Routine.map_proj h hg

theorem comp {g : γ → α} (h : Samples f t) (hg : Computes g u) : Samples (fun a => f (g a)) (u + t) :=
  Samples.bind hg (h.comp_proj IsProj.id.snd)

theorem ite {p : α → Prop} [DecidablePred p] {test : α → F2} (hf : Samples f t) (hg : Samples f' u)
    (wiring : IsProj test) (iff : ∀ a, p a ↔ test a = 1) :
    Samples (fun a => if p a then f a else f' a) (t + u + len β + 2) :=
  (Performs.ite hf hg wiring iff).congr fun _ a => apply_ite (Law.map · _) _ _ _

theorem loop {f : γ × α → Law α} (h : Samples f t) (lt : n < 2 ^ 256) :
    Samples (fun p : γ × α => repeated (fun a => f (p.1, a)) n p.2) ((n + 1) * (t + 2 * len α + 12)) :=
  (h.procedure.loop lt).samples le_rfl (by simp only [Cost.ofTime_length, Nat.succ_mul n]; omega)
    (by simp only [Cost.ofTime_wires, Nat.succ_mul n]; omega)

theorem approx (h : Samples f t) (close : ∀ a, Close slack (f a) (f' a)) (support : ∀ a, (f a).support ⊆ (f' a).support) :
    Samples f' (t + 1) := by
  refine (Routine.approx (t := 1) h (fun s a => ?_) fun s a y hy => ?_).performs le_rfl
    (by simp only [Cost.add_length, Cost.ofTime_length]; omega)
  · rw [Nat.cast_one, one_mul]; exact (close a).map _
  · obtain ⟨b, hb, e⟩ := Law.mem_support_map.1 hy
    exact Law.mem_support_map.2 ⟨b, support a hb, e⟩

theorem wiring {g : α → β} (h : IsProj g) : Samples (fun a => .pure (g a)) t :=
  (Routine.wiring h).performs (Nat.zero_le _) (Nat.zero_le _)

theorem pi [Fintype ι] {f : α → ι → Law β} (h : ∀ i, Samples (fun a => f a i) t) :
    Samples (fun a => Law.pi (f a)) (Fintype.card ι * t) := by
  have fin (n) : ∀ f : α → Fin n → Law β, (∀ i, Samples (fun a => f a i) t) → Samples (fun a => Law.pi (f a)) (n * t) := by
    induction n with
    | zero => exact fun f _ => (wiring (.const Fin.elim0)).congr fun a => Law.pi_of_isEmpty _ _
    | succ n ih =>
      intro f h
      have rest := ((ih _ fun i => h i.succ).comp_proj (IsProj.id.fst (α := α × β))).map_proj
        (IsProj.cons (IsProj.id (α := (α × β) × (Fin n → β))).fst.snd IsProj.id.snd)
      exact (((h 0).bind rest).mono (by rw [Nat.succ_mul]; omega)).congr fun a => Law.pi_finCons _
  let e := Fintype.equivFin ι
  have numbered := fin _ (fun a i => f a (e.symm i)) fun i => h (e.symm i)
  refine (numbered.map_proj (g := fun (q : α × (Fin _ → β)) i => q.2 (e i)) (by fun_prop)).congr fun a => ?_
  exact ((Law.pi_map_comp (fun i => f a (e.symm i)) e.injective).trans (by simp only [Equiv.symm_apply_apply])).symm

end Samples

theorem _root_.Complexity.IsProj.computes {f : α → β} (h : IsProj f) : Computes f 0 := Samples.wiring h

theorem _root_.Complexity.HasCirc.computes {f : α → β} (h : HasCirc f t) : Computes f t :=
  (Procedure.circuit h).samples le_rfl (by dsimp only; omega)

namespace Computes
variable {f f' : α → β}

theorem samples (h : Computes f t) : Samples (fun a => .pure (f a)) t := h

theorem updates (h : Computes f t) : Updates (fun (s : σ) a => (s, f a)) t := Samples.performs h

theorem mono (h : Computes f t) (le : t ≤ u) : Computes f u := Samples.mono h le

theorem congr (h : Computes f t) (e : ∀ a, f' a = f a) : Computes f' t := (funext e : f' = f) ▸ h

theorem share {g : α × β → γ} (hf : Computes f t) (hg : Computes g u) : Computes (fun a => g (a, f a)) (t + u) :=
  Samples.bind hf hg

theorem comp {g : γ → α} (hf : Computes f t) (hg : Computes g u) : Computes (fun a => f (g a)) (u + t) :=
  Samples.comp (f := fun a => .pure (f a)) hf hg

theorem comp_proj {g : γ → α} (hf : Computes f t) (hg : IsProj g) : Computes (fun a => f (g a)) t :=
  Samples.comp_proj (f := fun a => .pure (f a)) hf hg

theorem map_proj {g : α × β → γ} (hf : Computes f t) (hg : IsProj g) : Computes (fun a => g (a, f a)) t :=
  Samples.map_proj hf hg

theorem prodMk {g : α → γ} (hf : Computes f t) (hg : Computes g u) : Computes (fun a => (f a, g a)) (t + u) :=
  hf.share ((hg.comp_proj IsProj.id.fst).map_proj (IsProj.id.fst.snd.prodMk IsProj.id.snd))

theorem pi [Fintype ι] {f : α → ι → β} (h : ∀ i, Computes (fun a => f a i) t) : Computes f (Fintype.card ι * t) :=
  (Samples.pi h).congr fun a => (Law.pi_pure (f a)).symm

theorem ite {p : α → Prop} [DecidablePred p] {test : α → F2} (hf : Computes f t) (hg : Computes f' u)
    (wiring : IsProj test) (iff : ∀ a, p a ↔ test a = 1) :
    Computes (fun a => if p a then f a else f' a) (t + u + len β + 2) :=
  (Samples.ite hf hg wiring iff).congr fun _ => apply_ite Law.pure _ _ _

/-- A loop that is written out, so that its steps may differ and nothing is copied. -/
theorem unrolled {state : ℕ → α → β} {step : ℕ → α × β → β} (first : Computes (state 0) u)
    (steps : ∀ i < n, Computes (step i) t) (next : ∀ i < n, ∀ a, state (i + 1) a = step i (a, state i a)) :
    Computes (state n) (u + n * t) := by
  induction n with
  | zero => exact first.mono (by omega)
  | succ n ih =>
    exact (((ih (fun i h => steps i (by omega)) fun i h => next i (by omega)).share (steps n n.lt_succ_self)).mono
      (by rw [Nat.succ_mul]; omega)).congr (next n n.lt_succ_self)

/-- Any function of at most 64 bits. -/
theorem small [Faithful α] [Nonempty α] (f : α → β) (short : len α ≤ 64) : Computes f (len α + len β + 3) :=
  (Routine.decisionTree f).performs le_rfl <|
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos short))).trans (by omega)

/-- Only the bits of the output matter. -/
theorem reinterpret {g : α → γ} (h : Computes g t) (source : Idx β → Idx γ)
    (same : ∀ a j, bit j (f a) = bit (source j) (g a)) : Computes f t :=
  Routine.reinterpret (g := fun s a => (s, f a)) h source fun _ => same

end Computes

namespace Updates
variable {f f' : σ → α → σ × β}

theorem performs (h : Updates f t) : Performs (fun s a => .pure (f s a)) t := h

theorem mono (h : Updates f t) (le : t ≤ u) : Updates f u := Performs.mono h le

theorem congr (h : Updates f t) (e : ∀ s a, f' s a = f s a) : Updates f' t :=
  Performs.congr h fun s a => congrArg _ (e s a)

theorem bind {g : σ → α × β → σ × γ} (hf : Updates f t) (hg : Updates g u) :
    Updates (fun s a => g (f s a).1 (a, (f s a).2)) (t + u) := Performs.bind hf hg

theorem comp_proj {g : γ → α} (h : Updates f t) (hg : IsProj g) : Updates (fun s a => f s (g a)) t :=
  Performs.comp_proj h hg

theorem map_proj {g : α × β → γ} (h : Updates f t) (hg : IsProj g) :
    Updates (fun s a => ((f s a).1, g (a, (f s a).2))) t := Performs.map_proj h hg

theorem comp {g : γ → α} (h : Updates f t) (hg : Computes g u) : Updates (fun s a => f s (g a)) (u + t) :=
  hg.updates.bind (h.comp_proj IsProj.id.snd)

theorem zoom {get : τ → σ} {set : τ → σ → τ} (h : Updates f t) (part : IsPart get set) :
    Updates (fun s a => (set s (f (get s) a).1, (f (get s) a).2)) t := Performs.zoom h part

theorem ite {p : α → Prop} [DecidablePred p] {test : α → F2} (hf : Updates f t) (hg : Updates f' u)
    (wiring : IsProj test) (iff : ∀ a, p a ↔ test a = 1) :
    Updates (fun s a => if p a then f s a else f' s a) (t + u + len β + 2) :=
  (Performs.ite hf hg wiring iff).congr fun _ _ => apply_ite Law.pure _ _ _

theorem unrolled {state : ℕ → σ → α → σ × β} {step : ℕ → σ → α × β → σ × β} (first : Updates (state 0) u)
    (steps : ∀ i < n, Updates (step i) t)
    (next : ∀ i < n, ∀ s a, state (i + 1) s a = step i (state i s a).1 (a, (state i s a).2)) :
    Updates (state n) (u + n * t) := by
  induction n with
  | zero => exact first.mono (by omega)
  | succ n ih =>
    exact (((ih (fun i h => steps i (by omega)) fun i h => next i (by omega)).bind (steps n n.lt_succ_self)).mono
      (by rw [Nat.succ_mul]; omega)).congr (next n n.lt_succ_self)

/-- One update for each element of a list. -/
theorem foldl {f : ι → σ → α → σ} (list : List ι) (h : ∀ i ∈ list, Updates (fun s a => (f i s a, ())) t) :
    Updates (fun s a => (list.foldl (fun s i => f i s a) s, ())) (list.length * t) := by
  induction list with
  | nil => exact (IsProj.const ()).computes.updates.mono (Nat.zero_le _)
  | cons i list ih =>
    exact ((h i (.head _)).bind ((ih fun j hj => h j (.tail _ hj)).comp_proj IsProj.id.fst)).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- The same, with a value that is passed on. -/
theorem foldlWith {f : ι → σ → α × β → σ × β} (list : List ι) (h : ∀ i ∈ list, Updates (f i) t) :
    Updates (fun s (p : α × β) => list.foldl (fun y i => f i y.1 (p.1, y.2)) (s, p.2)) (list.length * t) := by
  induction list with
  | nil => exact IsProj.id.snd.computes.updates.mono (Nat.zero_le _)
  | cons i list ih =>
    exact ((h i (.head _)).bind ((ih fun j hj => h j (.tail _ hj)).comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd))).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- Many reads that leave the state alone. -/
theorem reads [Fintype ι] {f : σ → α → ι → β} (h : ∀ i, Updates (fun s a => (s, f s a i)) t) :
    Updates (fun s a => (s, f s a)) (Fintype.card ι * t) := by
  have fin (n) : ∀ f : σ → α → Fin n → β, (∀ i, Updates (fun s a => (s, f s a i)) t) →
      Updates (fun s a => (s, f s a)) (n * t) := by
    induction n with
    | zero =>
      exact fun f _ => ((IsProj.const (Fin.elim0 : Fin 0 → β)).computes.updates.mono (Nat.zero_le _)).congr
        fun s a => congrArg _ (Subsingleton.elim _ _)
    | succ n ih =>
      intro f h
      have rest := ((ih _ fun i => h i.succ).comp_proj (IsProj.id.fst (α := α × β))).map_proj
        (IsProj.cons (IsProj.id (α := (α × β) × (Fin n → β))).fst.snd IsProj.id.snd)
      exact (((h 0).bind rest).mono (by rw [Nat.succ_mul]; omega)).congr
        fun s a => congrArg _ (Fin.cons_self_tail _).symm
  let e := Fintype.equivFin ι
  have numbered := fin _ (fun s a i => f s a (e.symm i)) fun i => h (e.symm i)
  exact (numbered.map_proj (g := fun (q : α × (Fin _ → β)) i => q.2 (e i)) (by fun_prop)).congr fun s a => by
    simp only [Equiv.symm_apply_apply]

end Updates
end ConstantNoise
