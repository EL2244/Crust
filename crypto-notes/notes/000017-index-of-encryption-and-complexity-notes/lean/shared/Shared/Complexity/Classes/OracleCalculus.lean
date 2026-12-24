import Shared.Complexity.Classes.Membership

/-!
# Rules for polynomial time with an oracle

`OTime e f O` is `PTime e f` with an oracle. The oracle `O a` may depend on the parameter, even on a part of it that
the code `e a` does not show. In this way one algorithm is made to work for many oracles.

The definition is chosen so that computations compose. Given any table of correct answers, a computation either finishes
or names a question that is missing from the table, and the questions that it may name form a short list.
-/

noncomputable section

namespace Complexity

variable {α α' Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {e' : α' → Tree} {O : α → Q → A}

/-- A computed value is the value of a total map on trees at the code of the parameters. -/
theorem PTime.exists_on_trees {γ : Type} [Coded γ] {f : α → γ} (h : PTime e f) (default : γ)
    (hγ : Recognized (Coded.enc : Tree → Tree) fun _ => γ := by ptime) :
    ∃ F : Tree → γ, PTime Coded.enc F ∧ ∀ a, F (e a) = f a := by
  obtain ⟨g, hg, eq⟩ := h.encode.exists_on_strings
  exact ⟨fun t => (Complexity.ofPrefix γ (g t.word)).getD default,
    (PTime.ofPrefix hγ (hg.pull Tree.word PTree.self.word)).optionGetD (.const _), fun a => by simp [eq]⟩

/-- The table of the questions `T` and their answers. -/
def answerTable (O : Q → A) (T : List Q) : List (Tree × Tree) := T.map fun q => (enc q, enc (O q))

theorem size_answerTable_append (O : Q → A) (S S' : List Q) :
    (enc (answerTable O (S ++ S'))).size ≤ (enc (answerTable O S)).size + (enc (answerTable O S')).size := by
  rw [← size_enc_append, answerTable, List.map_append]
  exact Nat.le_succ _

theorem size_le_size_answerTable (O : Q → A) {S : List Q} {q : Q} (h : q ∈ S) :
    (enc q).size + (enc (O q)).size + 1 ≤ (enc (answerTable O S)).size :=
  size_enc_le_of_mem (b := (enc q, enc (O q))) (List.mem_map.2 ⟨q, h, rfl⟩)

/-- Whichever questions `T` have been answered, `R T` is the result `v` or a new question from `S`. -/
def Resolves (S : List Q) (R : List Q → Tree ⊕ Tree) (v : Tree) : Prop :=
  ∀ T, R T = .inr v ∨ ∃ q ∈ S, q ∉ T ∧ R T = .inl (enc q)

theorem Resolves.bind {S S' : List Q} {R : List Q → Tree ⊕ Tree} (R' : Tree → List Q → Tree ⊕ Tree) {u v : Tree}
    (h : Resolves S R u) (h' : Resolves S' (R' u) v) :
    Resolves (S ++ S') (fun T => (R T).elim (fun q => .inl q) fun u => R' u T) v := fun T => by
  rcases h T with eq | ⟨q, mem, new, eq⟩
  · simp only [eq, Sum.elim_inr]
    exact (h' T).imp_right fun ⟨q, mem, rest⟩ => ⟨q, List.mem_append_right _ mem, rest⟩
  · exact .inr ⟨q, List.mem_append_left _ mem, new, by simp only [eq, Sum.elim_inl]⟩

/-- The tree `g a` is computed from the tree `e a` in polynomial time with the oracle `O a`. -/
def OTree (e g : α → Tree) (O : α → Q → A) : Prop :=
  ∃ (R : α → List Q → Tree ⊕ Tree) (S : α → List Q),
    PTime (fun x : α × List Q => enc (e x.1, answerTable (O x.1) x.2)) (fun x => R x.1 x.2) ∧
    PSize e (fun a => answerTable (O a) (S a)) ∧ PBound e (fun a => (g a).size) ∧ ∀ a, Resolves (S a) (R a) (g a)

section Trees
variable {f g : α → Tree}

private theorem params : PTime (fun x : α × List Q => enc (e x.1, answerTable (O x.1) x.2)) fun x => e x.1 :=
  PTree.self.fst
private theorem table :
    PTime (fun x : α × List Q => enc (e x.1, answerTable (O x.1) x.2)) fun x => answerTable (O x.1) x.2 := PTree.self.snd

private theorem OTree.total (h : OTree e g O) : ∃ (F : Tree → List (Tree × Tree) → Tree ⊕ Tree) (S : α → List Q),
    (∀ {X : Type} {c : X → Tree} {t : X → Tree} {T : X → List (Tree × Tree)},
      PTime c t → PTime c T → PTime c fun x => F (t x) (T x)) ∧
    PSize e (fun a => answerTable (O a) (S a)) ∧ PBound e (fun a => (g a).size) ∧
    ∀ a, Resolves (S a) (fun T => F (e a) (answerTable (O a) T)) (g a) := by
  obtain ⟨R, S, hR, hS, size, res⟩ := h
  obtain ⟨F, hF, eq⟩ := hR.exists_on_trees (.inl .nil)
  refine ⟨fun t T => F (enc (t, T)), S, fun ht hT => hF.pull _ (ht.pair hT), hS, size, fun a T => ?_⟩
  simpa only [← eq (a, T)] using res a T

theorem OTree.size (h : OTree e g O) : PBound e fun a => (g a).size := let ⟨_, _, _, _, size, _⟩ := h; size

theorem PTree.oTree (h : PTree e g) : OTree e g O :=
  ⟨fun a _ => .inr (g a), fun _ => [], PTime.inr (γ := fun _ => Tree) (h.pull Prod.fst params), .const 1, h.size,
    fun _ _ => .inl rfl⟩

/-- One question, whose answer is short. -/
theorem OTree.ask {q : α → Q} (hq : PTime e q) (short : PSize e fun a => O a (q a)) :
    OTree e (fun a => enc (O a (q a))) O := by
  have code : PTime (β := fun _ => Tree) (fun x : α × List Q => enc (e x.1, answerTable (O x.1) x.2))
    fun x => enc (q x.1) := hq.pull Prod.fst params
  refine ⟨fun a T => ((answerTable (O a) T).find? fun r => decide (r.1 = enc (q a))).elim (.inl (enc (q a)))
    fun r => .inr r.2, fun a => [q a], (table.find? (.decide (.eq PTime.var.fst code.weaken))).optionElim code.inl
      (f := fun _ r => Sum.inr r.2) PTime.var.snd.inr,
    (((hq.size.pair short).add (.const 1)).add (.const 1)), short, fun a T => ?_⟩
  dsimp only
  cases h : (answerTable (O a) T).find? fun r => decide (r.1 = enc (q a)) with
  | none =>
    refine .inr ⟨q a, by simp, fun mem => ?_, rfl⟩
    simpa using List.find?_eq_none.1 h _ (List.mem_map.2 ⟨q a, mem, rfl⟩)
  | some r =>
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    obtain rfl : q' = q a := enc_injective (by simpa using List.find?_some h)
    exact .inl rfl

theorem OTree.reindex (h : OTree e g O) (φ : α' → α) : OTree (fun a => e (φ a)) (fun a => g (φ a)) fun a => O (φ a) :=
  let ⟨R, S, hR, hS, size, res⟩ := h
  ⟨fun a => R (φ a), fun a => S (φ a), hR.pull (fun x : α' × List Q => (φ x.1, x.2)) .self, hS.pull φ .self,
    size.pull φ .self, fun a => res (φ a)⟩

theorem OTree.comp (hf : OTree e f O) (hg : OTree f g O) : OTree e g O := by
  obtain ⟨R, S, hR, hS, size, res⟩ := hf
  obtain ⟨F, S', hF, hS', size', res'⟩ := hg.total
  exact ⟨fun a T => (R a T).elim (fun q => .inl q) fun u => F u (answerTable (O a) T), fun a => S a ++ S' a,
    hR.sumElim (f := fun _ q => Sum.inl q) (g := fun x u => F u (answerTable (O x.1) x.2)) PTime.var.inl
      (hF PTime.var table.weaken),
    (hS.add (hS'.pull_of_size id size)).of_le fun _ => size_answerTable_append .., size'.pull_of_size id size,
    fun a => (res a).bind (fun u T => F u (answerTable (O a) T)) (res' a)⟩

/-- The parameters can be kept beside the result. -/
theorem OTree.keep (h : OTree e g O) : OTree e (fun a => .node (e a) (g a)) O := by
  obtain ⟨R, S, hR, hS, size, res⟩ := h
  refine ⟨fun a T => (R a T).elim (fun q => .inl q) fun u => .inr (.node (e a) u), S,
    hR.sumElim (f := fun _ q => Sum.inl q) (g := fun (x : α × List Q) u => Sum.inr (Tree.node (e x.1) u)) PTime.var.inl
      (PTime.inr (γ := fun _ => Tree) (PTree.self.fst.fst.node PTree.self.snd)), hS,
    (PBound.size.add size).add (.const 1), fun a => ?_⟩
  simpa using (res a).bind (S' := []) (fun u _ => .inr (.node (e a) u)) fun _ => .inl rfl

/-- A loop of polynomially many steps, whose states stay small. -/
theorem OTree.loop {σ : α → ℕ → Tree} {n b : α → ℕ} (hn : PTime (fun a => σ a 0) n) (hb : PBound (fun a => σ a 0) b)
    (small : ∀ a, ∀ i ≤ n a, (σ a i).size ≤ b a)
    (step : OTree (fun p : Σ a, Fin (n a) => σ p.1 p.2) (fun p => σ p.1 (p.2 + 1)) fun p => O p.1) :
    OTree (fun a => σ a 0) (fun a => σ a (n a)) O := by
  obtain ⟨F, S, hF, ⟨c, hS⟩, -, res⟩ := step.total
  let next (a : α) (T : List Q) (s : Tree ⊕ Tree) := s.elim (fun q => Sum.inl q) fun u => F u (answerTable (O a) T)
  have upTo (a : α) (i : ℕ) (hi : i ≤ n a) : ∃ S, (enc (answerTable (O a) S)).size ≤ i * (b a + 1) ^ c + 1 ∧
      Resolves S (fun T => (next a T)^[i] (.inr (σ a 0))) (σ a i) := by
    induction i with
    | zero => exact ⟨[], Nat.le_add_left .., fun _ => .inl rfl⟩
    | succ i ih =>
      obtain ⟨S', size, res'⟩ := ih (by omega)
      refine ⟨S' ++ S ⟨a, i, hi⟩, (size_answerTable_append ..).trans ?_, ?_⟩
      · have : (enc (answerTable (O a) (S ⟨a, i, hi⟩))).size ≤ (b a + 1) ^ c :=
          (hS ⟨a, i, hi⟩).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (small a i (by omega))) c)
        rw [Nat.succ_mul]
        omega
      · simp only [Function.iterate_succ_apply']
        exact res'.bind (fun u T => F u (answerTable (O a) T)) (res ⟨a, i, hi⟩)
  have all : PBound (fun a => σ a 0) fun a => n a * (b a + 1) ^ c + 1 :=
    (hn.pbound.mul ((hb.add (.const 1)).pow c)).add (.const 1)
  choose S' size res' using fun a => upTo a _ le_rfl
  refine ⟨fun a T => (next a T)^[n a] (.inr (σ a 0)), S', ?_, all.of_le size, hb.of_le fun a => small a _ le_rfl, res'⟩
  have start := params (e := fun a => σ a 0) (O := O)
  have known := table (e := fun a => σ a 0) (O := O)
  refine PTime.iterate_of_small (f := fun x : α × List Q => next x.1 x.2) ?_ (hn.pull Prod.fst start) start.inr
    (((all.add hb).add (.const 4)).pull Prod.fst start) ?_
  · exact PTime.sumElim (f := fun _ q => Sum.inl q)
      (g := fun (x : Σ _ : α × List Q, Tree ⊕ Tree) u => F u (answerTable (O x.1.1) x.1.2)) PTime.var PTime.var.inl
      (hF PTime.var known.weaken.weaken)
  rintro ⟨a, T⟩ i (hi : i ≤ n a)
  obtain ⟨S, size, res⟩ := upTo a i hi
  have := Nat.mul_le_mul_right ((b a + 1) ^ c) hi
  rcases res T with eq | ⟨q, mem, -, eq⟩ <;> dsimp only at eq ⊢ <;> rw [eq]
  · have := small a i hi
    change 3 + (σ a i).size + 1 ≤ _
    omega
  · have := size_le_size_answerTable (O a) mem
    change 1 + (enc q).size + 1 ≤ _
    omega

end Trees

/-! ## Values of any type -/

variable {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] {f : ∀ a, β a} {g : ∀ a, γ a}

/-- Given the code `e a`, the value `f a` is computable in polynomial time with the oracle `O a`. -/
def OTime (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) (O : α → Q → A) : Prop :=
  OTree e (fun a => enc (f a)) O

theorem PTime.oTime (h : PTime e f) : OTime e f O := PTree.oTree h

theorem OTime.size (h : OTime e f O) : PSize e f := OTree.size h

theorem OTime.congr {f' : ∀ a, β a} (h : OTime e f O) (eq : ∀ a, f' a = f a) : OTime e f' O := (funext eq : f' = f) ▸ h

theorem OTime.pull (h : OTime e f O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    OTime e' (fun a => f (φ a)) fun a => O (φ a) := hφ.oTree.comp (OTree.reindex h φ)

/-- Compute `f a` first, and then `g a` from the parameters together with `f a`. -/
theorem OTime.andThen (hf : OTime e f O) (hg : OTime (fun a => ext e β ⟨a, f a⟩) g O) : OTime e g O :=
  (OTree.keep hf).comp hg

theorem OTime.bind (hf : OTime e f O) (g : ∀ a, β a → γ a) (hg : OTime (ext e β) (fun p => g p.1 p.2) fun p => O p.1) :
    OTime e (fun a => g a (f a)) O := hf.andThen (OTree.reindex hg fun a => ⟨a, f a⟩)

/-- The result is processed without the oracle. -/
theorem OTime.apply (hf : OTime e f O) (g : ∀ a, β a → γ a) (hg : PTime (ext e β) fun p => g p.1 p.2 := by ptime) :
    OTime e (fun a => g a (f a)) O := hf.bind g hg.oTime

theorem OTime.pair (hf : OTime e f O) (hg : OTime e g O) : OTime e (fun a => (f a, g a)) O :=
  hf.bind (fun a x => (x, g a)) ((hg.pull (Sigma.fst (β := β)) ptree_ext).apply fun p y => (p.2, y))

theorem OTime.ask_of_short {q : α → Q} (hq : PTime e q) (short : PSize e fun a => O a (q a)) :
    OTime e (fun a => O a (q a)) O := OTree.ask hq short

theorem OTime.ask [Finite A] {q : α → Q} (hq : PTime e q) : OTime e (fun a => O a (q a)) O :=
  .ask_of_short hq ((Bounded.const A).psize _)

/-- A loop. The step need only be computed on the states that occur. -/
theorem OTime.trajectory {σ : ∀ a, ℕ → β a} {n b : α → ℕ} (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hb : PBound e b) (small : ∀ a, ∀ i ≤ n a, (enc (σ a i)).size ≤ b a)
    (step : OTime (fun p : Σ a, Fin (n a) => enc ((e p.1, p.2.val), σ p.1 p.2)) (fun p => σ p.1 (p.2 + 1))
      fun p => O p.1) : OTime e (fun a => σ a (n a)) O := by
  have first : PTree e fun a => enc ((e a, 0), σ a 0) := (PTree.self.node (.const (enc 0))).node start
  have back : PTree (fun a => enc ((e a, 0), σ a 0)) e := PTree.self.fst.fst
  have run := OTree.loop (O := O) (σ := fun a i => enc ((e a, i), σ a i)) (n := n) (hn.pull id back)
    ((((PBound.size.add hn.size).add hb).add (.const 2)).pull id back)
    (fun a i hi => by
      have := small a i hi
      change (e a).size + (enc i).size + 1 + (enc (σ a i)).size + 1 ≤ (e a).size + (enc (n a)).size + b a + 2
      simp only [size_enc_nat]
      omega)
    ((OTree.keep step).comp
      ((PTree.self.fst.fst.fst.node ((PTree.const .nil).node PTree.self.fst.fst.snd)).node PTree.self.snd).oTree)
  exact (first.oTree.comp run).comp PTree.self.snd.oTree

theorem OTime.recurrence_of_small {σ : ∀ a, ℕ → β a} (f : ∀ a, ℕ → β a → β a) {n b : α → ℕ}
    (h : ∀ a, ∀ i < n a, σ a (i + 1) = f a i (σ a i)) (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hf : OTime (ext (ext e fun _ => ℕ) fun p => β p.1) (fun p => f p.1.1 p.1.2 p.2) fun p => O p.1.1)
    (hb : PBound e b) (small : ∀ a, ∀ i ≤ n a, (enc (σ a i)).size ≤ b a) : OTime e (fun a => σ a (n a)) O :=
  .trajectory hn start hb small
    (OTime.congr (f := fun p : Σ a, Fin (n a) => f p.1 p.2 (σ p.1 p.2))
      (OTree.reindex hf fun p : Σ a, Fin (n a) => ⟨⟨p.1, p.2⟩, σ p.1 p.2⟩) fun p => h _ _ p.2.2)

theorem OTime.iterate {f : ∀ a, β a → β a} {n : α → ℕ} {x : ∀ a, β a} (hβ : Bounded e β)
    (hf : OTime (ext e β) (fun p => f p.1 p.2) fun p => O p.1) (hn : PTime e n) (hx : PTime e x) :
    OTime e (fun a => (f a)^[n a] (x a)) O :=
  let ⟨_, hb, le⟩ := hβ
  .recurrence_of_small (σ := fun a i => (f a)^[i] (x a)) (fun a _ => f a) (fun _ _ _ => Function.iterate_succ_apply' ..)
    hn hx (hf.pull (fun p : Σ p : Σ _ : α, ℕ, β p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map β)) hb fun a _ _ => le a _

theorem OTime.map {f : ∀ a, β a → γ a} {l : ∀ a, List (β a)} (hl : PTime e l)
    (hf : OTime (ext e β) (fun p => f p.1 p.2) fun p => O p.1) : OTime e (fun a => (l a).map (f a)) O := by
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := fun a x => (enc (f a x)).size) hf.size hl.size
  refine (OTime.trajectory (σ := fun a i => ((l a).take i).map (f a)) hl.length (PTime.nil.congr fun _ => rfl)
    ((hl.length.pbound.mul (hb.add (.const 1))).add (.const 1)) (fun a i _ => ?_) ?_).congr fun a => by simp
  · refine (size_enc_list_le (k := b a) fun y hy => ?_).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by simp)))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact le a x (size_enc_le_of_mem (List.mem_of_mem_take hx))
  · let c (p : Σ a, Fin (l a).length) : Tree := enc ((e p.1, p.2.val), ((l p.1).take p.2).map (f p.1))
    have index : PTime c fun p => p.2.val := PTree.self.fst.snd
    have done : PTime c fun p => ((l p.1).take p.2).map (f p.1) := PTree.self.snd
    have item : PTime c fun p => (l p.1)[p.2.val] := (hl.pull (e' := c) Sigma.fst PTree.self.fst.fst).getElem index
    refine ((hf.pull (e' := c) (fun p => ⟨p.1, (l p.1)[p.2.val]⟩) (PTree.self.fst.fst.node item)).apply
      (fun p y => ((l p.1).take p.2).map (f p.1) ++ [y]) (done.weaken.append (PTime.var.cons .nil))).congr fun p => ?_
    rw [List.take_succ_eq_append_getElem p.2.2, List.map_append]
    rfl

end Complexity
