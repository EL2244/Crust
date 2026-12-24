import RigidMatrices.Checking.Closure

/-!
# Running a verifier on a computed input

If each word of `g γ` can be found at no cost, then a verifier can be run on `g γ` in place of `γ`. The input is never
written out: at each index, the verifier guesses and checks only the words that the expression looks up.
-/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ Δ α β : Type} [Context Γ] [Context Δ] [Data α] [Data β] {m : Slack} {T : Γ → ℕ} {t u : Γ → ℕ}
  {D : Γ → Type} [∀ γ, Data (D γ)]

/-! ## Short values -/

protected theorem Short.id : Short fun γ : Γ => γ := ⟨_, .input, fun _ _ h => h⟩

theorem Short.of_le {E : Γ → Type} [∀ γ, Data (E γ)] {f : ∀ γ, D γ} {g : ∀ γ, E γ} (h : Short f)
    (le : ∀ γ k, ∃ k', Data.read (g γ) k ≤ Data.read (f γ) k') : Short g :=
  h.imp fun _ h => ⟨h.1, fun γ B fits k => (le γ k).elim fun k' le => le.trans (h.2 γ B fits k')⟩

theorem Short.prod {E : Γ → Type} [∀ γ, Data (E γ)] {f : ∀ γ, D γ} {g : ∀ γ, E γ} (hf : Short f) (hg : Short g) :
    Short fun γ => (f γ, g γ) := by
  obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro hf hg
  exact ⟨_, ha.pairBound hb, fun γ B fits => (le γ B fits).prod (le' γ B fits)⟩

theorem Short.comp {f : ∀ γ, D γ} {g : Δ → Γ} (hf : Short f) (hg : Short g)
    (order : ∀ x, logOrder (g x) = logOrder x) : Short fun x => f (g x) := by
  obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro hf hg
  exact ⟨_, ha.comp hb, fun x B fits => by simpa only [order] using le _ _ (le' x B fits)⟩

/-! ## Rearranging the components of the input -/

/-- Each word of `f γ` is an expression in the word of `γ` with the same address. -/
def Rearranges (f : Γ → α) : Prop :=
  ∃ G : ℕ → ℕ, (∀ F, Expression F → Expression fun s => G (F s)) ∧ ∀ γ k, Data.read (f γ) k = G (Data.read γ k)

namespace Rearranges

protected theorem id : Rearranges fun γ : Γ => γ := ⟨id, fun _ h => h, fun _ _ => rfl⟩

theorem fst {f : Γ → α × β} : Rearranges f → Rearranges fun γ => (f γ).1 := fun ⟨G, hG, eq⟩ =>
  ⟨fun w => left (G w), fun F h => (hG F h).left, fun γ k => by simp only [← eq, read_prod, left_pair]⟩

theorem snd {f : Γ → α × β} : Rearranges f → Rearranges fun γ => (f γ).2 := fun ⟨G, hG, eq⟩ =>
  ⟨fun w => right (G w), fun F h => (hG F h).right, fun γ k => by simp only [← eq, read_prod, right_pair]⟩

theorem prod {f : Γ → α} {g : Γ → β} : Rearranges f → Rearranges g → Rearranges fun γ => (f γ, g γ) :=
  fun ⟨G, hG, eq⟩ ⟨G', hG', eq'⟩ => ⟨fun w => pair (G w) (G' w), fun F h => (hG F h).pair (hG' F h),
    fun γ k => congrArg₂ pair (eq γ k) (eq' γ k)⟩

theorem short {f : Γ → α} : Rearranges f → Short f := fun ⟨_, hG, eq⟩ =>
  (hG _ .index).bounded.imp fun _ h => ⟨h.1, fun γ B fits k =>
    (eq γ k).trans_le (h.2 ⟨logOrder γ, Data.read γ, Data.read γ, Data.read γ k⟩ B fits fits (fits k))⟩

end Rearranges

theorem Checks.rearrange {P : Γ → Prop} (h : Checks m T P) {g : Δ → Γ} (hg : Rearranges g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    Checks m (fun x => T (g x)) fun x => P (g x) := by
  obtain ⟨b, hb, le⟩ := hg.short
  obtain ⟨G, hG, eq⟩ := hg
  exact h.one_run (fun x _ => g x) (fun r _ k => G (r k)) (fun _ _ _ hK => hG _ hK.input)
    (fun x _ => ⟨order x, funext (eq x)⟩) (fun _ _ => rfl) (.const 0) hb
    (fun x B fits p => ⟨fun _ => 0, fun _ => le_rfl, le x B fits, p⟩) fun _ _ p => p

/-! ## Computed numbers -/

/-- A verifier can find the number `t γ` at cost `T`. -/
structure Computes (m : Slack) (T t : Γ → ℕ) : Prop where
  short : Short t
  graph : Checks m (fun x : Γ × ℕ => T x.1) fun x => t x.1 = x.2

/-- To use a computed number, guess it and check it. -/
theorem Computes.check (ht : Computes m T t) {R : Γ × ℕ → Prop} (hR : Checks m (fun x : Γ × ℕ => T x.1) R) :
    Checks m T fun γ => R (γ, t γ) := by
  obtain ⟨b, hb, le⟩ := ht.short
  have both := ht.graph.andThen (Q := fun x _ => R x)
    (hR.rearrange (g := fun x : {x : Γ × ℕ // t x.1 = x.2} => x.1) ⟨id, fun _ h => h, fun _ _ => rfl⟩)
  exact both.one_run (fun γ g => (γ, g 0)) (fun r g k => pair (r k) (g 0))
    (fun _ _ hg hK => hK.input.pair (hg _ (.const 0)))
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) hb (Tame.input.pairBound hb)
    (fun γ B fits r => ⟨fun _ => t γ, le γ B fits, fits.prod (le γ B fits), rfl, r⟩)
    fun γ g ⟨(eq : t γ = g 0), r⟩ => by rwa [eq]

namespace Computes

theorem of_expression {F : Environment → ℕ} (hF : Expression F)
    (same : ∀ γ guess x, F ⟨logOrder γ, Data.read γ, guess, x⟩ = t γ := by exact fun _ _ _ => rfl) :
    Computes m T t where
  short := hF.bounded.imp fun _ h => ⟨h.1, fun γ B fits _ =>
    (same γ _ _).symm.trans_le (h.2 ⟨logOrder γ, Data.read γ, Data.read γ, B⟩ B fits fits le_rfl)⟩
  graph := by
    have value := hF.subst (input := fun s k => left (s.input k)) (guess := fun s => s.guess) (fun _ h => h.input.left)
      (fun _ h => h.guess) .index
    have claim := (Expression.const 0).input.right
    refine .of_expression ((value.sub claim).add (claim.sub value)) fun x _ _ => ?_
    simp only [read_prod x, left_pair, right_pair, read_nat, logOrder_prod, same]
    omega

theorem of_rearranges : Rearranges t → Computes m T t := fun ⟨_, hG, eq⟩ =>
  of_expression (hG _ (Expression.const 0).input) fun γ _ _ => (eq γ 0).symm

theorem rearrange (ht : Computes m T t) {g : Δ → Γ} (hg : Rearranges g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    Computes m (fun x => T (g x)) fun x => t (g x) := by
  have first : Rearranges fun x : Δ × ℕ => g x.1 := hg.elim fun G h =>
    ⟨fun w => G (left w), fun F hF => h.1 _ hF.left, fun x k => (h.2 x.1 k).trans (congrArg G (left_pair _ _).symm)⟩
  exact ⟨ht.short.comp hg.short order, ht.graph.rearrange (first.prod Rearranges.id.snd) fun x => order x.1⟩

theorem bind (ht : Computes m T t) {v : Γ × ℕ → ℕ} (hv : Computes m (fun x : Γ × ℕ => T x.1) v) :
    Computes m T fun γ => v (γ, t γ) where
  short := hv.short.comp (Short.id.prod ht.short) fun _ => rfl
  graph :=
    have all := Rearranges.id (Γ := (Γ × ℕ) × ℕ)
    have swapped := hv.graph.rearrange ((all.fst.fst.prod all.snd).prod all.fst.snd)
    ((ht.rearrange (Rearranges.id (Γ := Γ × ℕ)).fst).check swapped :)

theorem operation (op : ℕ → ℕ → ℕ) (hop : ∀ {F G}, Expression F → Expression G → Expression fun s => op (F s) (G s))
    (ht : Computes m T t) (hu : Computes m T u) : Computes m T fun γ => op (t γ) (u γ) :=
  have word := (Expression.const 0).input
  ht.bind ((hu.rearrange (Rearranges.id (Γ := Γ × ℕ)).fst).bind (v := fun x => op x.1.2 x.2)
    (of_expression (hop word.left.right word.right) fun x _ _ => by
      simp only [read_prod x, read_prod x.1, left_pair, right_pair, read_nat]))

/-- A table of computed words. -/
theorem table {f : ∀ γ, D γ} (h : Computes m (fun x : Γ × ℕ => T x.1) fun x => Data.read (f x.1) x.2)
    (short : Short f) : Reads m T f := ⟨short, h.graph⟩

theorem reads (ht : Computes m T t) : Reads m T t :=
  table (ht.rearrange (Rearranges.id (Γ := Γ × ℕ)).fst) ht.short

end Computes

/-- The words of a table, at a given address and at a computed one. -/
theorem Reads.words {f : ∀ γ, D γ} (hf : Reads m T f) :
    Computes m (fun x : Γ × ℕ => T x.1) fun x => Data.read (f x.1) x.2 :=
  ⟨(hf.short.comp (Rearranges.id (Γ := Γ × ℕ)).fst.short fun _ => rfl).of_le fun x _ => ⟨x.2, le_rfl⟩, hf.graph⟩

theorem Reads.word {f : ∀ γ, D γ} (hf : Reads m T f) (ht : Computes m T t) :
    Computes m T fun γ => Data.read (f γ) (t γ) := ht.bind hf.words

theorem Reads.computes (ht : Reads m T t) : Computes m T t := ht.word (t := fun _ => 0) (.of_expression (.const 0))

/-! ## Substitution -/

theorem Expression.computes {F : Environment → ℕ} (hF : Expression F) {g : Γ → α} (hg : Reads m (fun _ => 0) g) :
    Computes m (fun _ => 0) fun x : (Γ × Table) × ℕ => F ⟨Context.logOrder x, Data.read (g x.1.1), x.1.2.get, x.2⟩ := by
  have all := Rearranges.id (Γ := ((Γ × Table) × ℕ) × ℕ)
  induction hF with
  | const n => exact .of_expression (.const n)
  | logOrder => exact .of_expression .logOrder
  | order => exact .of_expression .order
  | index => exact .of_rearranges Rearranges.id.snd
  | input _ ih => exact ih.bind (hg.words.rearrange (all.fst.fst.fst.prod all.snd))
  | guess _ ih =>
    refine ih.bind (v := fun x => x.1.1.2.get x.2)
      (.of_expression (Expression.const 0).input.right.input.left.left.right fun x _ _ => ?_)
    simp only [read_prod x, read_prod x.1, read_prod x.1.1, left_pair, right_pair, read_nat, read_table]
  | add _ _ ih ih' => exact .operation (· + ·) add ih ih'
  | sub _ _ ih ih' => exact .operation (· - ·) sub ih ih'
  | mul _ _ ih ih' => exact .operation (· * ·) mul ih ih'
  | div _ _ ih ih' => exact .operation (· / ·) div ih ih'
  | sqrt _ ih => exact .operation (fun a _ => a.sqrt) (fun h _ => h.sqrt) ih ih

/-- **A verifier can be run on a computed input.** -/
theorem Checks.comp {P : Γ → Prop} (h : Checks m T P) (g : Δ → Γ) (hg : Reads m (fun _ => 0) g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    Checks m (fun x => T (g x)) fun x => P (g x) := by
  obtain ⟨F, b, c, hF, hb, complete, sound⟩ := h
  obtain ⟨bg, hbg, short⟩ := hg.short
  have zero := (hF.computes hg).check (R := fun x => x.2 = 0)
    (.of_expression (Expression.const 0).input.right fun x _ _ => by simp only [read_prod x, right_pair, read_nat])
  have bound := hb.comp (hbg.add .input)
  -- There is one run for each index of the given verifier.
  refine zero.many_runs (fun x t a => ((x, ⟨t⟩), a)) (fun r t a k => pair (pair (r k) (t k)) a)
    (fun _ _ _ ht hA hK => (hK.input.pair (ht _ hK)).pair hA) (fun _ _ _ => ⟨rfl, rfl⟩) bound
    ((Tame.input.pairBound bound).pairBound .input) (fun x B fits p => ?_) fun c' => ?_
  · obtain ⟨t, le, zero⟩ := complete (g x) (bg (logOrder x) B + B) ((short x B fits).mono (Nat.le_add_right _ _)) p
    rw [order] at le zero
    exact ⟨t, le, fun a ha => ⟨(fits.prod (y := Table.mk t) le).prod fun _ => ha, zero a (by omega)⟩⟩
  · have steps := (Expression.base m).pow c'
    refine ⟨⟨fun ν _ i => i / m.base ν ^ c', fun ν _ i => i % m.base ν ^ c', Expression.index.div steps,
      Expression.index.mod steps, fun _ _ _ => ⟨Nat.div_le_self _ _, Nat.mod_le _ _⟩⟩, c + c',
      fun x t runs => sound (g x) t ?_⟩
    rw [order]
    refine fun a ha => runs a fun y hy => ?_
    rw [Nat.zero_add, Nat.one_mul] at hy
    refine ⟨y + a * m.base (logOrder x) ^ c', ?_, ?_, ?_⟩
    · rw [Nat.pow_add, ← Nat.mul_assoc]
      exact lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha))
    · simp only [Nat.add_mul_div_right _ _ (m.pow_pos _ _), Nat.div_eq_of_lt hy, Nat.zero_add]
    · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

end RigidMatrices
