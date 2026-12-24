import LogDepthKeys.Circuits.Depth

/-!
# Parity branching programs (Lemma 7.2 (a))

The value at a node of a program is the sum, over all paths that lead to it, of the product of the edge labels. We build
a program node by node, and remember only the span of the values so far. Programs in series multiply their values, and
programs in parallel add them. `Programs.Paths` compares this description with the paper's graphs.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {X X' ι : Type} {S S' : Set (X → F2)} {M N N' d : ℕ} {f g : X → F2} {V : Submodule F2 (X → F2)}

/-- `V` is spanned by the values at the nodes of a program that has `N` nodes after the first. The edges into a node
come from earlier nodes, and all carry the same label. -/
inductive Nodes (S : Set (X → F2)) : ℕ → Submodule F2 (X → F2) → Prop
  | start : Nodes S 0 (Submodule.span F2 {1})
  | step {N : ℕ} {V : Submodule F2 (X → F2)} {g s : X → F2} :
      Nodes S N V → g ∈ V → HasDepth S 0 s → Nodes S (N + 1) (V ⊔ Submodule.span F2 {g * s})

/-- `f` is the value of a parity branching program with `N` inner nodes, whose edges are labelled by constants and by
quantities in `S`. -/
def HasProgram (S : Set (X → F2)) (N : ℕ) (f : X → F2) : Prop := ∃ V, Nodes S N V ∧ f ∈ V

theorem fun_sum_mem {s : Finset ι} {f : ι → X → F2} (h : ∀ i ∈ s, f i ∈ V) : (fun x => ∑ i ∈ s, f i x) ∈ V :=
  sum_fn s f ▸ V.sum_mem h

namespace Nodes

theorem const_mem (h : Nodes S N V) (c : F2) : (fun _ => c) ∈ V := by
  induction h with
  | start => exact Submodule.mem_span_singleton.2 ⟨c, funext fun _ => mul_one c⟩
  | step _ _ _ ih => exact Submodule.mem_sup_left ih

theorem mono (h : Nodes S N V) (hN : N ≤ N') : Nodes S N' V := by
  induction hN with
  | refl => exact h
  | step _ ih => simpa using ih.step (zero_mem V) (.const 0)

end Nodes

/-- With `N` more nodes, the value at any node of any program can be multiplied by `f`. -/
def InSeries (S : Set (X → F2)) (N : ℕ) (f : X → F2) : Prop :=
  ∀ M V, Nodes S M V → ∀ g ∈ V, ∃ V', Nodes S (M + N) V' ∧ V ≤ V' ∧ g * f ∈ V'

/-- If the labels of a program can be put in series, so can its value. -/
theorem HasProgram.inSeries_of_labels {T : Set (X' → F2)} (h : HasProgram S N f) (π : X' → X)
    (hS : ∀ s ∈ S, InSeries T N' fun x => s (π x)) : InSeries T (N * N') fun x => f (π x) := by
  intro M V hV g hg
  obtain ⟨W, hW, hf⟩ := h
  let copy : (X → F2) →ₗ[F2] X' → F2 :=
    F2.linearMap (.mk' (fun f => g * fun x => f (π x)) fun _ _ => funext fun _ => mul_add ..)
  suffices ∃ V', Nodes T (M + N * N') V' ∧ V ≤ V' ∧ W ≤ V'.comap copy from
    this.imp fun _ h => ⟨h.1, h.2.1, h.2.2 hf⟩
  clear hf
  induction hW with
  | start =>
    refine ⟨V, hV.mono (by omega), le_rfl, Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)⟩
    exact show g * 1 ∈ V by rwa [mul_one]
  | @step N W w s _ hw hs ih =>
    have label : InSeries T N' fun x => s (π x) := by
      cases hs with
      | input hs => exact hS s hs
      | const c => exact fun M V hV g hg => ⟨V, hV.mono (by omega), le_rfl, mul_comm _ g ▸ V.smul_mem c hg⟩
    obtain ⟨V₁, nodes₁, le₁, copied⟩ := ih
    obtain ⟨V₂, nodes₂, le₂, new⟩ := label _ V₁ nodes₁ (g * fun x => w (π x)) (copied hw)
    rw [mul_assoc] at new
    exact ⟨V₂, nodes₂.mono (by rw [Nat.succ_mul, add_assoc]), le₁.trans le₂,
      sup_le (fun _ hv => le₂ (copied hv)) (Submodule.span_le.2 (Set.singleton_subset_iff.2 new))⟩

/-- In particular every program can be put in series, at one node for each of its own. -/
theorem HasProgram.inSeries (h : HasProgram S N f) : InSeries S N f := by
  simpa using h.inSeries_of_labels (N' := 1) (fun x => x) fun s hs M V hV g hg =>
    ⟨_, hV.step hg (.input hs), le_sup_left, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩

/-- A layer of programs, each in series with an earlier node. -/
theorem Nodes.layer (hV : Nodes S M V) (s : Finset ι) {g f : ι → X → F2} (hg : ∀ i ∈ s, g i ∈ V)
    (hf : ∀ i, HasProgram S N (f i)) : ∃ V', Nodes S (M + #s * N) V' ∧ V ≤ V' ∧ ∀ i ∈ s, g i * f i ∈ V' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨V, hV.mono (by omega), le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨V₁, nodes₁, le₁, old⟩ := ih fun j hj => hg j (mem_insert_of_mem hj)
    obtain ⟨V₂, nodes₂, le₂, new⟩ := (hf i).inSeries _ V₁ nodes₁ _ (le₁ (hg i (mem_insert_self i s)))
    exact ⟨V₂, nodes₂.mono (by rw [card_insert_of_notMem hi, Nat.succ_mul, add_assoc]), le₁.trans le₂,
      fun j hj => (mem_insert.1 hj).elim (· ▸ new) fun hj => le₂ (old j hj)⟩

namespace HasProgram

theorem input (h : f ∈ S) : HasProgram S 1 f :=
  ⟨_, Nodes.start.step (Submodule.mem_span_singleton_self 1) (.input h),
    Submodule.mem_sup_right (by rw [one_mul]; exact Submodule.mem_span_singleton_self f)⟩

theorem mono (h : HasProgram S N f) (hN : N ≤ N') : HasProgram S N' f := h.imp fun _ h => ⟨h.1.mono hN, h.2⟩

theorem const (c : F2) : HasProgram S N fun _ => c := mono ⟨_, .start, (Nodes.start (S := S)).const_mem c⟩ N.zero_le

theorem congr (h : HasProgram S N f) (e : ∀ x, g x = f x) : HasProgram S N g := (funext e : g = f) ▸ h

/-- Sizes multiply when programs are substituted for the labels of a program. -/
theorem subst {T : Set (X' → F2)} (h : HasProgram S N f) (π : X' → X) (hS : ∀ w ∈ S, HasProgram T N' fun x => w (π x)) :
    HasProgram T (N * N') fun x => f (π x) := by
  obtain ⟨V, nodes, -, mem⟩ := h.inSeries_of_labels π (fun w hw => (hS w hw).inSeries) 0 _ .start 1
    (Submodule.mem_span_singleton_self 1)
  exact ⟨V, nodes.mono (by omega), by rwa [one_mul] at mem⟩

theorem trans (h : HasProgram S N f) (hS : ∀ w ∈ S, HasProgram S' N' w) : HasProgram S' (N * N') f := h.subst id hS

/-- A change of the state. -/
theorem comap {T : Set (X' → F2)} (h : HasProgram S N f) (π : X' → X) (hS : ∀ w ∈ S, (fun x => w (π x)) ∈ T) :
    HasProgram T N fun x => f (π x) := (h.subst π fun w hw => input (hS w hw)).mono (by omega)

theorem of_subset (h : HasProgram S N f) (hS : S ⊆ S') : HasProgram S' N f := h.comap id hS

/-- Two programs in series. -/
theorem mul (hf : HasProgram S N f) (hg : HasProgram S N' g) : HasProgram S (N + N') fun x => f x * g x :=
  let ⟨V, nodes, hf⟩ := hf
  (hg.inSeries N V nodes f hf).imp fun _ h => ⟨h.1, h.2.2⟩

/-- Two programs in parallel. -/
theorem add (hf : HasProgram S N f) (hg : HasProgram S N' g) : HasProgram S (N + N') fun x => f x + g x := by
  obtain ⟨V, nodes, hf⟩ := hf
  obtain ⟨V', nodes', le, hg⟩ := hg.inSeries N V nodes 1 (nodes.const_mem 1)
  rw [one_mul] at hg
  exact ⟨V', nodes', V'.add_mem (le hf) hg⟩

theorem add_const (hf : HasProgram S N f) (c : F2) : HasProgram S N fun x => f x + c := hf.add (const (N := 0) c)

theorem mul_const (hf : HasProgram S N f) (c : F2) : HasProgram S N fun x => f x * c := hf.mul (const (N := 0) c)

theorem const_mul (c : F2) (hf : HasProgram S N f) : HasProgram S N fun x => c * f x :=
  (hf.mul_const c).congr fun _ => mul_comm _ _

theorem sum {s : Finset ι} {f : ι → X → F2} (hs : #s ≤ M) (h : ∀ i, HasProgram S N (f i)) :
    HasProgram S (M * N) fun x => ∑ i ∈ s, f i x := by
  obtain ⟨V, nodes, -, mem⟩ := Nodes.start.layer s (fun _ _ => Submodule.mem_span_singleton_self 1) h
  exact ⟨V, nodes.mono (by simpa using Nat.mul_le_mul_right N hs), fun_sum_mem (by simpa using mem)⟩

theorem prod {s : Finset ι} {f : ι → X → F2} (hs : #s ≤ M) (h : ∀ i, HasProgram S N (f i)) :
    HasProgram S (M * N) fun x => ∏ i ∈ s, f i x := by
  classical
  refine mono ?_ (Nat.mul_le_mul_right N hs)
  clear hs
  induction s using Finset.induction_on with
  | empty => exact const 1
  | insert i s hi ih => simpa only [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm] using (h i).mul ih

end HasProgram

/-- A gate is a product or a sum, up to constants. -/
theorem gate_cases (op : F2 → F2 → F2) :
    ∃ a b c, (∀ x y, op x y = (x + a) * (y + b) + c) ∨ ∀ x y, op x y = x * a + y * b + c := by
  decide +revert +kernel

/-- **Lemma 7.2 (a).** A formula is a program. By `HasProgram.trans`, its inputs may be values of programs. -/
theorem HasDepth.hasProgram (h : HasDepth S d f) : HasProgram S (2 ^ d) f := by
  induction h with
  | input hf => exact (HasProgram.input hf).mono Nat.one_le_two_pow
  | const c => exact .const c
  | gate op _ _ hf hg =>
    rw [Nat.two_pow_succ]
    obtain ⟨a, b, c, h | h⟩ := gate_cases op
    · exact (((hf.add_const a).mul (hg.add_const b)).add_const c).congr fun _ => h _ _
    · exact (((hf.mul_const a).add (hg.mul_const b)).add_const c).congr fun _ => h _ _

end LogDepthKeys
