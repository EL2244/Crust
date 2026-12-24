import RefutingSat.Dense.Walks.Absorbing

/-!
# Circuits that draw equations

For fixed coins, each letter of our random equations is an easy function of the formula, and the right side is a sum of
easy bits. The operations on equations only put such lists together, and compressing an equation runs one step for each
letter.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Cryptography

variable {X V I : Type} [Bits X] {N d d' L L' : ℕ}

/-- The equation `e Φ` has at most `L` easy letters, and its right side is a sum of at most `L` easy bits. -/
def Written (N d L : ℕ) (e : X → Equation V) : Prop :=
  ∃ (letters : List (X → V)) (bits : List (X → F2)), (letters.length ≤ L ∧ bits.length ≤ L) ∧
    (∀ f ∈ letters, Easy N d f) ∧ (∀ f ∈ bits, Easy N d f) ∧ ∀ Φ, e Φ = (letters.map (· Φ), total (· Φ) bits)

/-- A random circuit writes an equation with the law `μ Φ`. -/
def Drawn (N d L : ℕ) (μ : X → Law (Equation V)) : Prop := Sampled (Written N d L) μ

namespace Written
variable {e e' : X → Equation V}

theorem mono (h : Written N d L e) (deeper : d ≤ d') (longer : L ≤ L') : Written N d' L' e :=
  have ⟨letters, bits, short, easy, easy', eq⟩ := h
  ⟨letters, bits, by omega, fun f hf => (easy f hf).mono, fun f hf => (easy' f hf).mono, eq⟩

theorem of_easy {ι : Type} (l : List ι) {f : ι → X → V} {y : X → F2} (short : l.length < L) (easy : ∀ i, Easy N d (f i))
    (easy' : Easy N d y) : Written N d L fun Φ => (l.map (f · Φ), y Φ) :=
  ⟨l.map f, [y], by simp; omega, by simpa using fun i _ => easy i, by simpa using easy',
    fun Φ => by simp [Function.comp_def]⟩

theorem const (e : Equation V) (short : e.1.length < L) : Written N d L fun _ : X => e := by
  simpa using of_easy (X := X) (N := N) (d := d) e.1 short Easy.const (Easy.const e.2)

theorem add (h : Written N d L e) (h' : Written N d L' e') :
    Written N d (L + L') fun Φ => ((e Φ).1 ++ (e' Φ).1, (e Φ).2 + (e' Φ).2) :=
  have ⟨l, b, short, hl, hb, eq⟩ := h
  have ⟨l', b', short', hl', hb', eq'⟩ := h'
  ⟨l ++ l', b ++ b', by simp; omega, List.forall_mem_append.2 ⟨hl, hl'⟩, List.forall_mem_append.2 ⟨hb, hb'⟩,
    fun Φ => by simp [eq, eq']⟩

theorem around (h : Written N d L e) (h' : Written N d L' e') :
    Written N d (L + L' + L) fun Φ => ((e Φ).1.reverse ++ (e' Φ).1 ++ (e Φ).1, (e' Φ).2) :=
  have ⟨l, _, short, hl, _, eq⟩ := h
  have ⟨l', b', short', hl', hb', eq'⟩ := h'
  ⟨l.reverse ++ l' ++ l, b', by simp; omega,
    List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨by simpa using hl, hl'⟩, hl⟩, hb', fun Φ => by simp [eq, eq']⟩

end Written

namespace Drawn
variable {μ ν : X → Law (Equation V)}

theorem mono (h : Drawn N d L μ) (deeper : d ≤ d' := by omega) (longer : L ≤ L' := by omega) : Drawn N d' L' μ :=
  Sampled.mono h fun _ written => written.mono deeper longer

protected theorem nothing : Drawn N d L fun _ : X => (nothing : Law (Equation V)) :=
  Sampled.pure ⟨[], [], by simp⟩

protected theorem add (h : Drawn N d L μ) (h' : Drawn N d L' ν) : Drawn N d (L + L') fun Φ => add (μ Φ) (ν Φ) :=
  Sampled.bind h fun _ first => Sampled.map h' fun _ second => first.add second

protected theorem around (h : Drawn N d L ν) (h' : Drawn N d L' μ) :
    Drawn N d (L + L' + L) fun Φ => around (ν Φ) (μ Φ) :=
  Sampled.bind h fun _ first => Sampled.map h' fun _ second => first.around second

protected theorem mix (h : Drawn N d L μ) (h' : Drawn N d L ν) : Drawn N d L fun Φ => mix (μ Φ) (ν Φ) :=
  Sampled.coins (unif Bool) (k := fun b Φ => bif b then ν Φ else μ Φ) fun b _ => by cases b <;> assumption

protected theorem lazy (h : Drawn N d L μ) : Drawn N d L fun Φ => lazy (μ Φ) := Drawn.nothing.mix h

protected theorem upTo (h : Drawn N d L μ) (K : ℕ) : Drawn N d (K * L) fun Φ => upTo K (μ Φ) := by
  have exactly (j : ℕ) : Drawn N d (j * L) fun Φ => times (μ Φ) j := by
    induction j with
    | zero => exact .nothing
    | succ j ih => exact (h.add ih).mono le_rfl (by linarith)
  exact Sampled.coins (unif (Fin (K + 1))) (k := fun j Φ => times (μ Φ) j) fun j _ =>
    (exactly j).mono le_rfl (Nat.mul_le_mul_right L (Nat.le_of_lt_succ j.2))

end Drawn

variable [Fintype I] {n : ℕ} {H : X → System (Fin n) I}

theorem explicit_mono {N' : ℕ} (h : Explicit N d H) (larger : N ≤ N') (deeper : d ≤ d') : Explicit N' d' H :=
  have le := budget_mono larger deeper
  ⟨h.short.trans larger, h.few_variables.trans larger, h.few_slots.trans larger,
    fun a => (h.equation a).mono fun _ easy => easy.of_le le,
    fun a => (h.step a).mono fun _ easy => ⟨fun i => (easy.1 i).of_le le, easy.2.of_le le⟩⟩

theorem sampled_step (h : Explicit N d H) {a : X → Fin n} (easy : Easy N d a) :
    Sampled (Cheap N (d + 4)) fun p : X × (I → Fin n) => (H p.1).step (a p.1) p.2 := by
  refine Sampled.select h.step (fun p => a p.1) fun f hf => ?_
  have letter : Easy N d fun p : X × (I → Fin n) => a p.1 := easy.comp_proj IsProj.id.fst
  have short : len (Fin n) ≤ N + 2 :=
    len_fin.le.trans ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (le_add_right h.few_variables))
  exact Cheap.pair (f := fun p => (f (a p.1) p).1) (g := fun p => (f (a p.1) p).2)
    (.pi h.few_slots fun i => (letter.bind fun b => (hf b).1 i).cheap short)
    ((letter.bind fun b => (hf b).2).cheap (by simp [len_F2])).mono

/-- A walk costs one step and one gate for each letter. -/
theorem sampled_absorb (h : Explicit N d H) (letters : List (X → Fin n)) (easy : ∀ a ∈ letters, Easy N d a) :
    Sampled (HasCirc · (letters.length * (budget N (d + 4) + 1)))
      fun p : X × (I → Fin n) => absorb (H p.1) (letters.map (· p.1)) p.2 := by
  induction letters with
  | nil => exact Sampled.pure (IsProj.id.snd.prodMk (IsProj.const 0)).hasCirc
  | cons a letters ih =>
    rw [List.forall_mem_cons] at easy
    refine (sampled_step h easy.1).bind fun first cheap => Sampled.map
      (P := fun rest => HasCirc (fun p => ((rest p).1, (first p).2 + (rest p).2)) _)
      ((ih easy.2).comp (fun p => (p.1, (first p).1)) fun rest circ => ?_) fun _ => id
    refine (HasCirc.share cheap (HasCirc.share (circ.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd.fst))
      ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk
        (IsProj.op (· + ·) IsProj.id.fst.snd.snd IsProj.id.snd.snd)))).mono ?_
    rw [List.length_cons]
    linarith

variable [NeZero n] {μ : X → Law (Equation (Fin n))}

/-- If a small circuit draws an equation, then another draws its compression. -/
protected theorem Drawn.compress (drawn : Drawn N d L μ) (h : Explicit N d H) (short : L ≤ N) :
    Sampled (Cheap N (d + 8)) fun Φ => (μ Φ).bind (compress (H Φ)) := by
  refine Sampled.bind drawn fun e ⟨letters, bits, lengths, easy, easy', eq⟩ => ?_
  have sum : Easy N (d + 3) fun Φ => total (· Φ) bits :=
    (Easy.sum (s := Finset.univ) (f := fun i : Fin bits.length => bits[i]) (by simp; omega)
      fun i _ => easy' _ (List.getElem_mem _)).congr fun Φ => (Fin.sum_univ_fun_getElem bits (· Φ)).symm
  simp only [eq, compress]
  refine Sampled.coins _ fun S _ => Sampled.map (P := Cheap N (d + 6))
    ((sampled_absorb h letters easy).comp (·, S) fun f circ => ?_) fun f cheap => ?_
  · exact (circ.comp_proj (IsProj.id.prodMk (IsProj.const S))).mono
      (mul_le_budget (le_budget (by omega)) (add_le_budget le_rfl (le_budget (by omega))))
  · have last : Cheap N (d + 7) fun r : F2 × (I → Fin n) × F2 => (Sum.elim S r.2.1, r.1 + r.2.2) :=
      ((((IsProj.const S).sumElim IsProj.id.snd.fst).hasCirc (s := 0)).prodMk
        (IsProj.op (· + ·) IsProj.id.fst IsProj.id.snd.snd)).mono (le_budget (by omega))
    exact last.comp (Cheap.pair (sum.mono (d := d + 6)).hasCirc cheap)

protected theorem Drawn.shorten (drawn : Drawn N d L μ) (h : Explicit N d H) (short : L ≤ N)
    (room : 2 * Fintype.card I < L') : Drawn N (d + 9) L' fun Φ => (μ Φ).bind (shorten (H Φ)) := by
  refine ((drawn.compress h short).map (g := fun _ c => (Finset.univ.toList.map c.1, c.2)) fun c cheap => ?_).congr
    fun Φ => (Law.bind_map _ _ _).symm
  exact Written.of_easy (f := fun i Φ => (c Φ).1 i) _ (by simp; omega)
    (fun i => (Easy.fin ((IsProj.apply i).comp IsProj.id.fst) h.few_variables).comp cheap)
    ((Easy.bit IsProj.id.snd).comp cheap)

end RefutingSat.Dense.Walks
