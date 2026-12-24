import NoAdvice.Method.Clock
import Foundations.PolyTime.Search.Guard
import Foundations.PolyTime.Search.Solve
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PolynomialsInSymbols

/-! # Computing with polynomials

The reduction for invariance under shifts works with polynomials whose variables stand for tables and whose coefficients
are tables. We write such a polynomial as a list of terms. All the degrees are bounded by constants, so the lists stay
polynomially long under products and substitutions. This is Lemma 18.4(a) of the paper. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif

-- From here on, `Poly` means these polynomials and not Mathlib's integer-valued functions of that name.
export Pke.IndependentFactors (Poly)

/-- A coefficient times a product of variables. -/
def term {X N : Type} (t : Table X × List N) : Poly X N := MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod

theorem sum_map_flatMap {β γ M : Type} [AddCommMonoid M] (l : List β) (g : β → List γ) (f : γ → M) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X N N' ι κ : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Coded (N a)] [∀ a, Coded (N' a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
  {f g : ∀ a, Poly (X a) (N a)}

/-- A list of terms of bounded degree with the sum `f a` is computed in polynomial time. -/
def UPoly (e : α → Unif.Tree) (f : ∀ a, Poly (X a) (N a)) : Prop :=
  ∃ (d : ℕ) (l : ∀ a, List (Table (X a) × List (N a))), PTime e l ∧
    ∀ a, (∀ t ∈ l a, t.2.length ≤ d) ∧ ((l a).map term).sum = f a

namespace UPoly

theorem pull (h : UPoly e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPoly e' fun a => f (φ a) :=
  let ⟨d, _, hl, eq⟩ := h
  ⟨d, _, hl.pull φ hφ, fun a => eq (φ a)⟩

theorem congr (h : UPoly e f) (eq : ∀ a, g a = f a) : UPoly e g := (funext eq : g = f) ▸ h

theorem of_term {t : ∀ a, Table (X a) × List (N a)} (ht : PTime e t) {d : ℕ} (le : ∀ a, (t a).2.length ≤ d) :
    UPoly e fun a => term (t a) := ⟨d, fun a => [t a], ht.cons .nil, fun a => by simpa using le a⟩

@[ptime] theorem zero : UPoly e fun a => (0 : Poly (X a) (N a)) := ⟨0, fun _ => [], .nil, fun _ => ⟨nofun, rfl⟩⟩

@[ptime] theorem table {t : ∀ a, Table (X a)} (ht : PTime e t) :
    UPoly e fun a => (MvPolynomial.C (t a) : Poly (X a) (N a)) :=
  (of_term (ht.pair .nil) (d := 0) fun _ => le_rfl).congr fun _ => (mul_one _).symm

@[ptime] theorem one (hZ : Unif.Listed e fun a => X a → F2) : UPoly e fun a => (1 : Poly (X a) (N a)) :=
  table (t := fun _ => 1) (.lam hZ (.const 1))

@[ptime] theorem var {ν : ∀ a, N a} (hZ : Unif.Listed e fun a => X a → F2) (hν : PTime e ν) :
    UPoly e fun a => (MvPolynomial.X (ν a) : Poly (X a) (N a)) :=
  (of_term (t := fun a => (1, [ν a])) (.pair (.lam hZ (.const 1)) (hν.cons .nil)) (d := 1) fun _ => le_rfl).congr
    fun _ => by simp [term]

@[ptime] theorem add (hf : UPoly e f) (hg : UPoly e g) : UPoly e fun a => f a + g a := by
  obtain ⟨d, l, hl, eq⟩ := hf
  obtain ⟨d', l', hl', eq'⟩ := hg
  refine ⟨d + d', _, hl.append hl', fun a => ⟨fun t mem => ?_, ?_⟩⟩
  · exact (List.mem_append.1 mem).elim (fun h => ((eq a).1 t h).trans (Nat.le_add_right ..))
      fun h => ((eq' a).1 t h).trans (Nat.le_add_left ..)
  · rw [List.map_append, List.sum_append, (eq a).2, (eq' a).2]

omit [∀ a, Coded (ι a)] in
@[ptime] theorem add_apply {f g : ∀ a, ι a → Poly (X a) (N a)} {i : ∀ a, ι a} (hf : UPoly e fun a => f a (i a))
    (hg : UPoly e fun a => g a (i a)) : UPoly e fun a => (f a + g a) (i a) := hf.add hg

theorem listSum {l : ∀ a, List (ι a)} {f : ∀ a, ι a → Poly (X a) (N a)} (hl : PTime e l)
    (hf : UPoly (ext e ι) fun p => f p.1 p.2) : UPoly e fun a => ((l a).map (f a)).sum := by
  obtain ⟨d, ts, hts, eq⟩ := hf
  refine ⟨d, fun a => (l a).flatMap fun i => ts ⟨a, i⟩, hl.flatMap hts, fun a => ⟨fun t mem => ?_, ?_⟩⟩
  · obtain ⟨i, -, mem⟩ := List.mem_flatMap.1 mem
    exact (eq ⟨a, i⟩).1 t mem
  · exact (sum_map_flatMap ..).trans (congrArg _ (List.map_congr_left fun i _ => (eq ⟨a, i⟩).2))

@[ptime] theorem sum {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → Poly (X a) (N a)} (hs : PTime e s)
    (hf : UPoly (ext e ι) fun p => f p.1 p.2) : UPoly e fun a => ∑ i ∈ s a, f a i :=
  (listSum hs.sorted hf).congr fun _ => (sum_map_sorted ..).symm

@[ptime] theorem mul (hZ : Unif.Listed e fun a => X a → F2) (hf : UPoly e f) (hg : UPoly e g) :
    UPoly e fun a => f a * g a := by
  obtain ⟨d, l, hl, eq⟩ := hf
  obtain ⟨d', l', hl', eq'⟩ := hg
  refine ⟨d + d', fun a => (l a).flatMap fun t => (l' a).map fun t' => (t.1 * t'.1, t.2 ++ t'.2), by ptime,
    fun a => ⟨fun _ mem => ?_, ?_⟩⟩
  · obtain ⟨t, ht, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 mem
    exact (List.length_append ..).trans_le (Nat.add_le_add ((eq a).1 t ht) ((eq' a).1 t' ht'))
  · dsimp only
    rw [sum_map_flatMap, ← (eq a).2, ← List.sum_map_mul_right]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    rw [← (eq' a).2, ← List.sum_map_mul_left, List.map_map]
    refine congrArg _ (List.map_congr_left fun t' _ => ?_)
    simp only [Function.comp, term, MvPolynomial.C_mul, List.map_append, List.prod_append]
    exact mul_mul_mul_comm ..

/-! ## Cases -/

theorem of_cases {c : α → Prop} (hc : PDec e c) (yes : UPoly (sub e c) fun p => f p.1)
    (no : UPoly (sub e fun a => ¬c a) fun p => f p.1) : UPoly e f := by
  classical
  obtain ⟨d, l, hl, eq⟩ := yes
  obtain ⟨d', l', hl', eq'⟩ := no
  refine ⟨d + d', fun a => if h : c a then l ⟨a, h⟩ else l' ⟨a, h⟩, .dite hc hl hl', fun a => ?_⟩
  dsimp only
  split_ifs with h
  exacts [⟨fun t mem => ((eq ⟨a, h⟩).1 t mem).trans (Nat.le_add_right ..), (eq ⟨a, h⟩).2⟩,
    ⟨fun t mem => ((eq' ⟨a, h⟩).1 t mem).trans (Nat.le_add_left ..), (eq' ⟨a, h⟩).2⟩]

@[ptime] theorem dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → Poly (X a) (N a)}
    {g : ∀ a, ¬c a → Poly (X a) (N a)} (hc : PDec e c) (hf : UPoly (sub e c) fun p => f p.1 p.2)
    (hg : UPoly (sub e fun a => ¬c a) fun p => g p.1 p.2) : UPoly e fun a => if h : c a then f a h else g a h :=
  of_cases hc (hf.congr fun p => dite_eq_left p.2) (hg.congr fun p => dite_eq_right p.2)

@[ptime] theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hf : UPoly e f) (hg : UPoly e g) :
    UPoly e fun a => if c a then f a else g a :=
  dite (f := fun a _ => f a) (g := fun a _ => g a) hc (hf.pull _ ptree_sub) (hg.pull _ ptree_sub)

@[ptime] theorem cond {b : α → Bool} (hb : PTime e b) (hf : UPoly e f) (hg : UPoly e g) :
    UPoly e fun a => bif b a then f a else g a :=
  (ite (.eq hb (.const true)) hf hg).congr fun a => by cases b a <;> rfl

@[ptime] theorem optionElim {o : ∀ a, Option (ι a)} {g : ∀ a, ι a → Poly (X a) (N a)} (ho : PTime e o) (hf : UPoly e f)
    (hg : UPoly (ext e ι) fun p => g p.1 p.2) : UPoly e fun a => (o a).elim (f a) (g a) := by
  classical
  refine (ite (.eq ho .none) hf (listSum (l := fun a => (o a).elim [] fun i => [i]) (by ptime) hg)).congr fun a => ?_
  cases o a <;> simp

theorem optionCases {f : ∀ a, Option (ι a) → Poly (X a) (N a)} {o : ∀ a, Option (ι a)} (ho : PTime e o)
    (hn : UPoly e fun a => f a none) (hs : UPoly (ext e ι) fun p => f p.1 (some p.2)) : UPoly e fun a => f a (o a) :=
  (optionElim (g := fun a i => f a (some i)) ho hn hs).congr fun a => by cases o a <;> rfl

theorem sumCases {f : ∀ a, ι a ⊕ κ a → Poly (X a) (N a)} {s : ∀ a, ι a ⊕ κ a} (hs : PTime e s)
    (hl : UPoly (ext e ι) fun p => f p.1 (.inl p.2)) (hr : UPoly (ext e κ) fun p => f p.1 (.inr p.2)) :
    UPoly e fun a => f a (s a) :=
  (optionElim (g := fun a i => f a (.inl i)) hs.getLeft?
    (optionElim (g := fun a i => f a (.inr i)) hs.getRight? zero hr) hl).congr fun a => by cases s a <;> rfl

@[ptime] theorem sumElim {f : ∀ a, ι a → Poly (X a) (N a)} {g : ∀ a, κ a → Poly (X a) (N a)} {s : ∀ a, ι a ⊕ κ a}
    (hs : PTime e s) (hl : UPoly (ext e ι) fun p => f p.1 p.2) (hr : UPoly (ext e κ) fun p => g p.1 p.2) :
    UPoly e fun a => Sum.elim (f a) (g a) (s a) := sumCases (f := fun a => Sum.elim (f a) (g a)) hs hl hr

/-- A computed number that is bounded by a constant may be treated as a constant. -/
theorem of_bounded {f : ∀ a, ℕ → Poly (X a) (N a)} {n : α → ℕ} (hn : PTime e n) (low : UConst e n)
    (h : ∀ i, UPoly e fun a => f a i) : UPoly e fun a => f a (n a) := by
  obtain ⟨k, le⟩ := low
  suffices ∀ k, UPoly e fun a => f a (min (n a) k) from (this k).congr fun a => by rw [min_eq_left (le a)]
  intro k
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    refine (ite (.leNat hn (.const k)) ih (h (k + 1))).congr fun a => ?_
    split_ifs <;> congr 1 <;> omega

/-! ## Products, substitution and evaluation -/

theorem listProd {l : ∀ a, List (ι a)} {f : ∀ a, ι a → Poly (X a) (N a)} (hZ : Unif.Listed e fun a => X a → F2)
    (hl : PTime e l) {k : ℕ} (le : ∀ a, (l a).length ≤ k) (hf : UPoly (ext e ι) fun p => f p.1 p.2) :
    UPoly e fun a => ((l a).map (f a)).prod := by
  induction k generalizing l with
  | zero => exact (one hZ).congr fun a => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 (le a))]; rfl
  | succ k ih =>
    refine (mul hZ (optionElim hl.head? (one hZ) hf) (ih hl.tail fun a => by simpa using le a)).congr fun a => ?_
    cases l a <;> simp

/-- A product of boundedly many factors. -/
@[ptime] theorem prod {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → Poly (X a) (N a)} (hZ : Unif.Listed e fun a => X a → F2)
    (hs : PTime e s) (few : ∃ k, ∀ a, (s a).card ≤ k) (hf : UPoly (ext e ι) fun p => f p.1 p.2) :
    UPoly e fun a => ∏ i ∈ s a, f a i :=
  let ⟨_, le⟩ := few
  (listProd hZ hs.sorted (fun a => (length_sorted _).trans_le (le a)) hf).congr fun _ => (prod_map_sorted ..).symm

/-- Substitution of computed polynomials for the variables. -/
theorem aeval {v : ∀ a, N a → Poly (X a) (N' a)} (hZ : Unif.Listed e fun a => X a → F2)
    (hv : UPoly (ext e N) fun p => v p.1 p.2) (hf : UPoly e f) : UPoly e fun a => MvPolynomial.aeval (v a) (f a) := by
  obtain ⟨d, l, hl, eq⟩ := hf
  have hZ' := hZ.pull _ (ptree_ext (e := e) (ι := fun a => Table (X a) × List (N a)))
  have product := listProd (f := fun p : Σ a, Table (X a) × List (N a) => v p.1) (l := fun p => p.2.2.take d) hZ'
    (.take (.const d) PTime.var.snd) (fun _ => List.length_take_le ..) (hv.pull _ (PTree.ext_map ptree_ext N))
  have each := mul hZ' (table (PTime.var (e := e) (ι := fun a => Table (X a) × List (N a))).fst) product
  refine (listSum (e := e) (X := X) (N := N') (ι := fun a => Table (X a) × List (N a))
    (f := fun a t => MvPolynomial.C (σ := N' a) t.1 * ((t.2.take d).map (v a)).prod) hl each).congr fun a => ?_
  rw [← (eq a).2, ← List.sum_map_hom, Function.comp_def]
  refine congrArg _ (List.map_congr_left fun t mem => ?_)
  rw [List.take_of_length_le ((eq a).1 t mem), term, map_mul, MvPolynomial.aeval_C]
  refine congrArg (MvPolynomial.C t.1 * ·) ?_
  induction t.2 with
  | nil => exact map_one _
  | cons ν l ih => simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.aeval_X, ih]

/-- Evaluation at computed tables. -/
theorem eval {val : ∀ a, N a → Table (X a)} (hZ : Unif.Listed e fun a => X a → F2)
    (hv : PTime (ext e N) fun p => val p.1 p.2) (hf : UPoly e f) :
    PTime e fun a => MvPolynomial.eval (val a) (f a) := by
  obtain ⟨d, l, hl, eq⟩ := hf
  refine PTime.congr (f := fun a => ((l a).map fun t => t.1 * (t.2.map (val a)).prod).sum) (by ptime) fun a => ?_
  rw [← (eq a).2, ← List.sum_map_hom, Function.comp_def]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [term, map_mul, MvPolynomial.eval_C]
  refine congrArg (t.1 * ·) ?_
  induction t.2 with
  | nil => exact map_one _
  | cons ν l ih => simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval_X, ih]

end UPoly
end NoAdvice
