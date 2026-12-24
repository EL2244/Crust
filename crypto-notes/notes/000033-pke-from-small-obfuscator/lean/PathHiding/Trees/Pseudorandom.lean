import PathHiding.Reductions.Alike
import PathHiding.Reductions.Small
import PathHiding.Trees.Basic

/-!
# Trees of keys

If the two children of a random state look random, and so does its output, then the tree program is a pseudorandom
function (Lemma 7.10). Its value at a leaf looks random even given the sibling states (Lemma 8.5).
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {State Out X : Type} [Bits State] [Bits X] {P : TreeProgram State Out} {B c d i j k l : ℕ}

/-! ## A walk has a small circuit -/

theorem hasCirc_walk (next : HasCirc (fun q : State × F2 => P.next q.1 q.2) c) (I : List (Fin d)) :
    HasCirc (fun q : State × Str d => P.walk q.1 (I.map q.2)) (I.length * c) := by
  induction I with
  | nil => exact IsProj.id.fst.hasCirc
  | cons i I ih =>
    have first : HasCirc (fun q : State × Str d => (P.next q.1 (q.2 i), q.2)) (c + 0) :=
      (next.comp_proj (IsProj.id.fst.prodMk ((IsProj.apply i).comp IsProj.id.snd))).prodMk IsProj.id.snd.hasCirc
    exact (ih.comp first).mono (Nat.succ_mul ..).ge

section
variable (next : Small B i fun q : State × F2 => P.next q.1 q.2) {a : X → State} {z : X → Str d}
include next

theorem Small.walk_take (depth : AtMost B j d) (h : Small B k fun x => (a x, z x)) (n : ℕ) :
    Small B (j + i + k + 1) fun x => P.walk (a x) ((List.ofFn (z x)).take n) :=
  (Small.comp (hasCirc_walk next.hasCirc ((List.finRange d).take n)) _ ((depth.of_le (by simp)).mul ⟨le_rfl⟩) h).congr
    fun x => by rw [List.ofFn_eq_map, List.map_take]

@[small_rule] theorem Small.walk (depth : AtMost B j d) (h : Small B k fun x => (a x, z x)) :
    Small B (j + i + k + 1) fun x => P.walk (a x) (List.ofFn (z x)) :=
  (next.walk_take depth h d).congr fun x => by rw [List.take_of_length_le List.length_ofFn.le]

@[small_rule] theorem Small.walk_sibling {n : Fin d} (depth : AtMost B j d) (h : Small B k fun x => (a x, z x)) :
    Small B (i + (j + i + k + 1 + (k + 0 + 1 + 1 + 1) + 1) + 1) fun x => P.walk (a x) (sibling (z x) n) :=
  (Small.comp next.hasCirc _ ⟨le_rfl⟩ ((next.walk_take depth h n).pair
    ((Small.entry z n h.snd).add (.const (y := 1)) .len_F2))).congr fun _ => P.walk_append _ _ _

@[small_rule] theorem Small.walk_const {p : List F2} (depth : AtMost B j p.length) (h : Small B k a) :
    Small B (j + i + (k + 0 + 1) + 1) fun x => P.walk (a x) p :=
  (next.walk (z := fun _ => p.get) depth (h.pair .const)).congr fun x => by simp

end

/-! ## Pseudorandomness -/

variable [Finite State] [Nonempty State] [Bits Out] [Finite Out] [Nonempty Out]

/-- The two children of a uniform pair are independent and uniform. -/
private theorem law_children (b : F2) : (law fun u : F2 → State => (u (b + 1), u b)) = unif (State × State) :=
  law_bijective <| Function.bijective_iff_has_inverse.2 ⟨fun p c => if c = b then p.2 else p.1,
    fun u => funext fun c => by
      by_cases h : c = b
      · simp [h]
      · simp [h, F2.add_one_eq_of_ne h],
    fun p => Prod.ext (ite_eq_right (succ_ne_self b)) (ite_eq_left rfl)⟩

/-- One more level costs one more step of the same size. -/
private theorem add_level {μ ν π : Law X} {A : Budget} {S C : ℕ} (first : μ ≈[S, C * A.ε] ν)
    (rest : ν ≈[S, ((d + 1) * C : ℕ) * A.ε] π) : μ ≈[S, ((d + 1 + 1) * C : ℕ) * A.ε] π :=
  (first.trans rest).mono le_rfl (le_of_eq (by push_cast; ring))

/-- `P` is a tree of keys. Its two maps are small generators. -/
structure TreeProgram.Generates (P : TreeProgram State Out) (A : Budget) (i j : ℕ) : Prop where
  short : AtMost A.size i (len State)
  next_small : Small A.size i P.next
  out_small : Small A.size i P.out
  next : law P.next ∼[A, j] unif _
  out : law P.out ∼[A, j] unif _

theorem TreeProgram.Generates.intro {A : Budget} (next_small : Small A.size i P.next) (out_small : Small A.size j P.out)
    (next : law P.next ∼[A, k] unif _) (out : law P.out ∼[A, l] unif _)
    (short : AtMost A.size c (len State) := by small) : P.Generates A (i + j + c) (k + l) :=
  ⟨short.mono (by omega), next_small.mono (by omega), out_small.mono (by omega), next.mono (by omega), out.mono (by omega)⟩

private theorem punctured_of_small {A : Budget} (h : P.Generates A i j) (depth : AtMost A.size k (d + 1))
    (reduction : ∀ n ≤ d, ∀ (b : F2) (z : Str n), Small A.size l fun u : F2 → State =>
      (u (b + 1), P.coPath (u b) z, P.value (u b) z)) (z : Str d) :
    (law fun a => (P.coPath a z, P.value a z)) ∼[A, k + (l + j + 1)] unif _ := by
  refine .intro (.mono ⟨le_rfl⟩ (Nat.le_add_left _ k)) (depth.mul ⟨le_rfl⟩) fun margin S size => ?_
  clear depth
  induction d with
  | zero =>
    have empty : Function.Bijective fun o : Out => ((default : Fin 0 → State), o) := (Equiv.uniqueProd Out _).symm.bijective
    rw [← law_bijective empty, law_congr fun a => congrArg (·, P.value a z) (Subsingleton.elim (P.coPath a z) default)]
    simpa [TreeProgram.value] using ((h.out.mono (k := l + j + 1) (by omega)).indist (by omega) S size).map_proj
      ((IsProj.const (default : Fin 0 → State)).prodMk .id)
  | succ d ih =>
    obtain ⟨b, z, rfl⟩ : ∃ b z', z = Fin.cons b z' := ⟨_, _, (Fin.cons_self_tail z).symm⟩
    let join (p : State × (Fin d → State) × Out) : (Fin (d + 1) → State) × Out := (Fin.cons p.1 p.2.1, p.2.2)
    have proj : IsProj join := (IsProj.id.fst.cons IsProj.id.snd.fst).prodMk IsProj.id.snd.snd
    have uniform : law join = unif _ :=
      law_bijective ((Equiv.prodAssoc ..).symm.trans ((Fin.consEquiv fun _ => State).prodCongr (.refl Out))).bijective
    have first := (h.next.map _ (reduction d d.le_succ b z)).indist (by omega) S size
    have rest := (ih (fun n hn => reduction n (by omega)) z).prod_right (unif State)
    rw [unif_map, law_comp (law_children b) fun p => (p.1, P.coPath p.2 z, P.value p.2 z), law_prod] at first
    rw [unif_prod_unif] at rest
    simp only [← uniform, TreeProgram.coPath_cons, TreeProgram.value_cons]
    exact (add_level first rest).map_proj proj

/-- **Lemma 8.5.** The sibling states and the value at a leaf look uniform together. -/
theorem punctured_alike : ∃ e, ∀ {State Out : Type} [Bits State] [Finite State] [Nonempty State] [Bits Out] [Finite Out]
    [Nonempty Out] {A : Budget} {P : TreeProgram State Out} {d : ℕ}, P.Generates A i j → AtMost A.size k d →
      ∀ z : Str d, (law fun a => (P.coPath a z, P.value a z)) ∼[A, e] unif _ :=
  ⟨_, fun h depth => punctured_of_small h (by small) (by small)⟩

private theorem table_of_small {A : Budget} (h : P.Generates A i j) (leaves : AtMost A.size k (2 * 2 ^ d))
    (reduction : ∀ n ≤ d, Small A.size l fun (u : F2 → State) (b : F2) (z : Str n) => P.value (u b) z) :
    (law fun a (z : Str d) => P.value a z) ∼[A, k + (l + j + 1)] unif _ := by
  refine .intro (.mono ⟨le_rfl⟩ (Nat.le_add_left _ k)) (leaves.mul ⟨le_rfl⟩) fun margin S size => ?_
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ((A.size + 2) ^ (l + j + 1) : ℕ) * A.ε := ⟨_, rfl⟩
  have out := (h.out.mono (k := l + j + 1) (by omega)).indist (by omega) S size
  rw [Nat.cast_mul, mul_assoc]
  rw [← hδ] at out ⊢
  refine Indist.mono (ε := (2 * 2 ^ d - 1) * δ) ?_ le_rfl (by push_cast; linarith [out.nonneg])
  clear leaves
  induction d with
  | zero =>
    have single : Function.Bijective fun (o : Out) (_ : Str 0) => o := (Equiv.funUnique (Str 0) Out).symm.bijective
    rw [← law_bijective single]
    simpa [TreeProgram.value] using (out.map_proj (f := fun o (_ : Str 0) => o) (.pi fun _ => .id)).mono le_rfl
      (show δ ≤ (2 * 2 ^ 0 - 1) * δ by norm_num)
  | succ d ih =>
    let join (t : F2 → Str d → Out) (z : Str (d + 1)) : Out := t (z 0) (Fin.tail z)
    have proj : IsProj join := .pi fun z => (IsProj.apply (Fin.tail z)).comp (IsProj.apply (z 0))
    have uniform : law join = unif _ :=
      law_bijective ((Equiv.curry ..).symm.trans ((Fin.consEquiv fun _ => F2).arrowCongr (.refl Out))).bijective
    have first := (h.next.map _ (reduction d d.le_succ)).indist (by omega) S size
    have rest := (ih fun n hn => reduction n (by omega)).iid F2
    rw [unif_map, law_pi_eq_pi fun (_ : F2) a (z : Str d) => P.value a z, ← hδ] at first
    rw [← unif_fun] at rest
    rw [← uniform, law_congr (Y := fun a => join fun b z => P.value (P.next a b) z) fun a => funext fun z => by
      simp only [join, ← TreeProgram.value_cons, Fin.cons_self_tail]]
    exact ((first.trans rest).map_proj proj).mono le_rfl (le_of_eq (by simp; ring))

/-- **Lemma 7.10.** If there are few leaves, then the table of all values looks uniform. -/
theorem table_alike : ∃ e, ∀ {State Out : Type} [Bits State] [Finite State] [Nonempty State] [Bits Out] [Finite Out]
    [Nonempty Out] {A : Budget} {P : TreeProgram State Out} {d : ℕ}, P.Generates A i j → AtMost A.size k (2 ^ d) →
      (law fun a (z : Str d) => P.value a z) ∼[A, e] unif _ :=
  ⟨_, fun h leaves => table_of_small h (by small) fun n le =>
    have few := leaves.of_le (Nat.pow_le_pow_right two_pos le)
    have depth := few.of_le n.lt_two_pow_self.le
    by small⟩

end PathHiding
