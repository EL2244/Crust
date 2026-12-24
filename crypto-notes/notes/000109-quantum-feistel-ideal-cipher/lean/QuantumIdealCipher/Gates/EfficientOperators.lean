import QuantumIdealCipher.Gates.Written

/-! # Efficient operators

The rules of this file build efficient operators without any mention of qubits or circuits. They start from classical
reversible computations, single gates and queries, and go on by products, tensor products, loops and restrictions.

All the bookkeeping is done by changes of format. For instance, a gate is applied by moving its data to the first
qubits. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker
variable {α : Type} {e : α → Complexity.Tree} {F Z Z' Y Y' R ι : α → Type}
  [∀ a, Coded (Z a)] [∀ a, Coded (Z' a)] [∀ a, Fintype (Z' a)]

/-- A circuit that is written in polynomial time applies `U a f` with the given number of queries to the gate `O a f`,
beside any other data. It has no T gates, and it has Hadamard gates only if `quantum` holds. -/
structure EfficientOp (e : α → Complexity.Tree) (O : ∀ a, F a → QGate) (quantum : Prop)
    (U : ∀ a, F a → Matrix (Z' a) (Z a) ℂ) (queries : α → ℕ) : Prop where
  input : Stored e Z
  output : Stored e Z'
  beside : ∀ (R : α → Type) [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)], Stored e R →
    Written e O quantum (fun _ z => encode z) (fun _ z => encode z) (fun a f => U a f ⊗ₖ (1 : Op (R a))) queries

namespace EfficientOp
variable {O : ∀ a, F a → QGate} {quantum : Prop} {U V : ∀ a, F a → Matrix (Z' a) (Z a) ℂ} {q q' : α → ℕ}

/-! ## One operator after another -/

theorem congr (h : EfficientOp e O quantum U q) (same : ∀ a f, V a f = U a f) (count : ∀ a, q' a = q a) :
    EfficientOp e O quantum V q' := by
  rwa [funext₂ same, funext count]

/-- First `U`, then `U'`. -/
theorem comp [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)] {U' : ∀ a, F a → Matrix (Y a) (Z' a) ℂ}
    (h : EfficientOp e O quantum U q) (h' : EfficientOp e O quantum U' q') :
    EfficientOp e O quantum (fun a f => U' a f * U a f) fun a => q a + q' a := by
  refine ⟨h.input, h'.output, fun R _ _ _ hR => ?_⟩
  refine ((h.beside R hR).comp (h'.beside R hR)).congr (fun _ _ => ?_) fun _ => rfl
  rw [← mul_kronecker_mul, Matrix.mul_one]

/-- A choice that depends only on the parameters. -/
theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (h : EfficientOp e O quantum U q)
    (h' : EfficientOp e O quantum V q') :
    EfficientOp e O quantum (fun a f => if c a then U a f else V a f) fun a => if c a then q a else q' a := by
  refine ⟨h.input, h.output, fun R _ _ _ hR => ?_⟩
  refine (Written.ite hc (h.beside R hR) (h'.beside R hR)).congr (fun _ _ => ?_) fun _ => rfl
  split_ifs <;> rfl

variable [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)]

/-- One operator for each member of a list, starting with the first. -/
theorem loop [∀ a, Coded (ι a)] {l : ∀ a, List (ι a)} {U : ∀ a, ι a → F a → Op (Z a)} {q : ∀ a, ι a → ℕ}
    (hZ : Stored e Z) (hl : PTime e l)
    (h : EfficientOp (ext e ι) (fun p => O p.1) quantum (fun p => U p.1 p.2) fun p => q p.1 p.2) :
    EfficientOp e O quantum (fun a f => (l a).foldr (fun i rest => rest * U a i f) 1)
      fun a => ((l a).map (q a)).sum := by
  refine ⟨hZ, hZ, fun R _ _ _ hR => ?_⟩
  have all := Written.loop (O := O) (inp := fun a (z : Z a × R a) => encode z)
    (U := fun a i f => U a i f ⊗ₖ (1 : Op (R a))) (q := q) hl (h.beside (fun p => R p.1) (hR.pull Sigma.fst ptree_ext))
  refine all.congr (fun a f => ?_) fun _ => rfl
  induction l a with
  | nil => exact one_kronecker_one
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, ← ih, ← mul_kronecker_mul, Matrix.mul_one]

/-! ## Classical computations, and changes of basis -/

variable [∀ a, DecidableEq (Z' a)]

/-- A classical reversible computation is a change of format. -/
theorem classical {g : ∀ a, Z a → Z' a} (hg : PEmbedding e g) (hZ : Stored e Z) (hZ' : Stored e Z') :
    EfficientOp e O quantum (fun a _ => basisMap (g a)) fun _ => 0 := by
  refine ⟨hZ, hZ', fun R _ _ _ hR => ?_⟩
  obtain ⟨code, size, hcode, hsize, applies⟩ :=
    Written.recode (O := O) (quantum := quantum) (hZ.prod hR).format ((hZ'.prod hR).format.comp hg.beside)
  refine ⟨code, size, hcode, hsize, fun a => ⟨(applies a).queries_eq, (applies a).gates, fun f N room => ?_⟩⟩
  refine Eq.trans ((applies a).carries f N room) ?_
  dsimp only
  rw [basisMap_beside, basisMap_mul_basisMap, Matrix.mul_one]
  rfl

theorem one (hZ : Stored e Z) : EfficientOp e O quantum (fun a _ => (1 : Op (Z a))) fun _ => 0 :=
  (classical .refl hZ hZ).congr (fun _ _ => basisMap_id.symm) fun _ => rfl

/-- The circuit itself, in any formats. -/
theorem written (h : EfficientOp e O quantum U q) {inp : ∀ a, Z a → List Bool} {out : ∀ a, Z' a → List Bool}
    (hi : Format e inp) (ho : Format e out) : Written e O quantum inp out U q := by
  have alone : Written e O quantum (fun _ z => encode (z, ())) (fun _ z => encode (z, ())) U q :=
    (h.beside (fun _ => Unit) (.const _)).restrict (fun _ z => (z, ())) (fun _ z => (z, ())) fun _ _ =>
      mul_basisMap_eq (fun _ _ h => (Prod.mk.inj h).1) (by simp) fun z _ _ => ⟨z.1, rfl⟩
  refine alone.reformat ?_ ?_ hi ho
  · exact (h.input.prod (.const Unit)).format.comp (.of_inverse (fun _ p => p.1) fun _ _ => rfl)
  · exact (h.output.prod (.const Unit)).format.comp (.of_inverse (fun _ p => p.1) fun _ _ => rfl)

variable [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]

/-- The restriction to a part of the basis. -/
theorem restrict [∀ a, Coded (Y' a)] [∀ a, Fintype (Y' a)] [∀ a, DecidableEq (Y' a)] (h : EfficientOp e O quantum U q)
    {i : ∀ a, Y a → Z a} {j : ∀ a, Y' a → Z' a} {V : ∀ a, F a → Matrix (Y' a) (Y a) ℂ} (hi : PEmbedding e i)
    (hj : PEmbedding e j) (hY : Stored e Y) (hY' : Stored e Y')
    (entries : ∀ a f y' y, V a f y' y = U a f (j a y') (i a y))
    (closed : ∀ a f z y, U a f z (i a y) ≠ 0 → ∃ y', j a y' = z) : EfficientOp e O quantum V q := by
  refine ⟨hY, hY', fun R _ _ _ hR => ?_⟩
  refine Written.reformat ?_ ((h.input.prod hR).format.comp hi.beside) ((h.output.prod hR).format.comp hj.beside)
    (hY.prod hR).format (hY'.prod hR).format
  refine (h.beside R hR).restrict (fun a (p : Y a × R a) => (i a p.1, p.2)) (fun a (p : Y' a × R a) => (j a p.1, p.2))
    fun a f => mul_basisMap_eq (hj.beside.injective a) (fun _ _ => by simp [entries]) fun z y ne => ?_
  obtain ⟨y', same⟩ := closed a f z.1 y.1 (left_ne_zero_of_mul ne)
  exact ⟨(y', z.2), Prod.ext same rfl⟩

/-- The same operator with its basis renamed. -/
theorem rename {U : ∀ a, F a → Op (Z a)} {V : ∀ a, F a → Op (Y a)} (h : EfficientOp e O quantum U q)
    (i : ∀ a, Y a → Z a) (back : ∀ a, Z a → Y a) (left : ∀ a y, back a (i a y) = y)
    (right : ∀ a z, i a (back a z) = z) (entries : ∀ a f y' y, V a f y' y = U a f (i a y') (i a y))
    (hY : Stored e Y := by ptime) (hi : PTime (ext e Y) fun p => i p.1 p.2 := by ptime)
    (hback : PTime (ext e Z) fun p => back p.1 p.2 := by ptime) : EfficientOp e O quantum V q :=
  have embeds : PEmbedding e i := .of_inverse back left hi hback
  h.restrict embeds embeds hY hY entries fun a _ z _ _ => ⟨_, right a z⟩

/-! ## Tensor products -/

theorem kronecker_one (h : EfficientOp e O quantum U q) (hY : Stored e Y) :
    EfficientOp e O quantum (fun a f => U a f ⊗ₖ (1 : Op (Y a))) q := by
  refine ⟨h.input.prod hY, h.output.prod hY, fun R _ _ _ hR => ?_⟩
  -- Both `Y` and `R` count as other data.
  have regrouped := (h.beside _ (hY.prod hR)).restrict (V := fun a f => U a f ⊗ₖ (1 : Op (Y a)) ⊗ₖ (1 : Op (R a)))
    (fun _ p => (p.1.1, p.1.2, p.2)) (fun _ p => (p.1.1, p.1.2, p.2)) fun a _ => by
      refine mul_basisMap_eq (Equiv.prodAssoc _ _ _).injective (fun _ _ => ?_) fun z _ _ => ⟨((z.1, z.2.1), z.2.2), rfl⟩
      rw [← one_kronecker_one (m := Y a) (n := R a)]
      exact mul_assoc ..
  refine regrouped.reformat ?_ ?_ ((h.input.prod hY).prod hR).format ((h.output.prod hY).prod hR).format
  · exact (h.input.prod (hY.prod hR)).format.comp (.on_last_two .refl)
  · exact (h.output.prod (hY.prod hR)).format.comp (.on_last_two .refl)

theorem one_kronecker (h : EfficientOp e O quantum U q) (hY : Stored e Y) :
    EfficientOp e O quantum (fun a f => (1 : Op (Y a)) ⊗ₖ U a f) q :=
  (h.kronecker_one hY).restrict (i := fun _ p => (p.2, p.1)) (j := fun _ p => (p.2, p.1))
    (.of_inverse (fun _ p => (p.2, p.1)) fun _ _ => rfl) (.of_inverse (fun _ p => (p.2, p.1)) fun _ _ => rfl)
    (hY.prod h.input) (hY.prod h.output) (fun _ _ _ _ => mul_comm ..) fun _ _ z _ _ => ⟨(z.2, z.1), rfl⟩

section Sites
variable [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {U : ∀ a, Op (Z a)}

/-- An operator on one of polynomially many registers, which is first taken out from among the others. -/
theorem at_site {i : ∀ a, ι a} (hι : Listed e ι) (hi : PTime e i)
    (h : EfficientOp e O quantum (fun a _ => U a) fun _ => 0) :
    EfficientOp e O quantum (fun a _ => Shared.Quantum.tensorPi fun j => if j = i a then U a else 1) fun _ => 0 := by
  have hZ := h.input
  have split : PEmbedding e fun a (x : ι a → Z a) => (x (i a), fun j => if j = i a then none else some (x j)) := by
    refine .of_inverse (fun _ y j => (y.2 j).getD y.1) fun a x => funext fun j => ?_
    by_cases same : j = i a <;> simp [same]
  refine (h.kronecker_one (Y := fun a => ι a → Option (Z a)) (by ptime)).restrict split split (by ptime) (by ptime)
    (fun a _ y x => ?_) fun a _ z x ne => ⟨Function.update x (i a) z.1, Prod.ext (by simp) ?_⟩
  · rw [tensorPi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i a)), ite_eq_left rfl,
      Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj), Matrix.one_apply], Finset.prod_boole]
    refine congrArg _ (@if_congr _ _ _ (_) (_) _ _ _ _ (.trans (forall_congr' fun j => ?_) funext_iff.symm) rfl rfl)
    by_cases same : j = i a <;> simp [same]
  · rw [not_not.1 (mt (one_apply_ne (α := ℂ)) (right_ne_zero_of_mul ne))]
    funext j
    by_cases same : j = i a <;> simp [same]

/-- The same operator on each of polynomially many registers, one register at a time. -/
theorem tensorPi (hι : Listed e ι) (hZ : Stored e Z)
    (h : EfficientOp (ext e ι) (fun p => O p.1) quantum (fun p _ => U p.1) fun _ => 0) :
    EfficientOp e O quantum (fun a _ => Shared.Quantum.tensorPi fun _ : ι a => U a) fun _ => 0 := by
  let site (a) (i : ι a) := Shared.Quantum.tensorPi fun j => if j = i then U a else 1
  have product (a) (l : List (ι a)) (nodup : l.Nodup) :
      (Shared.Quantum.tensorPi fun j => if j ∈ l then U a else 1) = l.foldr (fun i rest => rest * site a i) 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
      rw [List.foldr_cons, ← ih nodup, tensorPi_mul]
      refine congrArg _ (funext fun j => ?_)
      by_cases same : j = i <;> simp [same, new]
  have all := loop (O := O) (U := fun a i _ => site a i) (q := fun _ _ => 0) (by ptime) (PTime.allOf hι)
    (h.at_site (hι.pull Sigma.fst ptree_ext) PTime.var)
  exact all.congr (fun a _ => by simpa using product a _ nodup_allOf) (by simp)

end Sites

/-! ## Gates and queries -/

/-- One gate, on data that are laid out as `bits` says. -/
theorem gate (name : Option (Fin 12)) (allowed : ∀ i, name = some i → i.val < 3 ∨ i = 3 ∧ quantum)
    {w : α → ℕ} (hw : PTime e w)
    {G : ∀ a, F a → Op (Fin (w a) → Bool)} (named : ∀ a f, name.elim (O a f) (numberedGate ·) = ⟨w a, G a f⟩)
    {bits : ∀ a, Z a → Fin (w a) → Bool} (format : Format e fun a z => List.ofFn (bits a z)) (hZ : Stored e Z)
    {U : ∀ a, F a → Op (Z a)} (commutes : ∀ a f, G a f * basisMap (bits a) = basisMap (bits a) * U a f) :
    EfficientOp e O quantum U fun _ => if name = none then 1 else 0 := by
  refine ⟨hZ, hZ, fun R _ _ _ hR => ?_⟩
  have inFront := format.append hR.format
  refine Written.reformat ?_ inFront inFront (hZ.prod hR).format (hZ.prod hR).format
  exact ⟨fun a => [(name, List.range (w a))], w, by ptime, hw, fun a =>
    { queries_eq := by simp [Code.queries, List.countP_cons]
      gates := List.forall_mem_singleton.2 allowed
      carries f N room := Code.carries_front name ⟨w a, G a f⟩ (named a f) room (commutes a f) _ }⟩

end EfficientOp

section Query
variable {X A : Type} [Layout X] [Layout A] [AddCommGroup A]
  (injective : Function.Injective (Layout.bits (α := X × A))) (f : X → A)
include injective

theorem queryGate_mul [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] :
    (queryGate f).matrix * basisMap (Layout.bits (α := X × A)) = basisMap Layout.bits * standardOracle f := by
  rw [standardOracle, basisMap_mul_basisMap, basisMap_mul_basisMap]
  exact congrArg _ (funext fun p => injective.extend_apply ..)

theorem isUnitary_queryGate : IsUnitary (queryGate f).matrix := by
  refine isIsometry_basisMap (Finite.injective_iff_surjective.2 fun z => ?_)
  by_cases h : ∃ p : X × A, Layout.bits p = z
  · obtain ⟨p, rfl⟩ := h
    exact ⟨Layout.bits (p.1, p.2 - f p.1), by rw [injective.extend_apply, sub_add_cancel]⟩
  · exact ⟨z, Function.extend_apply' _ _ _ h⟩

end Query

/-- A query to `f` takes one query gate. -/
theorem EfficientOp.query [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Layout (Z a)] [∀ a, DecidableEq (Z' a)]
    [∀ a, Layout (Z' a)] [∀ a, AddCommGroup (Z' a)] {quantum : Prop} (h : PLayout e fun a => Z a × Z' a) :
    EfficientOp e (fun a (f : Z a → Z' a) => queryGate f) quantum (fun _ f => standardOracle f) fun _ => 1 :=
  .gate none nofun h.width (G := fun _ f => (queryGate f).matrix) (fun _ _ => rfl) h.format h.stored
    fun a f => queryGate_mul (h.injective a) f

end QuantumIdealCipher
