import ShannonKEM.Background.Circuits.Elimination
import ShannonKEM.Quantum.Solver.Affine
import ShannonKEM.Quantum.Solver.BlockMixing
import ShannonKEM.Quantum.Solver.Circuits
import ShannonKEM.Quantum.Solver.Trial
/-!
# The gates of one trial

Selecting the columns, Gaussian elimination, forming the test's vectors and handing out their spare bits
each take a few times `n³` gates. There are fewer than 2^19 columns and 2^18 rows. The rows are recombined
afterwards, by each run for itself.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum Bridge
variable {X ι α β γ ρ J ν Λ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ρ] [Fintype J]
  [Fintype ν] [Fintype Λ] {a : X → Bits ι}

/-- Each column finds a pivot in the rows `ρ`, unless it vanishes on all of them. -/
theorem elimination_works : (unif (α → Bits (α ⊕ ρ))).pr
    (fun P => ¬ ∀ u, sys.G P (elements α) (combine u P) = u ⧺ (0 : Bits ρ)) ≤
      Fintype.card α / 2 ^ Fintype.card ρ := by
  classical
  have same (u : Bits α) (C : α → Bits (α ⊕ ρ)) : combine u C = comb u C :=
    funext fun i => (combine_apply u C i).trans (dotProduct_comm _ _)
  have bound := (Rat.cast_le (K := ℝ)).2 (sys_ok (ρ' := ρ) (elements α) enum_spec.1)
  rw [cast_Pr, length_elements, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at bound
  push_cast at bound
  rw [one_div_pow, mul_one_div] at bound
  refine le_trans ?_ bound
  refine (unif _).pr_mono fun P fails units => fails fun u => ?_
  rw [same, ShannonKEM.Step.G_comb, ← same, funext fun a => units a (enum_spec.2 a)]
  funext i
  rw [combine_apply]
  rcases i with b | r
  · exact Eq.trans (congrArg (· ⬝ᵥ u) (funext fun a => by simp [unit, eq_comm])) (dot_unit b u)
  · exact (dotProduct_comm _ _).trans (dot_zero fun a => by simp [unit])

variable (α ρ) in
/-- The elimination of the classical solver. -/
def gauss : Elimination α ρ where
  apply P := AddMonoidHom.mk' (sys.G P (elements α)) fun x y => by
    have two (x y : Bits (α ⊕ ρ)) : comb (fun _ => 1) (fun b : Bool => if b then x else y) = x + y :=
      funext fun i => (dotProduct_comm _ _).trans <|
        (combine_apply (fun _ => 1) (fun b : Bool => if b then x else y) i).symm.trans
          (by simp [combine])
    rw [← two, ShannonKEM.Step.G_comb, ← two]
    simp only [apply_ite (sys.G P (elements α))]
  injective P := sys_inj P (elements α)
  fail := Fintype.card α / 2 ^ Fintype.card ρ
  works := elimination_works

/-- The entries of a matrix, as wires. -/
abbrev entries (M : X → J → Bits ρ) (x : X) : Bits (J × ρ) := fun p => M x p.1 p.2

/-- A matrix each of whose entries is an inner product, and one gate more. -/
theorem computes_entries {M : X → J → Bits ρ} (columns : Fintype.card J ≤ 2 ^ 19)
    (rows : Fintype.card ρ ≤ 2 ^ 18) (h : ∀ j i, C1 (2 ^ 20) (vec a) fun x => M x j i) :
    Computes (2 ^ 57) a (entries M) :=
  .of_bits (fun p => h p.1 p.2) (by have := Nat.mul_le_mul columns rows; rw [Fintype.card_prod]; omega)

omit [Fintype ρ] in
theorem add_combine_cost {W : Wires X} {c : X → Bit} {z : X → Bits J} {C : X → J → Bits ρ} {i : ρ}
    (few : Fintype.card J < 2 ^ 19) (hc : Has W c) (hz : ∀ j, Has W fun x => z x j)
    (hC : ∀ j, Has W fun x => C x j i) : C1 (2 ^ 20) W fun x => c x + combine (z x) (C x) i := by
  simp only [combine_apply]
  exact (C1.op (n := 0) (· + ·) hc.c1 (C1.dot (x := fun x j => C x j i) (y := z) hC hz)).le
    (by rw [Nat.card_eq_fintype_card]; omega)

theorem computes_elimination (M : X → α ⊕ J → Bits (α ⊕ ρ)) (columns : Fintype.card (α ⊕ J) ≤ 2 ^ 19)
    (rows : Fintype.card (α ⊕ ρ) < 2 ^ 18) :
    Computes (2 ^ 58) (entries M) (entries fun x j => (gauss α ρ).apply (M x ∘ inl) (M x (inr j))) := by
  refine Cost.le (Cost.out (ShannonKEM.Step.cost sys (fun V a b => sys_cost V a b) (M := M) inl
    (fun j i => wire (entries M) (j, i)) (elements α)) ?_) ?_
  · rintro _ ⟨⟨j, i⟩, rfl⟩
    exact .inl ⟨inr j, i, rfl⟩
  · rw [length_elements]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit] at columns rows ⊢
    exact le_trans (Nat.mul_le_mul (show _ ≤ 2 ^ 18 by omega) (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul (show _ ≤ 2 ^ 18 by omega) (show _ ≤ 2 ^ 19 + 3 by omega))
        (show _ ≤ 2 ^ 19 by omega))
      (Nat.mul_le_mul columns (show _ ≤ 2 ^ 20 by omega)))) (by norm_num)

/-- The selected columns and the syndrome after the elimination, given the instance and the selection. -/
theorem computes_reduced {σ : X → α ⊕ J → ν} {H : X → ν → Bits (α ⊕ ρ)} {s : X → Bits (α ⊕ ρ)}
    (hσ : ∀ b j, Has (vec a) fun x => bit (j = σ x b)) (hH : ∀ j i, Has (vec a) fun x => H x j i)
    (hs : ∀ i, Has (vec a) fun x => s x i) (columns : Fintype.card ν < 2 ^ 19)
    (wide : Fintype.card (α ⊕ Option J) ≤ 2 ^ 19) (rows : Fintype.card (α ⊕ ρ) < 2 ^ 18) :
    Computes (3 * 2 ^ 57) a (entries fun x (o : Option J) =>
      (gauss α ρ).apply (H x ∘ σ x ∘ inl) (o.elim (s x) (H x ∘ σ x ∘ inr))) := by
  classical
  let M (x : X) : α ⊕ Option J → Bits (α ⊕ ρ) :=
    H x ∘ σ x ∘ inl ⧺ fun o => o.elim (s x) (H x ∘ σ x ∘ inr)
  have column (b : α ⊕ J) (i) : C1 (2 ^ 20) (vec a) fun x => H x (σ x b) i :=
    (add_combine_cost (z := fun x j => bit (j = σ x b)) (C := H) (i := i) columns (Has.const 0)
      (hσ b) (hH · i)).congr fun x => by
        simp [combine_apply, dotProduct, bit]
  have select : Computes (2 ^ 57) a (entries M) := computes_entries wide rows.le fun
    | inl b, i => column (inl b) i
    | inr (some j), i => column (inr j) i
    | inr none, i => (hs i).c1
  exact Cost.le (select.trans (computes_elimination M wide rows)) (by norm_num)

/-- **Recombining can be left to the runs.** The solver forms the test's vectors with their spare rows
still attached. A run that recombines them sees the same as if the solver had recombined the matrix. -/
theorem exists_mixed_input {B : Type} {w width : ℕ} [NeZero width] (place : B → Λ × (α ⊕ β))
    {position : α ⊕ β → ℕ} (distinct : Function.Injective position)
    (blocks : ∀ i, position i / width < min w 256) (spare : 0 < w ∧ Fintype.card γ ≤ w ∧ w ≤ 2 ^ 10)
    {V : (J → Bits (α ⊕ β)) → Λ → Bits (α ⊕ β)} (affine : ∀ l, Affine (V · l))
    (narrow : Fintype.card J < 2 ^ 19) (rows : Fintype.card (α ⊕ β) ≤ 2 ^ 18)
    (outputs : Fintype.card Λ ≤ 2 ^ 19) :
    ∃ (mixer : Mixer γ (α ⊕ β)) (input : (J → Bits (α ⊕ β ⊕ γ)) → Bits (B ⊕ (Λ × Fin 256) × Fin w)),
      (∀ (X : Type) (N : X → _), Computes (2 ^ 58) (entries N) fun x => input (N x)) ∧ ∀ test N,
      mixed (fun b => cellOf width (place b).1 (position (place b).2)) w test (input N) =
        mixer.law.ex fun L => test fun b => V (fun j => mix L (N j)) (place b).1 (place b).2 := by
  have : NeZero w := ⟨spare.1.ne'⟩
  let block (i : α ⊕ β) : Fin w := .ofNat w (Fin.ofNat 256 (position i / width))
  have block_eq (i) : (block i).1 = position i / width := by
    have := blocks i
    show position i / width % 256 % w = _
    rw [Nat.mod_eq_of_lt (a := position i / width) (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨table, mixer, drawn⟩ := exists_blockMixer spare.1 spare.2.1 block
    (fun i => Fin.ofNat width (position i)) fun i i' high low => distinct (by
      have low : position i % width = position i' % width := congrArg Fin.val low
      rw [← Nat.div_add_mod (position i) width, ← block_eq, high, block_eq, low, Nat.div_add_mod])
  choose constant z hV using affine
  let vector (N : J → Bits (α ⊕ β ⊕ γ)) (l : Λ) : Bits (α ⊕ β) :=
    constant l + combine (z l) fun j => N j ∘ inl ⧺ N j ∘ inr ∘ inl
  let tail (N : J → Bits (α ⊕ β ⊕ γ)) (l : Λ) : Bits γ := combine (z l) fun j => N j ∘ inr ∘ inr
  refine ⟨mixer, fun N => (fun b => vector N (place b).1 (place b).2) ⧺
    fun p => combine (tail N p.1.1) (table (.ofNat w p.1.2)) p.2, fun X N => ?_, fun test N => ?_⟩
  · have vectors : Computes (2 ^ 57) (entries N) (entries fun x => vector (N x)) :=
      computes_entries outputs rows fun l i =>
        add_combine_cost (z := fun _ => z l) (C := fun x j => N x j ∘ inl ⧺ N x j ∘ inr ∘ inl) narrow
          (Has.const (constant l i)) (fun _ => Has.const _) fun j => by
            rcases i with i | i
            exacts [wire (entries N) (j, inl i), wire (entries N) (j, inr (inl i))]
    have tails : Computes (2 ^ 49) (entries N) (entries fun x => tail (N x)) :=
      .of_bits (fun p => (add_combine_cost (z := fun _ => z p.1) (C := fun x j => N x j ∘ inr ∘ inr)
        (i := p.2) narrow (Has.const 0) (fun _ => Has.const _)
        fun j => wire (entries N) (j, inr (inr p.2))).congr fun _ => zero_add _)
        (by have := Nat.mul_le_mul outputs (spare.2.1.trans spare.2.2); rw [Fintype.card_prod]; omega)
    have products (T : X → Λ → Bits γ) : Computes (2 ^ 49) (entries T)
        fun x (p : (Λ × Fin 256) × Fin w) => combine (T x p.1.1) (table (.ofNat w p.1.2)) p.2 := by
      simp only [combine_apply]
      refine .of_bits (n := 2 ^ 11) (fun p => (C1.dot (x := fun _ g => table (.ofNat w p.1.2) g p.2)
        (y := (T · p.1.1)) (fun _ => Has.const _) fun g => wire (entries T) (p.1.1, g)).le
          (by rw [Nat.card_eq_fintype_card]; omega)) ?_
      have := Nat.mul_le_mul (Nat.mul_le_mul_right 256 outputs) spare.2.2
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega
    exact Cost.le ((vectors.trans (.wires _ place)).append (tails.trans (products _))) (by norm_num)
  · rw [drawn]
    refine (unif _).ex_congr fun Θ => congrArg test (funext fun b => ?_)
    have linear (L : γ → Bits (α ⊕ β)) (l : Λ) :
        V (fun j => mix L (N j)) l = vector N l + combine (tail N l) L := by
      have columns := map_combine (AddMonoidHom.mk' (combine · L) fun _ _ => combine_add ..) (z l)
        fun j => N j ∘ inr ∘ inr
      refine (hV l _).trans (Eq.trans (congrArg _ ?_) (add_assoc ..).symm)
      refine Eq.trans ?_ (Finset.sum_add_distrib.trans (congrArg _ columns.symm))
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    have row (θ : Bits (Fin w)) (s : Bits γ) (T : γ → Bits (Fin w)) :
        θ ⬝ᵥ combine s T = (fun g => θ ⬝ᵥ T g) ⬝ᵥ s :=
      (congrFun (map_combine (AddMonoidHom.mk' (fun v (_ : Unit) => θ ⬝ᵥ v)
        fun u v => funext fun _ => dotProduct_add θ u v) s T) ()).trans
        (combine_apply ..)
    simp only [linear, Sum.elim_inl, Sum.elim_inr, cellOf, block]
    rw [Pi.add_apply (vector N _), row, combine_apply]

end ShannonKEM.KEM.Solver
