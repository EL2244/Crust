import WhiteBox.Cipher.Time
import WhiteBox.Lattice.Binary
import WhiteBox.Lattice.Reduction

/-!
# The cipher, the compiler and the reduction take polynomial time

The moduli are superpolynomial, so all residues are computed in binary, which the shared library calls `BTime`.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {σ : α → Sizes}

/-- The sizes are computed in unary. -/
structure PSizes (e : α → Tree) (σ : α → Sizes) : Prop where
  d : PTime e fun a => (σ a).d
  b : PTime e fun a => (σ a).b
  N : PTime e fun a => (σ a).N

attribute [ptime] PSizes.d PSizes.b PSizes.N

theorem PSizes.pull (hσ : PSizes e σ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PSizes e' fun a => σ (φ a) :=
  ⟨hσ.d.pull φ hφ, hσ.b.pull φ hφ, hσ.N.pull φ hφ⟩

section
variable {n : α → ℕ} {i : ∀ a, Fin (n a)} {x : ∀ a, Str (n a)} (hn : PTime e n) (hi : PTime e i)
include hn hi

@[ptime] theorem ptime_cycleRange : PTime e fun a => (i a).cycleRange :=
  .equiv <| .lam (.fin hn) <| show PTime (ext e fun a => Fin (n a)) fun j => ((i j.1).cycleRange j.2).val by
    simp only [val_cycleRange]; ptime

@[ptime] theorem ptime_toFront (hx : PTime e x) : PTime e fun a => toFront (i a) (x a) :=
  show PTime e fun a j => x a ((i a).cycleRange.symm j) by ptime

@[ptime] theorem ptime_toFront_symm (hx : PTime e x) : PTime e fun a => (toFront (i a)).symm (x a) :=
  show PTime e fun a j => x a ((i a).cycleRange j) by ptime

end

@[ptime] theorem btime_sign {q : α → ℕ} [∀ a, NeZero (q a)] {h : α → Fin 2} (hq : BTime e q) (hh : PTime e h) :
    BTime e fun a => (sign (h a) : ZMod (q a)) := .ite (.eq hh (.const 0)) (.oneZMod hq) (.negZMod hq (.oneZMod hq))

variable (hσ : PSizes e σ) {h : α → Fin 2} {s : ∀ a, Spot (σ a)} {ρ₀ : ∀ a, PublicCoins (σ a)} {k : ∀ a, Key (σ a).params}
  {v : ∀ a, Block (σ a).params} {x : ∀ a, State (σ a)} {w : ∀ a, Words (σ a) (Fin (σ a).d)} {m : α → ℕ}
  {u : ∀ a, Fin (σ a).d → ZMod (σ a).Q}
include hσ

/-! ## Numbers -/

@[ptime] theorem ptime_M : PTime e fun a => (σ a).M := by unfold Sizes.M; ptime

@[ptime] theorem ptime_length : PTime e fun a => (σ a).length := by unfold Sizes.length; ptime

@[ptime] theorem btime_q (hh : PTime e h) : BTime e fun a => (σ a).q (h a) :=
  (BTime.powNat (.const 2) hσ.b).subNat hh.finVal.btime

@[ptime] theorem btime_Q : BTime e fun a => (σ a).Q := (btime_q hσ (.const 0)).mulNat (btime_q hσ (.const 1))

@[ptime] theorem btime_reduce {z : ∀ a, ZMod (σ a).Q} (hh : PTime e h) (hz : BTime e z) :
    BTime e fun a => reduce (h a) (z a) := (BTime.natCastZMod (btime_q hσ hh) hz.zmodVal).congr fun _ => reduce_eq ..

/-! ## The cipher -/

@[ptime] theorem ptime_spot (hs : PTime e s) : PTime e fun a => spot (s a) :=
  show PTime e fun a => finProdFinEquiv ((s a).1, finProdFinEquiv (s a).2) by ptime

@[ptime] theorem ptime_spot_symm {i : ∀ a, Fin (σ a).M} (hi : PTime e i) : PTime e fun a => spot.symm (i a) :=
  have split := PTime.finProdFinEquiv_symm (m := fun _ => 2) (hσ.d.mulNat hσ.b) hi
  split.fst.pair (.finProdFinEquiv_symm hσ.b split.snd)

@[ptime] theorem ptime_table {t : ∀ a, Fin 2 × Spot (σ a)} (ht : PTime e t) : PTime e fun a => table (t a) :=
  .finProdFinEquiv (ptime_M hσ) (ht.fst.pair (ptime_spot hσ ht.snd))

@[ptime] theorem ptime_table_symm {ℓ : ∀ a, Fin (2 * (σ a).M)} (hℓ : PTime e ℓ) : PTime e fun a => table.symm (ℓ a) :=
  have split := PTime.finProdFinEquiv_symm (m := fun _ => 2) (ptime_M hσ) hℓ
  split.fst.pair (ptime_spot_symm hσ split.snd)

@[ptime] theorem PSizes.params : PParams e fun a => (σ a).params :=
  ⟨hσ.b.addNat (hσ.N.addNat (ptime_M hσ)), (PTime.const 2).mulNat (ptime_M hσ), .const 2, hσ.b, .const 0,
    ptime_operation (e := ext e fun a => Fin (2 * (σ a).M) × Str (σ a).b × Str (σ a).b) (fun x => (σ x.1).b_pos)
      (ptime_table_symm (hσ.pull _ ptree_ext) PTime.var.fst).fst PTime.var.snd.fst PTime.var.snd.snd⟩

@[ptime] theorem ptime_pack (hx : PTime e x) : PTime e fun a => pack (x a) := by simp only [pack, Equiv.coe_fn_mk]; ptime

@[ptime] theorem ptime_pack_symm (hv : PTime e v) : PTime e fun a => pack.symm (v a) := by
  simp only [pack, Equiv.coe_fn_symm_mk]; ptime

@[ptime] theorem btime_hash {r : ∀ a, Str (σ a).N} {j : ∀ a, Fin (σ a).d} (hρ : PTime e ρ₀) (hr : PTime e r)
    (hj : PTime e j) : BTime e fun a => hash (readMatrix (ρ₀ a)) (r a) (j a) := by
  unfold hash subsetSum readMatrix readVector; ptime [btime_bit]

@[ptime] theorem ptime_shift (hu : BTime (ext e fun a => Fin (σ a).d) fun j => u j.1 j.2) (hm : PTime e m) (hw : PTime e w) :
    PTime e fun a => shift (u a) (m a) (w a) := by unfold shift; ptime

@[ptime] theorem ptime_address (hu : BTime (ext e fun a => Fin (σ a).d) fun j => u j.1 j.2) (hw : PTime e w) (hh : PTime e h)
    (hs : PTime e s) : PTime e fun a => address (u a) (w a) (h a) (s a) := by unfold address; ptime

@[ptime] theorem ptime_stage (hm : PTime e m) : PTime e fun a => stage (σ a) (m a) := by unfold stage; ptime

@[ptime] theorem ptime_layout (hρ : PTime e ρ₀) (hm : PTime e m) (hx : PTime e x) :
    PTime e fun a => layout (readMatrix (ρ₀ a)) (m a) (x a) := by
  simp only [layout, Equiv.trans_apply, advance, Equiv.coe_fn_mk]
  exact ptime_toFront hσ.params.n (ptime_stage hσ hm).snd (ptime_pack hσ (by ptime))

@[ptime] theorem ptime_layout_symm (hρ : PTime e ρ₀) (hm : PTime e m) (hv : PTime e v) :
    PTime e fun a => (layout (readMatrix (ρ₀ a)) (m a)).symm (v a) := by
  have back {x : ∀ a, State (σ a)} (hx : PTime e x) :
      PTime e fun a => (advance (readMatrix (ρ₀ a)) (stage (σ a) (m a)).1).symm (x a) := by
    simp only [advance, Equiv.coe_fn_symm_mk]; ptime
  exact back (ptime_pack_symm hσ (ptime_toFront_symm hσ.params.n (ptime_stage hσ hm).snd hv))

/-! ## The compiler -/

@[ptime] theorem ptime_publish {p : ∀ a, Fin (σ a).N → ZMod (σ a).Q} {T : ∀ a, Residues (σ a) (Spot (σ a) × F2)}
    (hρ : PTime e ρ₀) (hp : BTime (ext e fun a => Fin (σ a).N) fun i => p i.1 i.2)
    (hT : BTime (ext (ext e fun _ => Fin 2) fun h => Spot (σ h.1) × F2) fun i => T i.1.1 i.1.2 i.2) :
    PTime e fun a => publish (ρ₀ a) (p a) (T a) := by
  have words : PTime e fun a => toWords (T a) := by unfold toWords; ptime
  unfold publish writeVector writeTables; ptime

theorem ptime_compile {seed : ∀ a, Seed (σ a)} (hρ : PTime e ρ₀) (hk : PTime e k) (hs : PTime e seed) :
    PTime e fun a => compile (ρ₀ a) (k a) (seed a).secret := by
  have := hσ.params
  refine ptime_publish hσ hρ ?_ ?_ <;>
    simp only [Pi.add_apply, masks, withSum, slope, residues, readMatrix, readVector, dotProduct] <;>
    ptime [btime_bit, PTime.btimeInt]

theorem ptime_run {W : ∀ a, Str (σ a).length} (hW : PTime e W) (hv : PTime e v) : PTime e fun a => run (W a) (v a) := by
  have state {x : ∀ a, State (σ a)} (hx : PTime e x) : PTime e fun a =>
      program (readMatrix (left (W a))) (readVector (left (right (W a)))) (readTables (right (right (W a)))) (x a) := by
    simp only [program, programPass, subsetSum, readVector, readTables, residues]
    ptime [btime_bit]
  exact ptime_pack hσ (state (ptime_pack_symm hσ hv))

theorem psample_seedLaw {χ : α → Law ℤ} (hχ : PSample e χ) : PSample e fun a => seedLaw (σ a) (χ a) := by
  unfold seedLaw; ptime

/-- The compiler, its rounds and its programs take polynomial time. -/
theorem pgenerator_compiler {r : α → ℕ} {seed : ∀ a, Str (r a) → Seed (σ a)} (hr : PTime e r)
    (hs : PTime (ext e fun a => Str (r a)) fun ρ => seed ρ.1 ρ.2) (π : Power) :
    PGenerator e (fun a => compiler (seed a)) π where
  params := hσ.params
  r₀ := by dsimp only; ptime
  r₁ := hr
  length := ptime_length hσ
  timeKey := .of_ptime PTime.var.snd.fst
  timePub := .of_ptime <| ptime_compile (hσ.pull _ ptree_ext) PTime.var.fst PTime.var.snd.fst <|
    hs.pull (fun x : Σ a, (compiler (seed a)).Coins => ⟨x.1, x.2.2.2⟩) (ptree_ext.node PTime.var.snd.snd)
  timeRound := .of_ptime (by dsimp only [rounds]; ptime)
  timeInverse := .of_ptime (by dsimp only [inverseRounds]; ptime)
  timeProgram := .of_ptime (ptime_run (hσ.pull _ ptree_ext) PTime.var.fst PTime.var.snd)

/-! ## The reduction -/

variable {T' : ∀ a, Words (σ a) (Spot (σ a) × F2)}

@[ptime] theorem ptime_simulate {A : ∀ a, Fin ((σ a).N + 1) → Fin (σ a).d → ZMod (σ a).Q}
    {y : ∀ a, Fin ((σ a).N + 1) → ZMod (σ a).Q} {x : ∀ a, Words (σ a) (Spot (σ a))}
    (hA : BTime (ext e fun a => Fin ((σ a).N + 1) × Fin (σ a).d) fun i => A i.1 i.2.1 i.2.2)
    (hy : BTime (ext e fun a => Fin ((σ a).N + 1)) fun i => y i.1 i.2) (hw : PTime e w) (hx : PTime e x) (hT : PTime e T') :
    PTime e fun a => simulate (A a) (y a) (residues (w a), residues (x a), residues (T' a)) := by
  have := hσ.params
  have words : PTime e fun a => toWords (residues (w a)) := by unfold toWords residues; ptime
  simp only [simulate, toWords, residues, withSum, writeMatrix, writeVector]
  unfold addresses
  ptime
  unfold residues
  ptime

@[ptime] theorem btime_extract {j : ∀ a, Fin (σ a).d} (hT : PTime e T') (hk : PTime e k) (hj : PTime e j) :
    BTime e fun a => extract (residues (T' a)) (k a) (j a) := by
  have := hσ.params
  simp only [extract, lift_eq, residues]
  ptime

/-- The solver runs the adversary once, between two computations in polynomial time. -/
theorem sample_solver {π : Power} {A : ∀ a, View (σ a) → Law (Key (σ a).params)} (le : ∀ a, m a ≤ (σ a).d)
    {x : ∀ a, BinarySamples (σ a).Q ((σ a).N + 1) (m a)} (hA : Sample (ext e fun a => View (σ a)) (fun x => A x.1 x.2) π)
    (hm : PTime e m) (hx : PTime e x) : Sample e (fun a => onDigits (le a) (solver (fairChoices _) (A a)) (x a)) π := by
  have := hσ.params
  simp only [onDigits, solver, fairChoices, Law.prod_bind, law_bind, Law.bind_map, Law.map_map]
  relative

end WhiteBox.Lattice
