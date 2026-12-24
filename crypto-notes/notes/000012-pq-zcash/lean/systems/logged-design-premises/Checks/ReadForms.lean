import Checks.ReadBounds
import Join.KeccakGates
/-! The forms of Frame.Wits reach what the group circuit keeps only in the inputs of calls: the four entries and the 19 siblings of a read of an epoch tree,
under Keccak-p[1600, 12] on four rows a call. -/
open Finset MvPolynomial
namespace LoggedLedger.ReadForms
open TapeTheorems TapeTheorems.NodeRounds Frame
open FlatLedger.Gate hiding up St
variable {M : Type} [AddCommMonoid M] [Module F2 M]

/-- Every bit of the state f is a polynomial of degree at most d in linear forms. -/
def Has (d : ℕ) (f : M → KS) : Prop :=
  ∃ s : FlatLedger.Gate.St KI (MvPolynomial (M →ₗ[F2] F2) F2), Deg d s ∧ ∀ x, (fun a b => eval (fun l => l x) (s a b)) = f x
variable {d : ℕ} {f : M → KS}
theorem Has.cst (h : Has d f) (c : KS) : Has d fun x => f x + c := by
  obtain ⟨s, g, e⟩ := h
  exact ⟨s + fun a b => C (c a b), g.add (e := 0) (fun _ _ => (totalDegree_C _).le) d.zero_le, fun x => by funext a b; simp [← e]⟩
theorem Has.lin (h : Has d f) (L : KS →+ KS) : Has d fun x => L (f x) := by
  obtain ⟨s, g, e⟩ := h
  refine ⟨mat (fun a b j => L (unit j) a b) s, Deg.mat _ g, fun x => ?_⟩
  refine Eq.trans ?_ ((add_form L _).trans (congrArg L (e x)))
  funext a b
  simp [mat, Finset.sum_apply, mul_comm]
theorem Has.chi (h : Has d f) : Has (d + d) fun x => chiS (f x) := by
  obtain ⟨s, g, e⟩ := h
  exact ⟨chiS s, g.chi, fun x => by funext a b; simp [← e, chiS, FlatLedger.Gate.chi]⟩
theorem Has.chiInv (h : Has d f) : Has (d + (d + d)) fun x => chiInvS (f x) := by
  obtain ⟨s, g, e⟩ := h
  exact ⟨chiInvS s, g.chiInv, fun x => by funext a b; simp [← e, chiInvS, FlatLedger.Gate.chiInv, FlatLedger.Gate.chi]⟩
theorem Has.bit (h : Has d f) (le : d ≤ 4) (n : ℕ) : ∃ φ : Quartic M, ∀ x, φ.ev x = store (f x) n := by
  obtain ⟨s, g, e⟩ := h
  exact ⟨⟨_, (g _ _).trans le⟩, fun x => congrFun₂ (e x) _ _⟩
noncomputable def kA : KS ≃+ KS := ⟨kL, lin_add kOff⟩

/-- The places of one read: four rows for each call, the leaf's (0) and the nodes' (1 to 19), and a selector bit for each node. -/
structure Cells (M : Type) [AddCommMonoid M] [Module F2 M] where
  row : ℕ → ℕ → KI → ZMod 5 → M →ₗ[F2] F2
  sel : ℕ → M →ₗ[F2] F2
namespace Cells
variable (c : Cells M) (x : M)
def st (j o : ℕ) : KS := fun a b => c.row j o a b x
/-- The input of call j, one round back from its first row, and its output, two rounds on from its last. -/
noncomputable def inp (j : ℕ) : Lane := store (In kL (c.st x j 0))
noncomputable def out (j : ℕ) : Lane := store (Fw kL (rcs 3) 3 (c.st x j 3))
/-- The circuit's equations on calls and links: rows of a call meet, the last 576 bits of an input are constants, and the selector picks the half of a
node's block that is the output of the call before. -/
structure Meets (tag : ℕ → Lane) : Prop where
  call : ∀ j ≤ 19, Junction kL (rcs 3) 3 (c.st x j)
  tag : ∀ j ≤ 19, ∀ n, 1024 ≤ n → n < 1600 → c.inp x j n = tag j n
  link : ∀ j < 19, ∀ n < 512, c.inp x (j + 1) n + c.sel (j + 1) x * (c.inp x (j + 1) n + c.inp x (j + 1) (512 + n)) = c.out x j n
/-- The places can be filled at will. -/
def Free : Prop := ∀ (r : ℕ → ℕ → KS) (s : ℕ → F2), ∃ x, (∀ j ≤ 19, ∀ o ≤ 3, c.st x j o = r j o) ∧ ∀ j ≤ 19, c.sel j x = s j
theorem row_has (j o) : Has 1 fun x => c.st x j o := ⟨fun a b => X (c.row j o a b), fun _ _ => by simp, fun x => by funext a b; simp [st]⟩
theorem inp_form (j n) : ∃ φ : Quartic M, ∀ x, φ.ev x = c.inp x j n :=
  ((c.row_has j 0).chiInv.lin kA.symm.toAddMonoidHom).bit (by decide) n
theorem out_form (j n) : ∃ φ : Quartic M, ∀ x, φ.ev x = c.out x j n :=
  ((((((c.row_has j 3).cst (rcs 3 9)).lin kA.toAddMonoidHom).chi.cst (rcs 3 10)).lin kA.toAddMonoidHom).chi.cst (rcs 3 11)).bit (by decide) n
theorem sib_form (j n) : ∃ φ : Quartic M, ∀ x, φ.ev x = c.inp x (j + 1) n + c.inp x (j + 1) (512 + n) + c.out x j n := by
  obtain ⟨a, ha⟩ := c.inp_form (j + 1) n
  obtain ⟨b, hb⟩ := c.inp_form (j + 1) (512 + n)
  obtain ⟨g, hg⟩ := c.out_form j n
  exact ⟨⟨a.1 + b.1 + g.1, d_add (d_add a.2 b.2) g.2⟩, fun x => by rw [← ha, ← hb, ← hg]; simp [Quartic.ev]⟩
end Cells

/-- A block of 1,024 bits under the constants t; a node's block, from the child y, a direction and a sibling. -/
def block (b t : Lane) : KS := load fun n => if n < 1024 then b n else t n
def pair (y : Lane) (z : F2 × Lane) : Lane := fun n => if z.1 = 1 then (if n < 512 then z.2 n else y (n - 512)) else if n < 512 then y n else z.2 (n - 512)
/-- The climb from a leaf with the entries e, by Keccak-p[1600, 12]. -/
def climb (tag : ℕ → Lane) (e : Lane) (z : ℕ → F2 × Lane) : ℕ → Lane
  | 0 => store (perm 3 (block e (tag 0)))
  | j + 1 => store (perm 3 (block (pair (climb tag e z j) (z j)) (tag (j + 1))))

theorem place (a : KI) (b : ZMod 5) : 64 * (5 * a.1.val + b.val) + a.2.val < 1600 := by
  have := a.1.val_lt; have := a.2.val_lt; have := b.val_lt; omega
theorem load_store (s : KS) : load (store s) = s := by
  funext a b
  have := a.1.val_lt; have := a.2.val_lt; have := b.val_lt
  rw [load, store, show (64 * (5 * a.1.val + b.val) + a.2.val) / 320 = a.1.val by omega, show (64 * (5 * a.1.val + b.val) + a.2.val) % 64 = a.2.val by omega,
    show (64 * (5 * a.1.val + b.val) + a.2.val) / 64 % 5 = b.val by omega, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
theorem store_load (f) {n} (h : n < 1600) : store (load f) n = f n := by
  rw [store, load, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
  congr 1; omega
theorem Cells.Meets.call_eq {c : Cells M} {x tag} (h : c.Meets x tag) {j} (l : j ≤ 19) {b : Lane} (e : ∀ n < 1024, b n = c.inp x j n) :
    store (perm 3 (block b (tag j))) = c.out x j := by
  have : block b (tag j) = In kL (c.st x j 0) := (funext₂ fun a u => by
    have := place a u
    rw [block, load, load]
    split_ifs with g
    exacts [e _ g, (h.tag j l _ (by omega) this).symm]).trans (load_store _)
  rw [this, perm_eq_run (by omega), ← (call_iff _ _ 3 _ _).1 ⟨_, h.call j l, rfl, rfl⟩]; rfl

/-- **A read is given by fixed forms of degree at most 4 in its rows.** On all rows that meet the equations, the entries, directions and siblings that the
forms give climb to the last call's output; and where the places are free, every leaf and path is what the forms give on some such rows. -/
theorem read_forms (c : Cells M) : ∃ (ent : ℕ → Quartic M) (sib : ℕ → ℕ → Quartic M),
    (∀ tag x, c.Meets x tag → climb tag (fun n => (ent n).ev x) (fun j => (c.sel (j + 1) x, fun n => (sib j n).ev x)) 19 = c.out x 19) ∧
    (c.Free → ∀ (tag : ℕ → Lane) (e : Lane) (z : ℕ → F2 × Lane), ∃ x, c.Meets x tag ∧ (∀ n < 1024, (ent n).ev x = e n) ∧
      ∀ j < 19, c.sel (j + 1) x = (z j).1 ∧ ∀ n < 512, (sib j n).ev x = (z j).2 n) := by
  choose ent he using c.inp_form 0
  choose sib hs using c.sib_form
  refine ⟨ent, sib, fun tag x h => ?_, fun fr tag e z => ?_⟩
  · suffices ∀ j ≤ 19, climb tag (fun n => (ent n).ev x) (fun j => (c.sel (j + 1) x, fun n => (sib j n).ev x)) j = c.out x j from this 19 le_rfl
    intro j l
    induction j with
    | zero => exact h.call_eq l fun n _ => he n x
    | succ j ih =>
      refine h.call_eq l fun n hn => ?_
      have k : ∀ s a b y : F2, a + s * (a + b) = y → (if s = 1 then a + b + y else y) = a ∧ (if s = 1 then y else a + b + y) = b := by decide
      rw [ih (by omega), pair]
      simp only [hs]
      by_cases g : n < 512
      · simp only [if_pos g]; exact (k _ _ _ _ (h.link j l n g)).1
      · simp only [if_neg g]
        have := (k _ _ _ _ (h.link j l (n - 512) (by omega))).2
        rwa [show 512 + (n - 512) = n by omega] at this ⊢
  · let b : ℕ → KS := fun j => match j with
      | 0 => block e (tag 0)
      | j + 1 => block (pair (climb tag e z j) (z j)) (tag (j + 1))
    choose r r1 r2 r3 using fun j => (call_iff kL (rcs 3) 3 (b j) _).2 rfl
    obtain ⟨x, xr, xs⟩ := fr r fun j => (z (j - 1)).1
    have i : ∀ j ≤ 19, c.inp x j = store (b j) := fun j l => by rw [Cells.inp, xr j l 0 (by omega), r2]
    have o : ∀ j ≤ 19, c.out x j = climb tag e z j := fun j l => by
      rw [Cells.out, xr j l 3 le_rfl, r3, ← perm_eq_run (by omega)]; cases j <;> rfl
    have p : ∀ j < 19, ∀ n < 512, c.inp x (j + 1) n = (if (z j).1 = 1 then (z j).2 n else c.out x j n) ∧
        c.inp x (j + 1) (512 + n) = if (z j).1 = 1 then c.out x j n else (z j).2 n := fun j l n hn => by
      rw [i _ l, o j l.le]
      simp only [b, block, store_load _ (show n < 1600 by omega), store_load _ (show 512 + n < 1600 by omega), pair, if_pos hn,
        if_pos (show n < 1024 by omega), if_pos (show 512 + n < 1024 by omega), if_neg (show ¬ 512 + n < 512 by omega), Nat.add_sub_cancel_left, and_self]
    have k : ∀ s y w : F2, ((if s = 1 then w else y) + s * ((if s = 1 then w else y) + if s = 1 then y else w) = y) ∧
      (if s = 1 then w else y) + (if s = 1 then y else w) + y = w := by decide
    refine ⟨x, ⟨fun j l u hu => ?_, fun j l n a g => ?_, fun j l n hn => ?_⟩, fun n hn => ?_, fun j l => ⟨xs _ l, fun n hn => ?_⟩⟩
    · rw [xr j l u hu.le, xr j l _ hu]; exact r1 j u hu
    · rw [i j l]; cases j <;> exact (store_load _ g).trans (if_neg (by omega))
    · rw [(p j l n hn).1, (p j l n hn).2, xs _ l]; exact (k _ _ _).1
    · rw [he, i 0 (by omega)]; exact (store_load _ (by omega)).trans (if_pos hn)
    · rw [hs, (p j l n hn).1, (p j l n hn).2]; exact (k _ _ _).2
/-- Free places exist among rows of polynomials, the shape of a group proof's rows. -/
theorem free_cells : ∃ c : Cells (Fin 20 × Fin 4 → Option (KI × ZMod 5) → Polynomial F2), c.Free :=
  ⟨⟨fun j o a b => Polynomial.lcoeff F2 0 ∘ₗ .proj (some (a, b)) ∘ₗ .proj (Fin.ofNat 20 j, Fin.ofNat 4 o),
    fun j => Polynomial.lcoeff F2 0 ∘ₗ .proj none ∘ₗ .proj (Fin.ofNat 20 j, 0)⟩, fun r s =>
    ⟨fun w u => .C (u.elim (s w.1) fun a => r w.1 w.2 a.1 a.2), fun j l o g => by
      funext a b; simp [Cells.st, Nat.mod_eq_of_lt (Nat.lt_succ_of_le l), Nat.mod_eq_of_lt (Nat.lt_succ_of_le g)],
      fun j l => by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le l)]⟩⟩
/-- The input of a call, all 1,600 bits of it, is not an affine map of its first row. -/
theorem input_not_affine : ¬ ∃ (l : KS →+ KS) (c : KS), ∀ r, In kL r = l r + c := by
  rintro ⟨l, c, h⟩
  have g : ∀ r, chiInvS r = kA (l r) + kA c := fun r => by rw [← map_add, ← h]; exact (kL.apply_symm_apply _).symm
  have e : ∀ r s : KS, (chiInvS (r + s) + chiInvS 0 : KS) = chiInvS r + chiInvS s := fun r s => by
    rw [g, g, g, g, map_add, map_add, map_zero, map_zero]; abel
  exact absurd (congrFun (e (fun _ => Pi.single 1 1) fun _ => Pi.single 2 1) 0) (by decide)
end LoggedLedger.ReadForms
#print axioms LoggedLedger.ReadForms.read_forms
#print axioms LoggedLedger.ReadForms.free_cells
#print axioms LoggedLedger.ReadForms.input_not_affine
