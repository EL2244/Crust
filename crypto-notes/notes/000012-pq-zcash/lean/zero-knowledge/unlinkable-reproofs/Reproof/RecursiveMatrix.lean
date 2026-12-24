import Reproof.RecursiveProgram
import Reproof.InstancePwi
/-! Compilation of product gates, public inputs and assertions to the matrix M of Section 6. -/
open Finset Classical Module
noncomputable section
namespace Reproofs
variable (F : Type) [Field F]

/-- coordinates in a fixed basis: the wires that carry an element of U -/
def coord (U : Type) [AddCommGroup U] [Module F U] [FiniteDimensional F U] :
    U ≃ₗ[F] (Fin (finrank F U) → F) := (finBasis F U).equivFun

/-- Wires: inputs in U and one output for each gate in γ.  The factors of the gates, the np public
values and the assertions are affine forms in the wires. -/
structure Sys (U Y γ : Type) [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y] (np : ℕ) where
  fac : Fin 2 → γ → U × (γ → F) → F
  pub : U × (γ → F) → Fin np → F
  asr : U × (γ → F) → Y
  aff : (∀ b g, Aff F (fac b g)) ∧ Aff F pub ∧ Aff F asr

variable {F}
/-- a vector padded with zeros -/
def pad {m : ℕ} (f : Fin m → F) (i : ℕ) : F := if h : i < m then f ⟨i, h⟩ else 0
/-- x̂ = (1, x, 0, ..) -/
def xhat {np : ℕ} (x : Fin np → F) (nM : ℕ) (ρ : Fin nM) : F :=
  pad (Fin.cons 1 x : Fin (np + 1) → F) ρ

namespace Sys
variable {U Y γ κ : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F U] [FiniteDimensional F Y] [Fintype γ] {np : ℕ} (C : Sys F U Y γ np)

def Sat (x : Fin np → F) (v : U × (γ → F)) : Prop :=
  C.pub v = x ∧ (∀ g, v.2 g = C.fac 0 g v * C.fac 1 g v) ∧ C.asr v = 0

variable (F U γ) in
/-- one product position of the IOP for the constant 1, for each input wire and for each gate -/
abbrev Slot := Option (Fin (finrank F U)) ⊕ γ

/-- the wires: inputs read from the left factor, gate outputs from the product -/
def read (z : Fin 3 × Slot F U γ → F) : U × (γ → F) :=
  ((coord F U).symm fun i => z (0, .inl (some i)), fun g => z (2, .inr g))
/-- an affine form as a linear one: constants multiply the wire for 1 -/
def hom {T : Type} [AddCommGroup T] [Module F T] (f : U × (γ → F) → T)
    (z : Fin 3 × Slot F U γ → F) : T := f (read z) + (z (0, .inl none) - 1) • f 0
/-- the rows: the wire for 1, the public values, the factors of the gates, the assertions -/
def rows (z : Fin 3 × Slot F U γ → F) : Fin (np + 1 + finrank F ((Fin 2 × γ → F) × Y)) → F :=
  Fin.append (Fin.cons (z (0, .inl none)) (hom C.pub z))
    (coord F _ (fun q => hom (C.fac q.1 q.2) z - z (q.1.castSucc, .inr q.2), hom C.asr z))

variable (pos : Slot F U γ → κ × F)
/-- M, for a placement pos of the positions in κ × I -/
def matrix (nM : ℕ) (ρ : Fin nM) (p : Fin 3 × κ) (a : F) : F :=
  Function.extend pos (fun s => pad (C.rows (Pi.single (p.1, s) 1)) ρ) 0 (p.2, a)
/-- the witness of the IOP for a wire vector -/
def lay (v : U × (γ → F)) (p : Fin 2 × κ) (a : F) : F :=
  Function.extend pos (Sum.elim (fun i => i.elim 1 (coord F U v.1)) fun g => C.fac p.1 g v) 0 (p.2, a)
/-- the wire vector in a witness of the IOP -/
def wires (w : Fin 2 × κ → F → F) : U × (γ → F) :=
  read fun q => ext3 w (q.1, (pos q.2).1) (pos q.2).2

/-- S is the IOP for C: positions are distinct and in κ × I, all rows fit, and M is the matrix -/
structure Compiles (S : Inst F κ) : Prop where
  inj : Function.Injective pos
  mem : ∀ s, (pos s).2 ∈ S.I
  fit : np + 1 + finrank F ((Fin 2 × γ → F) × Y) ≤ S.nM
  mat : S.M = C.matrix pos S.nM

omit [Fintype γ] in
theorem read_lin : IsLinearMap F (read (F := F) (U := U) (γ := γ)) :=
  ⟨fun a b => Prod.ext (by simp only [read, Prod.fst_add, ← map_add]; rfl) rfl,
    fun c a => Prod.ext (by simp only [read, Prod.smul_fst, ← map_smul]; rfl) rfl⟩
omit [Fintype γ] in
theorem hom_lin {T : Type} [AddCommGroup T] [Module F T] {f : U × (γ → F) → T} (h : Aff F f) :
    IsLinearMap F (hom f) := by
  have e : ∀ z, hom f z = (f (read z) - f 0) + z (0, .inl none) • f 0 := fun z => by
    simp only [hom, sub_smul, one_smul]; abel
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · simp only [e, read_lin.map_add, h.map_sub.map_add, Pi.add_apply, add_smul]; abel
  · simp only [e, read_lin.map_smul, h.map_sub.map_smul, Pi.smul_apply, smul_add, smul_eq_mul,
      mul_smul]
theorem rows_lin (i : ℕ) : IsLinearMap F fun z => pad (C.rows z) i := by
  unfold pad
  split_ifs with h
  · generalize (⟨i, h⟩ : Fin _) = j
    have a := fun b g => hom_lin (C.aff.1 b g)
    have p := hom_lin C.aff.2.1
    have q := hom_lin C.aff.2.2
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [rows, Fin.append_left]
      refine Fin.cases ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun j => ?_) j
      exact ⟨fun _ _ => by simp [p.map_add], fun _ _ => by simp [p.map_smul]⟩
    · simp only [rows, Fin.append_right]
      refine ⟨fun x y => ?_, fun c x => ?_⟩
      · refine (congrFun (congrArg _ (Prod.ext (funext fun q => ?_) (q.map_add _ _))) j).trans
          (congrFun ((coord F _).map_add (_, _) (_, _)) j)
        simp [(a _ _).map_add]; ring
      · refine (congrFun (congrArg _ (Prod.ext (funext fun q => ?_) (q.map_smul _ _))) j).trans
          (congrFun ((coord F _).map_smul c (_, _)) j)
        simp [(a _ _).map_smul]; ring
  · exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

variable {C pos} [Fintype κ] {S : Inst F κ}
theorem rel_rows (h : C.Compiles pos S) (x w) : S.Rel (xhat x S.nM) w ↔
    C.rows (fun q => ext3 w (q.1, (pos q.2).1) (pos q.2).2) = Fin.append (Fin.cons 1 x) 0 := by
  set z := fun q : Fin 3 × Slot F U γ => ext3 w (q.1, (pos q.2).1) (pos q.2).2
  have e : ∀ ρ, ∑ p, ∑ a ∈ S.I, S.M ρ p a * ext3 w p a = pad (C.rows z) ρ := fun ρ => by
    have l := C.rows_lin ρ
    conv_rhs => rw [← univ_sum_single z]
    have := map_sum (l.mk' _) (fun q => Pi.single q (z q)) univ
    simp only [IsLinearMap.mk'_apply] at this
    rw [this, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_product' univ S.I fun k a => S.M ρ (b, k) a * ext3 w (b, k) a]
    symm
    refine sum_of_injOn pos (h.inj.injOn) (fun s _ => by simp [h.mem]) (fun q _ hq => ?_) fun s _ => ?_
    · rw [h.mat, matrix, Function.extend_apply' _ _ _ (by simpa using hq)]; simp
    · rw [h.mat, matrix, h.inj.extend_apply, mul_comm, ← smul_eq_mul, ← l.map_smul, ← Pi.single_smul]
      simp [z]
  simp only [Inst.Rel, e, xhat]
  generalize C.rows z = r
  have p : ∀ i, pad (Fin.cons 1 x : Fin (np + 1) → F) i
      = pad (Fin.append (Fin.cons 1 x : Fin (np + 1) → F) (0 : Fin (finrank F ((Fin 2 × γ → F) × Y)) → F)) i := fun i => by
    unfold pad
    by_cases a : i < np + 1
    · rw [dif_pos a, dif_pos (by omega)]; exact (Fin.append_left _ _ ⟨i, a⟩).symm
    · rw [dif_neg a]
      split_ifs with b
      · have := Fin.append_right (Fin.cons 1 x : Fin (np + 1) → F)
          (0 : Fin (finrank F ((Fin 2 × γ → F) × Y)) → F) ⟨i - (np + 1), by omega⟩
        rw [Pi.zero_apply] at this
        rw [← this]; congr 1; ext; simp; omega
      · rfl
  simp only [p]
  refine ⟨fun a => funext fun i => ?_, fun a _ => by rw [a]⟩
  simpa only [pad, i.2, dite_true] using a ⟨i, i.2.trans_le h.fit⟩

omit [Fintype κ] in
theorem rows_eq (x z) : C.rows z = Fin.append (Fin.cons 1 x) 0 ↔ z (0, .inl none) = 1 ∧
    C.pub (read z) = x ∧ (∀ b g, C.fac b g (read z) = z (b.castSucc, .inr g)) ∧ C.asr (read z) = 0 := by
  have ap : ∀ {k l} (a a' : Fin k → F) (b b' : Fin l → F),
      Fin.append a b = Fin.append a' b' ↔ a = a' ∧ b = b' := fun a a' b b' =>
    ⟨fun e => ⟨funext fun i => by simpa using congrFun e (Fin.castAdd _ i),
      funext fun i => by simpa using congrFun e (Fin.natAdd _ i)⟩, fun e => by rw [e.1, e.2]⟩
  rw [rows, ap, Fin.cons_injective2.eq_iff, LinearEquiv.map_eq_zero_iff, and_assoc]
  refine and_congr_right fun o => ?_
  simp [hom, o, funext_iff, sub_eq_zero]

/-- every witness of M holds a satisfying wire vector -/
theorem sat_of_rel (h : C.Compiles pos S) {x w} (r : S.Rel (xhat x S.nM) w) :
    C.Sat x (wires pos w) := by
  obtain ⟨-, a, b, c⟩ := (rows_eq _ _).mp ((rel_rows h x w).mp r)
  refine ⟨a, fun g => ?_, c⟩
  rw [wires, b, b]; rfl

/-- every satisfying wire vector is held by a witness of M -/
theorem rel_of_sat (h : C.Compiles pos S) {x v} (r : C.Sat x v) :
    S.Rel (xhat x S.nM) (C.lay pos v) ∧ wires pos (C.lay pos v) = v := by
  have l : ∀ b s, C.lay pos v (b, (pos s).1) (pos s).2
      = Sum.elim (fun i => i.elim 1 (coord F U v.1)) (fun g => C.fac b g v) s := fun b s =>
    h.inj.extend_apply _ _ s
  have e : wires pos (C.lay pos v) = v := by
    refine Prod.ext ?_ (funext fun g => ?_)
    · simp [wires, read, ext3, l]
    · simp [wires, read, ext3, l, r.2.1 g]
  refine ⟨(rel_rows h x _).mpr ((rows_eq _ _).mpr ?_), e⟩
  rw [wires] at e; rw [e]
  refine ⟨by simp [ext3, l], r.1, fun b g => ?_, r.2.2⟩
  fin_cases b <;> simp [ext3, l]
end Sys

/-- a program whose first input is public, the second advice, and whose outputs are asserted to be 0 -/
def Prog.sys {U Y : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y] {np : ℕ}
    (p : Prog F ((Fin np → F) × U) Y) : Sys F ((Fin np → F) × U) Y (Fin p.k) np :=
  ⟨p.gates.fac, fun v => v.1.1, p.out, p.gates.fac_aff, by fun_prop, by fun_prop⟩
end Reproofs
