import Validator.ValidatorProofs.Cube
import Validator.ValidatorProofs.Kec
/-! The stages are layers, with their gates. -/
open Finset Module PolyMultLevels
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
abbrev Io := Option (Cv KY)
def slot : Io → ℕ
  | none => 30
  | some (.inl i) => 0 + 3 * i.2.1 + i.1
  | some (.inr i) => 15 + 3 * i.2.1 + i.1
def zno : Io → Fin 64
  | none => 0
  | some (.inl i) | some (.inr i) => i.2.2
theorem slot_lt (i) : slot i < 32 := by rcases i with _ | i | i <;> simp only [slot] <;> omega
def em : Io ↪ Cube 9 × Fin 4 := ⟨fun i => ((cubeE 9).symm ⟨32 * (zno i % 16) + slot i, by have := slot_lt i; omega⟩, ⟨zno i / 16, by omega⟩), fun i j e => by
  have a := congrArg Fin.val ((cubeE 9).symm.injective (Prod.mk.inj e).1)
  have b := congrArg Fin.val (Prod.mk.inj e).2
  obtain ⟨a, b⟩ : slot i = slot j ∧ zno i = zno j := by have := slot_lt i; have := slot_lt j; dsimp only at a b; omega
  rcases i with _ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> rcases j with _ | ⟨x', y', z'⟩ | ⟨x', y', z'⟩ <;>
    simp only [slot, zno, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, Fin.val_zero] at a b ⊢ <;> omega⟩
theorem sum_em (f : Cube 9 → Fin 4 → Option Io → F) (h : ∀ c t, f c t none = 0) :
    ∑ c, ∑ t, f c t (Function.partialInv em (c, t)) = ∑ i, f (em i).1 (em i).2 (some i) := by
  rw [← Fintype.sum_prod_type']
  refine (sum_of_injOn em em.injective.injOn (by simp) (fun c _ n => ?_) fun i _ => ?_).symm
  · rw [show Function.partialInv em (c.1, c.2) = none from dif_neg (by simpa using n), h]
  · rw [Prod.mk.eta, Function.partialInv_left em.injective]
section
variable {M' M : Type} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M'] {gate : M' → M} {k : M} {a : Io → M' → F}
  {b : Dual F M → Io → M' → F} (ha : ∀ i, Aff (a i)) (hb : ∀ φ i, Aff (b φ i)) (sp : ∀ φ x, φ (gate x) = ∑ i, a i x * b φ i x)
variable (k) in
noncomputable def mkL : Layer F M' M 9 4 where
  gate x := gate x + k
  k φ := φ k
  a c t := (Function.partialInv em (c, t)).elim 0 fun i => (ha i).choose
  b φ c t := (Function.partialInv em (c, t)).elim 0 fun i => (hb φ i).choose
  spec φ x := by
    rw [map_add, add_comm, sp, sum_em (fun _ _ o => (o.elim 0 fun i => (ha i).choose : M' →ᵃ[F] F) x * (o.elim 0 fun i => (hb φ i).choose : M' →ᵃ[F] F) x)
      (by simp)]
    simp only [Option.elim_some, (ha _).choose_spec, (hb _ _).choose_spec]
/-- If the new weights Λ g write the folded forms, they are the new claim. -/
theorem sim_stage {l} (s : (Fin l → F) × Dual F M) (v : F) (Λ : Sg → M' → F) (h0 : ∀ g, Λ g 0 = 0) (hΛ : ∀ (g : Sg) x, g.q = g.et[0]! * g.e[30]! →
    ∑ i, g.e[slot i]! * (g.et[(zno i).1]! * b s.2 i x + g.ea[(zno i).1]! * a i x) = g.ea[0]! * g.e[30]! + Λ g x) :
    Sim (stage l (.ofFn s.1) (v + s.2 k)) ((mkL k ha hb sp).stage s v) fun g o => g.v = o.2 ∧ g.r = .ofFn o.1.1 ∧ ∀ x, o.1.2 x = Λ g x := by
  have fin : ∀ (g : Sg) (ψ : M' →ᵃ[F] F) (w : F), g.q = g.et[0]! * g.e[30]! →
      (∀ x, ψ x = ∑ i, g.e[slot i]! * (g.et[(zno i).1]! * b s.2 i x + g.ea[(zno i).1]! * a i x)) → g.v = w + g.ea[0]! * g.e[30]! →
      g.v = w - ψ 0 ∧ ∀ x, ψ.linear x = Λ g x := fun g ψ w q key e =>
    ⟨by rw [key, hΛ g _ q, h0, add_zero, CharTwo.sub_eq_add, e],
      fun x => by rw [ψ.decomp', Pi.sub_apply, key, key, hΛ g _ q, hΛ g _ q, h0, add_zero, add_sub_cancel_left]⟩
  rw [← CharTwo.sub_eq_add]
  unfold Layer.stage
  rw [seq, ret, Proto.bind, seq]
  refine Sim.bind (sim_rounds (f := fun i => eqr iota (Array.ofFn s.1)[i]!) l 0 (fun i => eq1 (s.1 i))
    (fun j v => by rw [zero_add, ofFn_get _ j.2]; exact sim_eqr iota_bij _ _) (v - s.2 k)) ?_
  rintro _ ρ rfl
  refine Sim.bind (sim_rounds 9 0 _ (fun _ => sim_sumr iota_bij) _) ?_
  rintro _ ξ rfl
  refine .send fun b0 s0 => .msg (fun t => iota b0[t.1]!) (.round (.piCongrRight fun _ => .ofBijective _ iota_bij)
    (by simpa using lab_le (d := 1) (b := 5) le_rfl) fun c => ?_)
  have al : ∀ t : Fin 4, (Array.map iota (.ofFn c))[t.1]! = iota (c t) := fun t => by rw [get_map _ (by simp), ofFn_get _ t.2]
  have be : ∀ t : Fin 4, (Array.map iota b0)[t.1]! = iota b0[t.1]! := fun t => get_map _ (by omega)
  refine .pure ((fin _ _ _ rfl (fun x => ?_) ?_).imp_right fun h => ⟨List.toArray_ofFn, h⟩)
  swap
  · dsimp only
    rw [dot_eq, sum_range]
    simp only [al, be]; rfl
  dsimp only
  rw [List.toArray_ofFn]
  simp only [aff_sum, mle, AffineMap.coe_add, AffineMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine (sum_em (fun c' t o => iota b0[t.1]! * (eqw ξ.1 c' * (o.elim 0 fun i => (hb s.2 i).choose : M' →ᵃ[F] F) x) +
    iota (c t) * (eqw ξ.1 c' * (o.elim 0 fun i => (ha i).choose : M' →ᵃ[F] F) x)) (by simp)).trans (sum_congr rfl fun i _ => ?_)
  have : slot i < 2 ^ 5 := slot_lt i
  have e : Nat.ofBits (em i).1 = 2 ^ 5 * (zno i % 16) + slot i := congrArg Fin.val ((cubeE 9).apply_symm_apply _)
  simp only [Option.elim_some, (ha _).choose_spec, (hb _ _).choose_spec]
  rw [tab_get _ (zno i).2, tab_get _ (zno i).2, eqt_N _ this, eqt_N _ (by omega), eqw_A, e, eqN_add _ 5 4, mod_of this, div_of this,
    ← al (em i).2, ← be (em i).2, show ((em i).2 : ℕ) = zno i / 16 from rfl]
  ring
end
/-! The terms of a row. -/
section
variable (u x y : Fin 5 → F)
def bC : Fin 3 → F := ![u 3 * x 4 + u 4 * x 1, u 0 * x 1 + u 1 * x 3, u 2 * x 3]
def lC : F := (u 0 + u 3) * x 0 + (u 1 + u 4) * x 1 + (u 2 + u 0) * x 2 + (u 3 + u 1) * x 3 + (u 4 + u 2) * x 4
def bI : Fin 3 → F := ![u 2 * x 4 + u 4 * x 1, u 1 * x 3, u 0 * x 4 + u 3 * x 0]
def lI : F := u 1 * y 1 + u 0 * y 2 + u 3 * y 3 + u 4 * y 4 + ((u 0 + u 3) * x 0 + u 4 * x 1 + (u 0 + u 2) * x 2 + u 1 * x 3 + u 2 * x 4)
def bN : Fin 3 → F := ![u 0 * x 2, u 1 * x 2 + u 2 * x 4 + u 4 * x 1, u 3 * x 0]
def lN : F := (u 0 + u 3) * x 0 + (u 1 + u 4) * x 1 + (u 2 + u 0) * x 2 + (u 3 + u 1) * x 3 + u 2 * x 4
end
def row (x : KN → F) (s : KY) (i : Fin 5) : F := x (i, s)
def ip (U x : KN → F) : F := ∑ n, U n * x n
theorem ip_rows (U x) : ip U x = ∑ s, ∑ i, U (i, s) * x (i, s) := Fintype.sum_prod_type_right _
section
variable {M' : Type} [AddCommGroup M'] [Module F M'] {x y : M' → KN → F} (hx : ∀ n, Aff (x · n)) (hy : ∀ n, Aff (y · n)) (u : Fin 5 → F) (s : KY)
include hx
theorem aff_b (j) : Aff (fun z => bC u (row (x z) s) j) ∧ Aff (fun z => bI u (row (x z) s) j) ∧ Aff fun z => bN u (row (x z) s) j := by
  have c := fun k i => (hx (i, s)).cmul (u k)
  fin_cases j
  exacts [⟨(c 3 4).add (c 4 1), (c 2 4).add (c 4 1), c 0 2⟩, ⟨(c 0 1).add (c 1 3), c 1 3, ((c 1 2).add (c 2 4)).add (c 4 1)⟩, ⟨c 2 3, (c 0 4).add (c 3 0), c 3 0⟩]
include hy
theorem aff_l : Aff (fun z => lC u (row (x z) s)) ∧ Aff (fun z => lI u (row (x z) s) (row (y z) s)) ∧ Aff fun z => lN u (row (x z) s) := by
  have c := fun k i => (hx (i, s)).cmul k
  have d := fun k i => (hy (i, s)).cmul k
  have := fun a b e f g => ((((c a 0).add (c b 1)).add (c e 2)).add (c f 3)).add (c g 4)
  exact ⟨this .., ((((d _ 1).add (d _ 2)).add (d _ 3)).add (d _ 4)).add (this ..), this ..⟩
end
theorem ip_chi (U x) : ip U (Seal.chi x) = ∑ s, lC (row U s) (row x s) + ∑ i : Fin 3 × KY, x (![0, 2, 4] i.1, i.2) * bC (row U i.2) (row x i.2) i.1 := by
  rw [ip_rows, Fintype.sum_prod_type_right (α₁ := Fin 3), ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by simp [Fin.sum_univ_succ, Seal.chi, lC, bC, row]; ring
theorem ip_inv (U y x) : ip U (inv2 y x) = ∑ s, lI (row U s) (row x s) (row y s) +
    ∑ i : Fin 3 × KY, y (![0, 2, 4] i.1, i.2) * bI (row U i.2) (row x i.2) i.1 := by
  rw [ip_rows, Fintype.sum_prod_type_right (α₁ := Fin 3), ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by simp [Fin.sum_univ_succ, inv2, lI, bI, row]; ring
theorem ip_ns (U x) : ip U (ns x) = ∑ s, lN (row U s) (row x s) + ∑ i : Fin 3 × KY, x (![1, 3, 4] i.1, i.2) * bN (row U i.2) (row x i.2) i.1 := by
  rw [ip_rows, Fintype.sum_prod_type_right (α₁ := Fin 3), ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by simp [Fin.sum_univ_succ, ns, Seal.chi, lN, bN, row]; ring
theorem on_eq (g : Sg) (U o f i) (s : KY) : vec (g.on U o f) (i, s) = f (eno (i, s)) i (fun k => U[64 * (k + 5 * s.1.1) + s.2.1]!)
    (fun j => g.e[o + 3 * s.1.1 + j]!) g.ea[s.2.1]! g.et[s.2.1]! := by
  have a : eno (i, s) / 64 % 5 = i ∧ eno (i, s) / 320 = s.1 ∧ eno (i, s) % 64 = s.2 := by simp only [eno, lno]; omega
  rw [Sg.on, vec_tab, a.1, a.2.1, a.2.2]
  congr 1; funext k; congr 1; omega
section
variable (g : Sg) (U Y : V) (x y : KN → F)
theorem ip_na : ip (vec (g.na U)) x = g.q * ∑ s, lC (row (vec U) s) (row x s) + ∑ i : Fin 3 × KY, g.e[0 + 3 * i.2.1.1 + i.1.1]! *
    (g.et[i.2.2.1]! * bC (row (vec U) i.2) (row x i.2) i.1 + g.ea[i.2.2.1]! * x (![0, 2, 4] i.1, i.2)) := by
  rw [ip_rows, Fintype.sum_prod_type_right (α₁ := Fin 3), mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by simp only [Sg.na, on_eq]; simp [Fin.sum_univ_succ, sel, lC, bC, row, vec, eno, lno]; ring
theorem ip_ny : ip (vec (g.ny U)) y + ip (vec (g.nn U)) x = g.q * ∑ s, lI (row (vec U) s) (row x s) (row y s) + ∑ i : Fin 3 × KY,
    g.e[15 + 3 * i.2.1.1 + i.1.1]! * (g.et[i.2.2.1]! * bI (row (vec U) i.2) (row x i.2) i.1 + g.ea[i.2.2.1]! * y (![0, 2, 4] i.1, i.2)) := by
  rw [ip_rows, ip_rows, Fintype.sum_prod_type_right (α₁ := Fin 3), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by simp only [Sg.ny, Sg.nn, on_eq]; simp [Fin.sum_univ_succ, sel, lI, bI, row, vec, eno, lno]; ring
theorem ip_nb : ip (vec (g.nb U Y)) x = g.q * (ip (vec Y) x + ∑ s, lN (row (vec U) s) (row x s)) + ∑ i : Fin 3 × KY,
    g.e[15 + 3 * i.2.1.1 + i.1.1]! * (g.et[i.2.2.1]! * bN (row (vec U) i.2) (row x i.2) i.1 + g.ea[i.2.2.1]! * x (![1, 3, 4] i.1, i.2)) := by
  rw [ip_rows, ip_rows, Fintype.sum_prod_type_right (α₁ := Fin 3), ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by simp only [Sg.nb, on_eq]; simp [Fin.sum_univ_succ, sel, lN, bN, row, vec, eno, lno]; ring
end
def eL {A B : Type} : (A → F) →ₗ[F] A ⊕ B → F := ⟨⟨(Sum.elim · 0), fun _ _ => by ext (n | n) <;> simp⟩, fun _ _ => by ext (n | n) <;> simp⟩
def eR {A B : Type} : (B → F) →ₗ[F] A ⊕ B → F := ⟨⟨Sum.elim 0, fun _ _ => by ext (n | n) <;> simp⟩, fun _ _ => by ext (n | n) <;> simp⟩
theorem elim_eq {A B : Type} (x : A → F) (y : B → F) : Sum.elim x y = eL x + eR y := by ext (n | n) <;> simp [eL, eR]
noncomputable def wts (φ : Dual F (KN → F)) (n : KN) : F := φ (Pi.single n 1)
theorem wts_ip (φ x) : ip (wts φ) x = φ x := (form_eq φ x).symm
theorem wts_of {φ : Dual F (KN → F)} {U} (h : ∀ x, φ x = ip U x) : wts φ = U := funext fun n => by simp [wts, h, ip, Pi.single_apply]
@[simp] theorem ip_zero (U) : ip U 0 = 0 := by simp [ip]
abbrev M2 := KN ⊕ KN → F
abbrev M3 := KN ⊕ KN ⊕ KN → F
def aA : Io → M3 → F
  | none, _ => 1
  | some (.inl i), x => Lr (x ∘ .inl) (![0, 2, 4] i.1, i.2)
  | some (.inr i), x => x (.inr (.inl (![0, 2, 4] i.1, i.2)))
noncomputable def bA (U T : KN → F) : Io → M3 → F
  | none, x => ∑ s, lC (row U s) (row (Lr (x ∘ .inl)) s) + ∑ s, lI (row T s) (row (x ∘ .inr ∘ .inr) s) (row (x ∘ .inr ∘ .inl) s)
  | some (.inl i), x => bC (row U i.2) (row (Lr (x ∘ .inl)) i.2) i.1
  | some (.inr i), x => bI (row T i.2) (row (x ∘ .inr ∘ .inr) i.2) i.1
def aB : Io → M2 → F
  | none, _ => 1
  | some (.inl i), x => Lr (x ∘ .inl) (![0, 2, 4] i.1, i.2)
  | some (.inr i), x => x (.inr (![1, 3, 4] i.1, i.2))
noncomputable def bB (U Y T : KN → F) : Io → M2 → F
  | none, x => ∑ s, lC (row U s) (row (Lr (x ∘ .inl)) s) + (ip Y (x ∘ .inr) + ∑ s, lN (row T s) (row (x ∘ .inr) s))
  | some (.inl i), x => bC (row U i.2) (row (Lr (x ∘ .inl)) i.2) i.1
  | some (.inr i), x => bN (row T i.2) (row (x ∘ .inr) i.2) i.1
theorem aff_L {B : Type} (n) : Aff fun x : KN ⊕ B → F => Lr (x ∘ .inl) n := Aff.lin (.proj n ∘ₗ Lr ∘ₗ LinearMap.funLeft F F Sum.inl)
theorem haA : ∀ i, Aff (aA i) | none => .const _ | some (.inl _) => aff_L _ | some (.inr _) => .co _
theorem haB : ∀ i, Aff (aB i) | none => .const _ | some (.inl _) => aff_L _ | some (.inr _) => .co _
theorem hbA (U T) : ∀ i, Aff (bA U T i)
  | none => (Aff.sum _ fun s => (aff_l aff_L aff_L _ s).1).add (Aff.sum _ fun s => (aff_l (fun _ => .co _) (fun _ => .co _) _ s).2.1)
  | some (.inl _) => (aff_b aff_L _ _ _).1
  | some (.inr _) => (aff_b (x := fun x : M3 => x ∘ .inr ∘ .inr) (fun _ => .co _) _ _ _).2.1
theorem hbB (U Y T) : ∀ i, Aff (bB U Y T i)
  | none => (Aff.sum _ fun s => (aff_l aff_L aff_L _ s).1).add ((Aff.sum _ fun _ => (Aff.co _).cmul _).add
      (Aff.sum _ fun s => (aff_l (fun _ => .co _) aff_L _ s).2.2))
  | some (.inl _) => (aff_b aff_L _ _ _).1
  | some (.inr _) => (aff_b (x := fun x : M2 => x ∘ .inr) (fun _ => .co _) _ _ _).2.2
theorem spA (φ : Dual F M2) (x : M3) : φ (Sum.elim (Seal.chi (Lr (x ∘ .inl))) (Li (inv2 (x ∘ .inr ∘ .inl) (x ∘ .inr ∘ .inr)))) =
    ∑ i, aA i x * bA (wts (φ ∘ₗ eL)) (wts (φ ∘ₗ eR ∘ₗ Li)) i x := by
  rw [elim_eq, map_add, Fintype.sum_option, Fintype.sum_sum_type]
  refine (congrArg₂ _ ((wts_ip (φ ∘ₗ eL) _).symm.trans (ip_chi _ _)) ((wts_ip (φ ∘ₗ eR ∘ₗ Li) _).symm.trans (ip_inv _ _ _))).trans ?_
  simp only [aA, bA, Function.comp_apply]; ring
theorem spB (φ : Dual F M3) (x : M2) : φ (Sum.elim (Seal.chi (Lr (x ∘ .inl))) (Sum.elim (x ∘ .inr) (ns (x ∘ .inr)))) =
    ∑ i, aB i x * bB (wts (φ ∘ₗ eL)) (wts (φ ∘ₗ eR ∘ₗ eL)) (wts (φ ∘ₗ eR ∘ₗ eR)) i x := by
  rw [elim_eq, elim_eq, map_add, map_add, map_add, Fintype.sum_option, Fintype.sum_sum_type]
  refine (congrArg₂ _ ((wts_ip (φ ∘ₗ eL) _).symm.trans (ip_chi _ _)) (congrArg₂ _ (wts_ip (φ ∘ₗ eR ∘ₗ eL) _).symm
    ((wts_ip (φ ∘ₗ eR ∘ₗ eR) _).symm.trans (ip_ns _ _)))).trans ?_
  simp only [aB, bB, Function.comp_apply]; ring
noncomputable def LA' (d : ℕ) := mkL (Sum.elim (up F (kp.RC (3 + 2 * d + 2))) (up F (if d < 3 then kp.RC (3 - 1 - d) else 0))) haA (fun _ => hbA _ _) spA
noncomputable def LB' (d : ℕ) := mkL (Sum.elim (up F (kp.RC (3 + 2 * d + 1))) 0) haB (fun _ => hbB _ _ _) spB
theorem up_zero {N : Type} : up F (0 : N → F2) = 0 := funext fun _ => map_zero _
theorem gates' (w : KN → F2) : Seal.st LA' LB' 4 (eL (up F (kp.RC 3)) + up F (Sum.elim w w)) = up F (Sum.elim (kp.perm 3 (kp.In 3 w)) (kp.In 3 w)) := by
  have a : ∀ d x, (LAk kp em 3 d).gate x = (LA' d).gate x := fun d x => by
    simp only [LAk, LA, Layer.ofCov, lin_L, lin_Li]; rfl
  have b : ∀ d x, (LBk kp em 3 d).gate x = (LB' d).gate (eL (up F (if d = 0 then kp.RC 3 else 0)) + x) := fun d x => by
    simp only [LBk, LB, Layer.shift, Layer.ofCov, lin_L]; rfl
  rw [← gates kp em 3 w]
  simp only [Seal.st, a, b, Nat.succ_ne_zero, if_false, if_true, up_zero, map_zero, zero_add]
def Has {l : ℕ} (a : Front) (o : ((Fin l → F) × Dual F M2) × F) : Prop :=
  a.v = o.2 ∧ a.r = .ofFn o.1.1 ∧ ∀ x, o.1.2 x = ip (vec a.UF) (x ∘ .inl) + ip (vec a.UB) (x ∘ .inr)
theorem Has.of {l a} {o : ((Fin l → F) × Dual F M2) × F} (h : Front.Is a o) : Has a o := ⟨h.1, h.2.1, fun x => by
  rw [form_eq, Fintype.sum_sum_type]
  exact congrArg₂ _ (sum_congr rfl fun n _ => congrArg (· * _) (by convert (h.2.2 n).1.symm; rfl))
    (sum_congr rfl fun n _ => congrArg (· * _) (by convert (h.2.2 n).2.symm; rfl))⟩
theorem sim_tower {l} : ∀ d (a : Front) s v, Has a (s, v) → Sim (tower l d a) (Seal.tower LA' LB' d s v) (Has (l := l))
  | 0, _, _, _, h => .pure h
  | d + 1, a, s, v, ⟨h1, h2, h3⟩ => by
    have u : wts (s.2 ∘ₗ eL) = vec a.UF := wts_of fun x => (h3 _).trans (add_eq_left.2 (ip_zero _))
    have t : wts (s.2 ∘ₗ eR ∘ₗ Li) = vec (LiTV a.UB) := wts_of fun x => (h3 _).trans ((add_eq_right.2 (ip_zero _)).trans (vec_LiTV _ _).symm)
    have k : (urc a.UF (3 + 2 * d + 2) + if d < 3 then urc a.UB (3 - 1 - d) else 0) =
        s.2 (Sum.elim (up F (kp.RC (3 + 2 * d + 2))) (up F (if d < 3 then kp.RC (3 - 1 - d) else 0))) := by
      rw [h3, Sum.elim_comp_inl, Sum.elim_comp_inr, urc_eq, urc_eq]
      split; exacts [rfl, by rw [up_zero, ip_zero]; rfl]
    rw [tower, k, h1, h2]
    refine (sim_stage haA _ spA s v (fun g x => ip (vec (LTV (g.na a.UF))) (x ∘ .inl) + (ip (vec (g.ny (LiTV a.UB))) (x ∘ .inr ∘ .inl) +
      ip (vec (g.nn (LiTV a.UB))) (x ∘ .inr ∘ .inr))) (by simp) fun g x q => ?_).bind ?_
    · rw [show ip (vec (LTV _)) _ = ip _ _ from vec_LTV _ _, ip_na, ip_ny, q, u, t, Fintype.sum_option, Fintype.sum_sum_type]
      simp only [aA, bA, slot, zno, Function.comp_apply, Fin.val_zero]; ring
    rintro g ⟨s', v'⟩ ⟨k1, k2, k3⟩
    have u : wts (s'.2 ∘ₗ eL) = vec (LTV (g.na a.UF)) := wts_of fun x => (k3 _).trans (add_eq_left.2 ((congrArg₂ _ (ip_zero _) (ip_zero _)).trans (add_zero _)))
    have y : wts (s'.2 ∘ₗ eR ∘ₗ eL) = vec (g.ny (LiTV a.UB)) := wts_of fun x => (k3 _).trans ((add_eq_right.2 (ip_zero _)).trans (add_eq_left.2 (ip_zero _)))
    have t : wts (s'.2 ∘ₗ eR ∘ₗ eR) = vec (g.nn (LiTV a.UB)) := wts_of fun x => (k3 _).trans ((add_eq_right.2 (ip_zero _)).trans (add_eq_right.2 (ip_zero _)))
    have k : urc (LTV (g.na a.UF)) (3 + 2 * d + 1) = s'.2 (Sum.elim (up F (kp.RC (3 + 2 * d + 1))) 0) :=
      (urc_eq _ _).trans (u ▸ wts_ip (s'.2 ∘ₗ eL) _)
    dsimp only
    rw [k, k1, k2]
    refine (sim_stage haB _ spB s' v' (fun g' x => ip (vec (LTV (g'.na (LTV (g.na a.UF))))) (x ∘ .inl) +
      ip (vec (g'.nb (g.nn (LiTV a.UB)) (g.ny (LiTV a.UB)))) (x ∘ .inr)) (by simp) fun g' x q => ?_).bind fun g' o h =>
      sim_tower d ⟨g'.v, g'.r, g'.nb (g.nn (LiTV a.UB)) (g.ny (LiTV a.UB)), LTV (g'.na (LTV (g.na a.UF)))⟩ o.1 o.2
        ⟨h.1, h.2.1, fun x => by have := h.2.2 x; dsimp only at this ⊢; exact this⟩
    rw [show ip (vec (LTV _)) _ = ip _ _ from vec_LTV _ _, ip_na, ip_nb, q, u, t, y, Fintype.sum_option, Fintype.sum_sum_type]
    simp only [aB, bB, slot, zno, Function.comp_apply, Fin.val_zero]; ring
end ByteValidator.SealLevels
