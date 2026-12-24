import Seal.Main
/-! The gates for calls of the permutation, for any invertible linear layer and any constants. -/
open Finset Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal
section
/-- A round: positions Fin 5 × Y, an invertible F2-linear map, constants. -/
structure Kp (Y : Type) where
  L : (Fin 5 × Y → F2) ≃ₗ[F2] (Fin 5 × Y → F2)
  RC : ℕ → Fin 5 × Y → F2
variable {Y R : Type} [CommRing R]
def chi (x : Fin 5 × Y → R) (n : Fin 5 × Y) : R := x n + (x (n.1 + 1, n.2) + 1) * x (n.1 + 2, n.2)
def chiInv (y : Fin 5 × Y → R) (n : Fin 5 × Y) : R := y n + (y (n.1 + 1, n.2) + 1) * chi y (n.1 + 2, n.2)
lemma chi5 : ∀ x : Fin 5 → F2, ∀ i, chiInv (chi fun n : Fin 5 × Unit => x n.1) (i, ()) = x i ∧
    chi (chiInv fun n : Fin 5 × Unit => x n.1) (i, ()) = x i := by decide
theorem chiInv_chi (x : Fin 5 × Y → F2) : chiInv (chi x) = x :=
  funext fun n => (chi5 (fun i => x (i, n.2)) n.1).1
variable [Fintype Y] [DecidableEq Y]
/-- an F2-linear map, extended to any ring by its matrix. -/
def lin {N : Type*} [Fintype N] [DecidableEq N] (L : (N → F2) →ₗ[F2] (N → F2)) (x : N → R) (n : N) : R :=
  ∑ m, ((L (Pi.single m 1) n).val : R) * x m
lemma lin_F2 {N : Type*} [Fintype N] [DecidableEq N] (L : (N → F2) →ₗ[F2] (N → F2)) (x : N → F2) :
    lin L x = L x := by
  funext n
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [lin, ZMod.natCast_val, ZMod.cast_id', id, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun m _ => ?_
  have : Pi.single m (1 : F2) = fun j => if m = j then (1 : F2) else 0 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [mul_comm, this]
namespace Kp
variable (P : Kp Y)
def Bk (x : Fin 5 × Y → R) : Fin 5 × Y → R := lin P.L.symm.toLinearMap (chiInv x)
/-- a_i: the state before round i. -/
def st (a : Fin 5 × Y → F2) : ℕ → Fin 5 × Y → F2
  | 0 => a
  | i + 1 => chi (P.L (st a i)) + P.RC i
lemma Bk_chi (a) : P.Bk (chi (P.L a)) = a := by rw [Bk, lin_F2, chiInv_chi]; simp
/-- the permutation of 3(S+1) rounds. -/
def perm (S : ℕ) (a : Fin 5 × Y → F2) := P.st a (3 * (S + 1))
end Kp
end
variable {K M M' Io : Type} [Field K] [Fintype K] [Algebra F2 K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] [Fintype Io]
def Aff (f : M' → K) : Prop := ∃ ψ : M' →ᵃ[K] K, ∀ x, ψ x = f x
lemma Aff.const (c : K) : Aff fun _ : M' => c := ⟨.const K _ c, fun _ => rfl⟩
lemma Aff.add {f g : M' → K} : Aff f → Aff g → Aff fun x => f x + g x := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by simp [p, q]⟩
lemma Aff.cmul (c : K) {f : M' → K} : Aff f → Aff fun x => c * f x := fun ⟨a, p⟩ => ⟨c • a, by simp [p]⟩
lemma Aff.sum {J : Type} (s : Finset J) {f : J → M' → K} (h : ∀ j, Aff (f j)) : Aff fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Aff.const 0
  | insert j s n ih => simpa [sum_insert n] using (h j).add ih
lemma Aff.lin (f : M' →ₗ[K] K) : Aff f := ⟨f.toAffineMap, fun _ => rfl⟩
lemma Aff.co {O : Type} (o : O) : Aff fun x : O → K => x o := Aff.lin (LinearMap.proj (R := K) (φ := fun _ => K) o)
/-- f = sum of cover wires (none: the wire 1) times affine forms. -/
def Cov (a : Io → M' → K) (f : M' → K) : Prop :=
  ∃ b : Option Io → M' →ᵃ[K] K, ∀ x, f x = ∑ i : Option Io, i.elim 1 (a · x) * b i x
variable {a : Io → M' → K} {f g : M' → K}
lemma Cov.add : Cov a f → Cov a g → Cov a fun x => f x + g x := fun ⟨b, p⟩ ⟨c, q⟩ =>
  ⟨b + c, fun x => by simp only [p, q, Pi.add_apply, AffineMap.coe_add, mul_add, sum_add_distrib]⟩
lemma Cov.cmul (c : K) : Cov a f → Cov a fun x => c * f x := fun ⟨b, p⟩ =>
  ⟨c • b, fun x => by simp only [p, Pi.smul_apply, AffineMap.coe_smul, smul_eq_mul, mul_sum, mul_left_comm]⟩
lemma Cov.wire (i : Option Io) : Aff g → Cov a fun x => i.elim 1 (a · x) * g x := fun ⟨ψ, p⟩ => by
  classical
  exact ⟨Pi.single i ψ, fun x => by rw [sum_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp [p]⟩
lemma Aff.cov (h : Aff g) : Cov a g := by simpa using Cov.wire (a := a) none h
lemma Cov.sum {J : Type} (s : Finset J) {f : J → M' → K} (h : ∀ j, Cov a (f j)) : Cov a fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Aff.const 0).cov
  | insert j s n ih => simpa [sum_insert n] using (h j).add ih
lemma Cov.mul (hf : Aff f) (hg : Aff g) (h : (∃ i, a i = f) ∨ ∃ i, a i = g) : Cov a fun x => f x * g x := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [Cov.wire (some i) hg, by simpa [mul_comm] using Cov.wire (a := a) (some i) hf]
lemma Cov.congr (h : Cov a f) (e : ∀ x, g x = f x) : Cov a g := funext e ▸ h
lemma Cov.pi {O : Type} [Fintype O] {G : M' → O → K} (h : ∀ o, Cov a fun x => G x o) (k : O → K) (φ : Dual K (O → K)) :
    Cov a fun x => φ (G x + k) - φ k := by
  classical
  exact (Cov.sum univ fun o => (h o).cmul _).congr fun x => by rw [map_add, add_sub_cancel_right, form_eq]
/-- Outputs G + k; the constants k go to v. -/
noncomputable def Layer.ofCov {j e : ℕ} (em : Option Io ↪ Cube j × Fin e) (ha : ∀ i, Aff (a i)) (G : M' → M) (k : M)
    (h : ∀ φ : Dual K M, Cov a fun x => φ (G x + k) - φ k) : Layer K M' M j e where
  gate x := G x + k
  k φ := φ k
  a c t := (Function.partialInv em (c, t)).elim 0 fun i => i.elim (.const K _ 1) fun i => (ha i).choose
  b φ c t := (Function.partialInv em (c, t)).elim 0 (h φ).choose
  spec φ x := by
    rw [← sub_eq_iff_eq_add', ← Fintype.sum_prod_type']
    refine ((h φ).choose_spec x).trans (sum_of_injOn em em.injective.injOn (by simp) (fun c _ n => ?_) fun i _ => ?_)
    · have : Function.partialInv em c = none := dif_neg (by simpa using n)
      simp [this]
    · simp only [Prod.mk.eta, Function.partialInv_left em.injective, Option.elim_some]
      congr 1
      cases i; exacts [rfl, ((ha _).choose_spec x).symm]
variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : Kp Y)
local notation "St" => Fin 5 × Y
/-- n_0..n_3 and s. -/
def ns {A : Type} [CommRing A] (y : St → A) (n : St) : A := if n.1 = 4 then y (1, n.2) * (y (3, n.2) + 1) else chi y n
def inv2 {A : Type} [CommRing A] (y t : St → A) (n : St) : A :=
  ![t (0, n.2) + t (2, n.2) + y (2, n.2) + y (4, n.2) * t (4, n.2), y (1, n.2) + (y (2, n.2) + 1) * t (3, n.2),
    t (2, n.2) + (y (0, n.2) + 1) * t (4, n.2), y (3, n.2) + (y (4, n.2) + 1) * t (0, n.2),
    y (4, n.2) + (y (0, n.2) + 1) * t (1, n.2)] n.1
/-- **the identity**, in any commutative ring of characteristic 2. -/
theorem identity {A : Type} [CommRing A] [CharP A 2] (y : St → A) : inv2 y (ns y) = chiInv y := by
  funext ⟨i, z⟩
  have t := CharTwo.two_eq_zero (R := A)
  fin_cases i <;> simp [inv2, ns, chiInv, chi]
  · linear_combination (y (2, z)) * t
  · ring
lemma Aff.lin' (L : (St → F2) →ₗ[F2] St → F2) {u : M' → St → K} (h : ∀ n, Aff fun x => u x n) (n) : Aff fun x => Seal.lin L (u x) n :=
  Aff.sum _ fun m => (h m).cmul _
lemma cov_lin (L : (St → F2) →ₗ[F2] St → F2) {u : M' → St → K} (h : ∀ n, Cov a fun x => u x n) (n) :
    Cov a fun x => Seal.lin L (u x) n := Cov.sum _ fun m => (h m).cmul _
lemma cov_p {u v w : M' → K} (hu : Aff u) (hv : Aff v) (hw : Aff w) (h : (∃ i, a i = v) ∨ ∃ i, a i = w) :
    Cov a fun x => u x + (v x + 1) * w x := ((hu.add hw).cov.add (Cov.mul hv hw h)).congr fun x => by ring
variable {u t : M' → Fin 5 × Y → K} (hu : ∀ n, Aff fun x => u x n) (ht : ∀ n, Aff fun x => t x n)
include hu
lemma cov_chi (c : ∀ j : Fin 3, ∀ z, ∃ i, a i = fun x => u x (![0, 2, 4] j, z)) (n) : Cov a fun x => chi (u x) n := by
  obtain ⟨i, z⟩ := n
  refine cov_p (hu _) (hu _) (hu _) ?_
  fin_cases i
  exacts [.inr (c 1 z), .inl (c 1 z), .inr (c 2 z), .inl (c 2 z), .inl (c 0 z)]
lemma cov_ns (c : ∀ j : Fin 3, ∀ z, ∃ i, a i = fun x => u x (![1, 3, 4] j, z)) (n) : Cov a fun x => ns (u x) n := by
  obtain ⟨i, z⟩ := n
  fin_cases i
  exacts [cov_p (hu _) (hu _) (hu _) (.inl (c 0 z)), cov_p (hu _) (hu _) (hu _) (.inr (c 1 z)),
    cov_p (hu _) (hu _) (hu _) (.inl (c 1 z)), cov_p (hu _) (hu _) (hu _) (.inl (c 2 z)),
    Cov.mul (hu _) ((hu _).add (Aff.const 1)) (.inl (c 0 z))]
include ht
lemma cov_inv (c : ∀ j : Fin 3, ∀ z, ∃ i, a i = fun x => u x (![0, 2, 4] j, z)) (n) : Cov a fun x => inv2 (u x) (t x) n := by
  obtain ⟨i, z⟩ := n
  fin_cases i
  exacts [(((ht _).add (ht _)).add (hu _)).cov.add (Cov.mul (hu _) (ht _) (.inl (c 2 z))),
    cov_p (hu _) (hu _) (ht _) (.inl (c 1 z)), cov_p (ht _) (hu _) (ht _) (.inl (c 0 z)),
    cov_p (hu _) (hu _) (ht _) (.inl (c 2 z)), cov_p (hu _) (hu _) (ht _) (.inl (c 0 z))]
omit hu ht
abbrev Cv (Y : Type) := (Fin 3 × Y) ⊕ (Fin 3 × Y)
variable {j e : ℕ} (em : Option (Cv Y) ↪ Cube j × Fin e)
/-- The stage LB: (x, y) gives (chi L x + k, y, n, s). -/
noncomputable def LB (k : St → K) : Layer K (St ⊕ St → K) (St ⊕ St ⊕ St → K) j e :=
  have h1 := Aff.lin' (u := fun (x : St ⊕ St → K) n => x (.inl n)) P.L.toLinearMap fun _ => Aff.co _
  Layer.ofCov (a := Sum.elim (fun i x => Seal.lin P.L.toLinearMap (fun n => x (.inl n)) (![0, 2, 4] i.1, i.2))
      fun i x => x (.inr (![1, 3, 4] i.1, i.2))) em (by rintro (i | i); exacts [h1 _, Aff.co _])
    (fun x => Sum.elim (chi (Seal.lin P.L.toLinearMap fun n => x (.inl n))) (Sum.elim (fun n => x (.inr n)) (ns fun n => x (.inr n))))
    (Sum.elim k 0) (Cov.pi (by
      rintro (n | n | n)
      exacts [cov_chi h1 (fun j z => ⟨.inl (j, z), rfl⟩) n, (Aff.co _).cov,
        cov_ns (u := fun (x : St ⊕ St → K) n => x (.inr n)) (fun _ => Aff.co _) (fun j z => ⟨.inr (j, z), rfl⟩) n]) _)
/-- The stage LA: (m, y, n, s) gives (chi L m + k, L^-1 chi^-1 y + k'). -/
noncomputable def LA (k k' : St → K) : Layer K (St ⊕ St ⊕ St → K) (St ⊕ St → K) j e :=
  have h1 := Aff.lin' (u := fun (x : St ⊕ St ⊕ St → K) n => x (.inl n)) P.L.toLinearMap fun _ => Aff.co _
  Layer.ofCov (a := Sum.elim (fun i x => Seal.lin P.L.toLinearMap (fun n => x (.inl n)) (![0, 2, 4] i.1, i.2))
      fun i x => x (.inr (.inl (![0, 2, 4] i.1, i.2)))) em (by rintro (i | i); exacts [h1 _, Aff.co _])
    (fun x => Sum.elim (chi (Seal.lin P.L.toLinearMap fun n => x (.inl n)))
      (Seal.lin P.L.symm.toLinearMap (inv2 (fun n => x (.inr (.inl n))) fun n => x (.inr (.inr n)))))
    (Sum.elim k k') (Cov.pi (by
      rintro (n | n)
      · exact cov_chi h1 (fun j z => ⟨.inl (j, z), rfl⟩) n
      · refine cov_lin _ (u := fun x : St ⊕ St ⊕ St → K => inv2 (fun n => x (.inr (.inl n))) fun n => x (.inr (.inr n))) ?_ n
        exact cov_inv (fun _ => Aff.co _) (fun _ => Aff.co _) fun j z => ⟨.inr (j, z), rfl⟩) _)
/-- A layer that first adds c to its input. -/
noncomputable def Layer.shift (L : Layer K M' M j e) (c : M') : Layer K M' M j e :=
  let t := (AffineEquiv.constVAdd K M' c).toAffineMap
  ⟨fun x => L.gate (c + x), L.k, fun i u => (L.a i u).comp t, fun φ i u => (L.b φ i u).comp t, fun φ x => L.spec φ (c + x)⟩
/-- 960 + 960 cover wires and a 1 fit 2^9 · 4. -/
example : Nonempty (Option (Cv (Fin 5 × Fin 64)) ↪ Cube 9 × Fin 4) := Function.Embedding.nonempty_of_card_le (by simp)
variable [CharP K 2]
lemma up_add (x y : St → F2) : up K (x + y) = up K x + up K y := funext fun _ => map_add _ _ _
lemma up_step (x : St → F2) : chi (Seal.lin P.L.toLinearMap (up K x)) = up K (chi (P.L x)) := by
  rw [← show Seal.lin P.L.toLinearMap x = P.L x from lin_F2 _ _]
  funext n; simp only [up, chi, Seal.lin, map_add, map_mul, map_sum, map_one, map_natCast]
lemma up_Bk (x : St → F2) : P.Bk (up K x) = up K (P.Bk x) := funext fun n => by
  simp only [up, Kp.Bk, chi, chiInv, Seal.lin, map_add, map_mul, map_sum, map_one, map_natCast]
/-- The constants of step k; S = 3 for twelve rounds. -/
noncomputable def LAk (S k : ℕ) := LA P em (up K (P.RC (S + 2 * k + 2))) (up K (if k < S then P.RC (S - 1 - k) else 0))
noncomputable def LBk (S k : ℕ) := (LB P em (up K (P.RC (S + 2 * k + 1)))).shift (Sum.elim (up K (if k = 0 then P.RC S else 0)) 0)
lemma aa (x : St → F2) : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _
/-- w -> In is onto and one to one. -/
theorem mid_bij (S : ℕ) : Function.Bijective fun a => chi (P.L (P.st a S)) := by
  rw [← Finite.injective_iff_bijective]
  have c : Function.Injective fun a => chi (P.L a) := Function.LeftInverse.injective P.Bk_chi
  refine c.comp (g := fun a => chi (P.L a)) ?_
  induction S with
  | zero => exact fun _ _ => id
  | succ S ih => exact fun a b e => ih (c (add_right_cancel e))
/-- In of the site that holds w. -/
noncomputable def Kp.In (S : ℕ) : (St → F2) ≃ (St → F2) := (Equiv.ofBijective _ (mid_bij P S)).symm
/-- The field gates: from w, S + 1 double stages give (Out, In), Out the permutation of In. -/
theorem gates (S : ℕ) (w : St → F2) : st (LAk P em S) (LBk P em S) (S + 1) (up K (Sum.elim w w)) =
    up K (Sum.elim (P.perm S (P.In S w)) (P.In S w)) := by
  obtain ⟨a0, rfl⟩ := (P.In S).symm.surjective w
  rw [Equiv.apply_symm_apply, show (P.In S).symm a0 = chi (P.L (P.st a0 S)) from rfl]
  have g : ∀ k (f b : St → F2), (LAk P em S k).gate ((LBk P em S k).gate (up K (Sum.elim f b))) = up K (Sum.elim
      (chi (P.L (chi (P.L ((if k = 0 then P.RC S else 0) + f)) + P.RC (S + 2 * k + 1))) + P.RC (S + 2 * k + 2))
      (P.Bk b + if k < S then P.RC (S - 1 - k) else 0)) := fun k f b => by
    funext n
    rcases n with n | n
    · refine Eq.trans ?_ (congrFun (up_add _ _) n).symm
      rw [← up_step, up_add, ← up_step, up_add]; rfl
    · refine Eq.trans ?_ (congrFun (up_add _ _) n).symm
      rw [← up_Bk, Kp.Bk, ← identity]
      simp only [LAk, LBk, LA, LB, Layer.shift, Layer.ofCov, Pi.add_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, add_zero, zero_add]
      rfl
  have : ∀ k ≤ S, st (LAk P em S) (LBk P em S) (k + 1) (up K (Sum.elim (chi (P.L (P.st a0 S))) (chi (P.L (P.st a0 S))))) =
      up K (Sum.elim (P.st a0 (S + 2 * k + 3)) (P.st a0 (S - k) + if k < S then P.RC (S - 1 - k) else 0)) := fun k => by
    induction k with
    | zero => intro _; rw [st, st, g, P.Bk_chi, if_pos rfl, add_comm (P.RC S)]; rfl
    | succ k ih =>
      intro l
      rw [st, ih (by omega), g, if_neg k.succ_ne_zero, zero_add, if_pos (show k < S from l), show S - k = S - 1 - k + 1 by omega,
        Kp.st.eq_2 _ _ (S - 1 - k), add_assoc _ (P.RC _), aa, add_zero, P.Bk_chi, show S - (k + 1) = S - 1 - k by omega]
      rfl
  rw [this S le_rfl, if_neg (lt_irrefl _), add_zero, Nat.sub_self, Kp.perm, show 3 * (S + 1) = S + 2 * S + 3 by omega]; rfl
end Seal
