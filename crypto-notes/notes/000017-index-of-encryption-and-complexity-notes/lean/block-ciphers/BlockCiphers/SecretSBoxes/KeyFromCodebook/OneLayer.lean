import BlockCiphers.LargeSBoxes.Equations.RunBackwards
import BlockCiphers.SecretSBoxes.KeyFromCodebook.Notions

/-! A layer of S-boxes is recovered from the equalities among the words that the next linear layer outputs. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)
open LargeSBoxes (inverseTable tu_inv)
variable {m u : ℕ}

theorem co_sur {S : SBox u} (h : Function.Injective S) (a : V u) : S (inverseTable S a) = a := by
  obtain ⟨x, rfl⟩ := Finite.injective_iff_surjective.1 h a
  rw [tu_inv h]
theorem co_z {a b : V u} (h : a + b = 0) : a = b := by rw [← add_add_cancel_right a b, h, zero_add]
def co2 (a b : V u) : Rw (m + 2) u := Fin.cases a (Fin.cases b fun _ => 0)
def coR (M : LinearLayer (m + 2) u) (S : Fin (m + 2) → SBox u) (l : Fin (m + 2)) : V u := ∑ i : Fin m, blk M l i.succ.succ (S i.succ.succ 0)
theorem co_two (li : LinearLayerStep) (M : LinearLayer (m + 2) u) (S : Fin (m + 2) → SBox u) (l : Fin (m + 2)) (a b : V u) :
    mx M (bx S (co2 a b)) l = blk M l 0 (S 0 a) + (blk M l (Fin.succ 0) (S (Fin.succ 0) b) + coR M S l) := by
  rw [li.sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl
section
variable (li : LinearLayerStep) {M : LinearLayer (m + 2) u} (hM : EntrywiseInvertible M) {S T : Fin (m + 2) → SBox u} (hS : ∀ i, Function.Injective (S i))
  (H : ∀ l x x', mx M (bx S x) l = mx M (bx S x') l → mx M (bx T x) l = mx M (bx T x') l)
include li hM hS H
theorem co_inj0 (f : (∑ v : V u, if T 0 v + T 0 0 = 0 then (1 : F2) else 0) = 1) : Function.Injective (T 0) := fun a b e => by
  by_contra ne
  let A : SBox u := fun v => blk M 0 0 (S 0 v)
  have iA : Function.Injective A := (li.inj hM 0 0).comp (hS 0)
  obtain ⟨w, hw⟩ := Finite.injective_iff_surjective.1 ((li.inj hM 0 (Fin.succ 0)).comp (hS (Fin.succ 0)))
    (blk M 0 (Fin.succ 0) (S (Fin.succ 0) 0) + (A a + A b))
  have hw' : blk M 0 (Fin.succ 0) (S (Fin.succ 0) w) = blk M 0 (Fin.succ 0) (S (Fin.succ 0) 0) + (A a + A b) := hw
  have key (v v' : V u) (h : A v' = A v + (A a + A b)) := H 0 (co2 v 0) (co2 v' w) (by
    rw [co_two li, co_two li, hw']
    show A v + _ = A v' + _
    rw [h]
    exact funext fun t => (show ∀ a b c d : F2, a + (b + c) = a + d + (b + d + c) by decide) _ _ _ _)
  have k1 := key a b (add_add_cancel_left _ _).symm
  rw [co_two li, co_two li, e] at k1
  have k2 := add_left_cancel k1
  have k3 (v : V u) : T 0 v = T 0 (inverseTable A (A v + (A a + A b))) := by
    have k := key v _ (co_sur iA _)
    rw [co_two li, co_two li, k2] at k
    exact li.inj hM 0 0 (add_right_cancel k)
  have z : (∑ v : V u, if T 0 v + T 0 0 = 0 then (1 : F2) else 0) = 0 := by
    refine Finset.sum_involution (fun v _ => inverseTable A (A v + (A a + A b))) (fun v _ => ?_) (fun v _ _ q => ne (iA (co_z ?_)))
      (fun _ _ => Finset.mem_univ _) fun v _ => ?_
    · rw [← k3 v]
      exact (show ∀ a : F2, a + a = 0 by decide) _
    · have q' := congrArg A q
      rw [co_sur iA] at q'
      exact add_left_cancel (q'.trans (add_zero _).symm)
    · rw [co_sur iA, add_add_cancel_right, tu_inv iA]
  rw [z] at f
  exact absurd f (by decide)
theorem co_main (f : (∑ v : V u, if T 0 v + T 0 0 = 0 then (1 : F2) else 0) = 1) : (∀ i, Function.Injective (T i)) ∧
    ∃ β : Fin (m + 2) → SBox u, (∀ l, Function.Injective (β l)) ∧ ∀ x l, mx M (bx T x) l = β l (mx M (bx S x) l) := by
  have t0 := co_inj0 li hM hS H f
  let A (l : Fin (m + 2)) : SBox u := fun v => blk M l 0 (S 0 v)
  have iA (l : Fin (m + 2)) : Function.Injective (A l) := (li.inj hM l 0).comp (hS 0)
  let ρ (l : Fin (m + 2)) (y : V u) : V u := inverseTable (A l) (y + (blk M l (Fin.succ 0) (S (Fin.succ 0) 0) + coR M S l))
  have r (l : Fin (m + 2)) (y : V u) : mx M (bx S (co2 (ρ l y) 0)) l = y := by
    rw [co_two li]
    exact (congrArg (· + _) (co_sur (iA l) _)).trans (add_add_cancel_right _ _)
  have bi (l : Fin (m + 2)) : Function.Injective fun y => mx M (bx T (co2 (ρ l y) 0)) l := fun y y' e => by
    dsimp only at e
    rw [co_two li, co_two li] at e
    rw [← r l y, ← r l y', t0 (li.inj hM l 0 (add_right_cancel e))]
  have eq (x : Rw (m + 2) u) (l : Fin (m + 2)) : mx M (bx T x) l = mx M (bx T (co2 (ρ l (mx M (bx S x) l)) 0)) l := H l _ _ (r l _).symm
  refine ⟨fun i a b e => ?_, _, bi, eq⟩
  let x (v : V u) : Rw (m + 2) u := fun j => if j = i then v else 0
  have xi (v : V u) : x v i = v := ite_eq_left rfl
  have e1 : bx T (x a) = bx T (x b) := funext fun j => by
    by_cases h : j = i
    · subst h
      exact (congrArg (T j) (xi a)).trans (e.trans (congrArg (T j) (xi b)).symm)
    · exact congrArg (T j) ((ite_eq_right h).trans (ite_eq_right h).symm)
  have e2 : mx M (bx S (x a)) = mx M (bx S (x b)) := funext fun l => bi l ((eq (x a) l).symm.trans ((congrArg (fun z => mx M z l) e1).trans (eq (x b) l)))
  exact (xi a).symm.trans ((hS i (congrFun (hM.1 (bx S (x a)) (bx S (x b)) e2) i)).trans (xi b))
end

abbrev CoD (n u : ℕ) : Type := Fin n × V u × Fin u
abbrev CoQ (n u : ℕ) : Type := Fin n × Rw n u × Rw n u
def coT {n : ℕ} (w : CoD n u → F2) : Fin n → SBox u := fun i v t => w (i, v, t)
def coΛ {n : ℕ} (M : LinearLayer n u) (p : (CoQ n u → F2) × (CoD n u → F2)) (r : CoQ n u × Fin u) : F2 :=
  (p.1 r.1 + 1) * (mx M (bx (coT p.2) r.1.2.1) r.1.1 r.2 + mx M (bx (coT p.2) r.1.2.2) r.1.1 r.2)
def coF (w : CoD (m + 2) u → F2) : F2 := ∑ v : V u, if coT w 0 v + coT w 0 0 = 0 then (1 : F2) else 0
theorem co_add (li : LinearLayerStep) {n : ℕ} (M : LinearLayer n u) (a : CoQ n u → F2) (w w' : CoD n u → F2) : coΛ M (a, w + w') = coΛ M (a, w) + coΛ M (a, w') := by
  have e (x : Rw n u) : mx M (bx (coT (w + w')) x) = mx M (bx (coT w) x) + mx M (bx (coT w') x) := li.add M (bx (coT w) x) (bx (coT w') x)
  funext r
  unfold coΛ
  dsimp only
  rw [e, e]
  exact (show ∀ a b c d e : F2, a * (b + c + (d + e)) = a * (b + d) + a * (c + e) by decide) _ _ _ _ _
theorem co_cΛ (li : LinearLayerStep) {n : ℕ} (M : LinearLayer n u) : HasCirc (coΛ M) (Fintype.card (CoQ n u × Fin u) * (4 * (n * u) ^ 2 + 3)) := by
  have a (x : Rw n u) (l : Fin n) (t : Fin u) : HasCirc (fun p : (CoQ n u → F2) × (CoD n u → F2) => mx M (bx (coT p.2) x) l t) (2 * (n * u) ^ 2) :=
    IsProj.comp_circ (g := fun y : Rw n u => y l t) (by fun_prop) ((li.circ M).comp_proj
      (f := fun p : (CoQ n u → F2) × (CoD n u → F2) => (fun i t => p.2 (i, x i, t) : Rw n u)) (by fun_prop))
  refine HasCirc.pi_const (δ := fun _ => F2) fun r => ?_
  have b := (IsProj.hasCirc (s := 0) (f := fun p : (CoQ n u → F2) × (CoD n u → F2) => p.1 r.1) (by fun_prop)).op (fun a b => (a + 1) * b)
    ((a r.1.2.1 r.1.1 r.2).op (· + ·) (a r.1.2.2 r.1.1 r.2))
  exact HasCirc.mono (f := fun p => coΛ M p r) b (by omega)
theorem co_cF : HasCirc (coF (m := m) (u := u)) (2 ^ u * (3 * u + 1)) := by
  have l : len (V u) = u := by simp
  have c : Fintype.card (V u) = 2 ^ u := by simp
  have a (v : V u) : HasCirc (fun w : CoD (m + 2) u → F2 => coT w 0 v) 0 :=
    IsProj.hasCirc (f := fun w : CoD (m + 2) u → F2 => (fun t => w (0, v, t) : V u)) (by fun_prop)
  have b (v : V u) : HasCirc (fun w : CoD (m + 2) u → F2 => if coT w 0 v + coT w 0 0 = 0 then (1 : F2) else 0) (3 * u) :=
    (HasCirc.eqTest ((a v).add (a 0)) ((IsProj.const (0 : V u)).hasCirc (s := 0))).mono (by rw [l]; omega)
  have d := HasCirc.sum Finset.univ fun v _ => b v
  rw [Finset.card_univ, c] at d
  exact HasCirc.mono (f := coF) d (by simp)

theorem oneLayerStep (li : LinearLayerStep) (de : LowDegreeStep) (un : KernelVectorStep) : OneLayerStep := by
  obtain ⟨c, un⟩ := un
  refine ⟨11 * c, fun n u M hn hu hM => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have cV : Fintype.card (V u) = 2 ^ u := by simp
  have t1 : u ≤ (m + 2) * u := Nat.le_mul_of_pos_left _ (by omega)
  have t2 : m + 2 ≤ (m + 2) * u := Nat.le_mul_of_pos_right _ hu
  have cW : Fintype.card (Rw (m + 2) u) ≤ 2 ^ ((m + 2) * u) := by rw [Fintype.card_fun, cV, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  have cΛ := co_cΛ li M
  generalize (m + 2) * u = y at t1 t2 cW cΛ
  have p1 := pbl t1
  have p2 := pbl t2
  have cR : Fintype.card (CoQ (m + 2) u × Fin u) ≤ 2 ^ (y + (y + y) + y) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact pbm (pbm p2 (pbm cW cW)) p1
  have s1 : 4 * y ^ 2 + 3 ≤ 2 ^ (3 + (y + y)) := by
    have a := pbm (pbl (le_refl y)) (pbl (le_refl y))
    have b := Nat.two_pow_pos (y + y)
    rw [pow_two]
    exact pbs 3 (c := 8) (by omega)
  have s2 : 3 * u + 1 ≤ 2 ^ (2 + y) := pbs 2 (c := 4) (by omega)
  obtain ⟨B, hB, ok⟩ := un (CoQ (m + 2) u → F2) (CoD (m + 2) u) (CoQ (m + 2) u × Fin u) {S : Fin (m + 2) → SBox u // ∀ i, Function.Injective (S i)}
    (coΛ M) coF (fun S => rel M S.1) u (10 * y)
    (by rw [Fintype.card_prod, Fintype.card_prod, cV, Fintype.card_fin, Fintype.card_fin]; exact pbu _ (pbm p2 (pbm (pbp t1) p1)))
    (pbu _ cR)
    (by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun, Fintype.card_fun, cV, Fintype.card_fin, ← pow_mul, ← pow_mul]
      exact pbp (pbu _ (pbm p1 (pbm (pbp t1) p2))))
    (by omega) (co_add li M) (cΛ.mono (pbu _ (pbm cR s1))) (co_cF.mono (pbu _ (pbm (pbp t1) s2)))
    (de.count _ (V u) u (fun v w => coT w 0 v + coT w 0 0) fun v a b => add_add_add_comm (coT a 0 v) (coT b 0 v) (coT a 0 0) (coT b 0 0))
    fun S => ⟨fun d => S.1 d.1 d.2.1 d.2.2, funext fun r => by
      show (rel M S.1 r.1 + 1) * (mx M (bx S.1 r.1.2.1) r.1.1 r.2 + mx M (bx S.1 r.1.2.2) r.1.1 r.2) = 0
      unfold rel
      split
      · next h => rw [h]; exact (show ∀ a : F2, (0 + 1) * (a + a) = 0 by decide) _
      · exact (show ∀ a : F2, (1 + 1) * a = 0 by decide) _,
    (Finset.sum_eq_single 0 (fun v _ ne => ite_eq_right fun h => ne (S.2 0 (co_z h))) fun h => absurd (Finset.mem_univ _) h).trans
      (ite_eq_left (funext fun t => (show ∀ a : F2, a + a = 0 by decide) _))⟩
  have pj : IsProj (coT (n := m + 2) (u := u)) := by unfold coT; fun_prop
  have t5 : c ≤ c * y := Nat.le_mul_of_pos_right _ (by omega)
  have t6 : 11 * c * y = c * (10 * y) + c * y := by ring
  refine ⟨fun a => coT (B a), (pj.comp_circ hB).mono (pbp (by omega)), fun S hS => co_main li hM hS (fun l x x' e => funext fun t => ?_) (ok ⟨S, hS⟩).2⟩
  have k : (rel M S (l, x, x') + 1) * (mx M (bx (coT (B (rel M S))) x) l t + mx M (bx (coT (B (rel M S))) x') l t) = 0 := congrFun (ok ⟨S, hS⟩).1 ((l, x, x'), t)
  rw [show rel M S (l, x, x') = 0 from ite_eq_left e] at k
  exact (show ∀ a b : F2, (0 + 1) * (a + b) = 0 → a = b by decide) _ _ k

end BlockCiphers.SecretSBoxes
