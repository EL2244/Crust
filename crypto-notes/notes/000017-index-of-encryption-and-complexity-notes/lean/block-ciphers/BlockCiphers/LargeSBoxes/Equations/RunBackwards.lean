import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! Running the chain backwards turns a message and its tag into an equation for the inverse of the S-box. A short list
of candidate solutions gives a permutation with the right tags. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open KeySearch (pbm pbu pbl pbp pbs)

section
variable {α K : Type} {L : ℕ}
def tu_pk (k₀ : K) (t : α × K → F2) (w : α × (Fin L → K)) : ℕ → K
  | 0 => k₀
  | i + 1 => if h : i < L then (if t (w.1, w.2 ⟨i, h⟩) = 1 then w.2 ⟨i, h⟩ else tu_pk k₀ t w i) else tu_pk k₀ t w i

theorem tu_pk_ok {k₀ : K} {t : α × K → F2} {w : α × (Fin L → K)} {l : Fin L}
    (hl : t (w.1, w.2 l) = 1) : ∀ i, l.1 < i → t (w.1, tu_pk k₀ t w i) = 1
  | 0, h => by omega
  | i + 1, h => by
    unfold tu_pk
    split
    · next lt =>
      split
      · next e => exact e
      · next e =>
        refine tu_pk_ok hl i ?_
        rcases (by omega : l.1 < i ∨ l.1 = i) with x | x
        · exact x
        · exact absurd (by subst x; exact hl) e
    · exact tu_pk_ok hl i (by have := l.2; omega)

theorem tu_pk_circ [Bits α] [Bits K] (k₀ : K) {t : α × K → F2} {s : ℕ} (ht : HasCirc t s) :
    ∀ i, HasCirc (fun w : α × (Fin L → K) => tu_pk k₀ t w i) (i * (s + 3 * len K))
  | 0 => (IsProj.const _).hasCirc
  | i + 1 => by
    have ih := tu_pk_circ k₀ ht i
    by_cases h : i < L
    · have c := ht.comp_proj (f := fun w : α × (Fin L → K) => (w.1, w.2 ⟨i, h⟩)) (by fun_prop)
      have r := HasCirc.ite c (IsProj.hasCirc (s := 0) (f := fun w : α × (Fin L → K) => w.2 ⟨i, h⟩) (by fun_prop)) ih
      refine (r.congr fun x => ?_).mono ?_
      · simp only [tu_pk, dite_eq_left h]
      · rw [Nat.add_mul]; omega
    · refine (ih.congr fun x => ?_).mono (Nat.mul_le_mul_right _ (by omega))
      simp only [tu_pk, dite_eq_right h]
end

variable {u R M : ℕ}
theorem tu_inv {S : SBox u} (h : Function.Injective S) (a : V u) : inverseTable S (S a) = a := by
  unfold inverseTable
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun x _ ne => ite_eq_right fun e => ne (h e)]
  exact ite_eq_left rfl
theorem tu_inv2 {S : SBox u} (h : Function.Injective S) : inverseTable (inverseTable S) = S := by
  have sj : Function.Surjective S := ((Fintype.bijective_iff_injective_and_card S).2 ⟨h, rfl⟩).2
  have j : Function.Injective (inverseTable S) := fun a b e => by
    obtain ⟨x, rfl⟩ := sj a
    obtain ⟨y, rfl⟩ := sj b
    rw [tu_inv h, tu_inv h] at e
    rw [e]
  funext x
  have := tu_inv j (S x)
  rwa [tu_inv h] at this
theorem tu_last (S : SBox u) (x : Fin (R + 1) → V u) : cbcChain S x = S (cbcChain S (fun i : Fin R => x i.castSucc) + x (Fin.last R)) :=
  Fin.foldl_succ_last _ _
theorem tu_law {S : SBox u} (h : Function.Injective S) :
    (law fun x : Fin (R + 1) → V u => ((cbcChain S x, fun i => x i.castSucc) : V u × (Fin R → V u))) = unif _ := by
  refine law_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩)
  · have e2 : (fun i : Fin R => x i.castSucc) = fun i => y i.castSucc := congrArg Prod.snd e
    have e1 : cbcChain S x = cbcChain S y := congrArg Prod.fst e
    rw [tu_last, tu_last, e2] at e1
    have e3 := add_left_cancel (h e1)
    funext i
    induction i using Fin.lastCases with
    | last => exact e3
    | cast i => exact congrFun e2 i
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun (α := Fin R), Fintype.card_fin, Fintype.card_fin, pow_succ, Nat.mul_comm]

abbrev tu_In (u R M : ℕ) : Type := (Fin M → Fin R → V u) × (Fin M → V u)
def tu_test (p : tu_In u R M × SBox u) : F2 :=
  if ((fun a => inverseTable p.2 (p.2 a), fun i => cbcChain p.2 (p.1.1 i)) : SBox u × (Fin M → V u)) = (fun a => a, p.1.2) then 1 else 0
theorem tu_test_circ {g : ℕ} (h1 : HasCirc (fun p : SBox u × (Fin R → V u) => cbcChain p.1 p.2) g) (h2 : HasCirc (inverseTable (u := u)) g) :
    HasCirc (tu_test (u := u) (R := R) (M := M)) (2 ^ u * (g + 2 ^ u * (3 * u)) + M * g + 2 * (2 ^ u * u + M * u)) := by
  have a (a : V u) : HasCirc (fun p : tu_In u R M × SBox u => inverseTable p.2 (p.2 a)) (g + 2 ^ u * (3 * u)) :=
    (HasCirc.lookup (t := 0) (h2.comp_proj (f := fun p : tu_In u R M × SBox u => p.2) (by fun_prop))
      (IsProj.hasCirc (f := fun p : tu_In u R M × SBox u => p.2 a) (by fun_prop))).mono (by simp; omega)
  have b (i : Fin M) : HasCirc (fun p : tu_In u R M × SBox u => cbcChain p.2 (p.1.1 i)) g :=
    h1.comp_proj (f := fun p : tu_In u R M × SBox u => (p.2, p.1.1 i)) (by fun_prop)
  have a' := HasCirc.pi_const (δ := fun _ : V u => V u) (f := fun (p : tu_In u R M × SBox u) a => inverseTable p.2 (p.2 a)) a
  have b' := HasCirc.pi_const (δ := fun _ : Fin M => V u) (f := fun (p : tu_In u R M × SBox u) i => cbcChain p.2 (p.1.1 i)) b
  have t := HasCirc.eqTest (t := 0) (a'.prodMk b')
    (IsProj.hasCirc (f := fun p : tu_In u R M × SBox u => ((fun a => a, p.1.2) : SBox u × (Fin M → V u))) (IsProj.prodMk (IsProj.const _) (by fun_prop)))
  exact t.mono (by simp)

theorem backwardStep (ma : CircuitSizeStep) : BackwardStep := by
  obtain ⟨c, ma⟩ := ma
  refine ⟨2 * c + 10, fun u R M s τ hu hR hM ow L _ C hL hC => ?_⟩
  have p0 := Nat.two_pow_pos τ
  obtain ⟨h1, h2, -⟩ := ma u (R + 1) (τ + 1) (by omega) (by rw [pow_succ]; omega)
  have eg : (2 * c + 10) * τ + (2 * c + 10) = c * (τ + 1) + c + (10 * τ + 10) + c * τ := by ring
  rw [eg] at ow
  generalize c * (τ + 1) + c = g at h1 h2 ow
  generalize c * τ = g' at ow
  let e := Fintype.equivFin L
  let π (w : tu_In u (R + 1) M) : (Fin M → V u × (Fin R → V u)) × (Fin M → V u) :=
    (fun i => (w.2 i, fun j => w.1 i j.castSucc), fun i => w.1 i (Fin.last R))
  have hπ : IsProj π := by unfold π; fun_prop
  have iv := HasCirc.pi_const (δ := fun _ : Fin (Fintype.card L) => SBox u) (f := fun (k : L → SBox u) l => inverseTable (k (e.symm l)))
    fun l => h2.comp_proj (IsProj.apply (δ := fun _ : L => SBox u) _)
  rw [Fintype.card_fin] at iv
  have cc := HasCirc.share (iv.comp (hC.comp_proj hπ))
    (tu_pk_circ (L := Fintype.card L) (0 : SBox u) (tu_test_circ (M := M) h1 h2) (Fintype.card L))
  have lK : len (SBox u) = 2 ^ u * u := by simp
  rw [lK] at cc
  have hL' := pbu (3 * τ) hL
  have gg : 2 ^ g ≤ 2 ^ g := le_rfl
  have b1 := pbu (g + 2 * τ) gg
  have b2 := pbu (g + 2 * τ) (pbm (pbp hu) (pbl hu))
  have b3 : 2 ^ g + 2 ^ u * (3 * u) ≤ 2 ^ (2 + (g + 2 * τ)) := pbs 2 (c := 4) (by rw [Nat.mul_left_comm]; omega)
  have b4 := pbu (g + 3 * τ + 2) (pbm (pbp hu) b3)
  have b5 := pbu (g + 3 * τ + 2) (pbm hM gg)
  have b6 := pbu (g + 3 * τ + 2) b2
  have b7 := pbu (g + 3 * τ + 2) (pbm hM (pbl hu))
  have b8 : 2 ^ u * (2 ^ g + 2 ^ u * (3 * u)) + M * 2 ^ g + 2 * (2 ^ u * u + M * u) + 3 * (2 ^ u * u) ≤ 2 ^ (4 + (g + 3 * τ + 2)) :=
    pbs 4 (c := 16) (by omega)
  have b9 := pbu (g + 6 * τ + 6) (pbm hL' b8)
  have b10 := pbu (g + 6 * τ + 6) (pbm hL' gg)
  have b11 := pbu (g + (10 * τ + 10) + g') (pbs 1 (c := 2) (x := g + 6 * τ + 6) le_rfl)
  obtain ⟨S, hS, w⟩ := ow _ (cc.mono (by omega))
  refine ⟨inverseTable S, lt_of_le_of_lt ?_ w⟩
  rw [← law_pi_unif (K := fun _ : Fin M => Fin (R + 1) → V u) fun _ => tu_law hS, pr_law]
  refine Law.pr_mono _ fun x ⟨l, hl⟩ => ?_
  have ev : π (x, fun i => cbcChain S (x i)) = equations (backwardChain u R) M (inverseTable S) fun i => (cbcChain S (x i), fun j => x i j.castSucc) := by
    refine Prod.ext rfl (funext fun i => ?_)
    show x i (Fin.last R) = inverseTable S (cbcChain S (x i)) + cbcChain (inverseTable (inverseTable S)) fun j => x i j.castSucc
    rw [tu_inv2 hS, tu_last S (x i), tu_inv hS]
    exact funext fun t => (show ∀ a b : F2, b = a + b + a by decide) _ _
  have ok := tu_pk_ok (k₀ := (0 : SBox u)) (t := tu_test (u := u) (R := R + 1) (M := M))
    (w := ((x, fun i => cbcChain S (x i)), fun l => inverseTable (C (π (x, fun i => cbcChain S (x i))) (e.symm l)))) (l := e l) (by
      show tu_test ((x, fun i => cbcChain S (x i)), inverseTable (C (π (x, fun i => cbcChain S (x i))) (e.symm (e l)))) = 1
      have hl' : C (equations (backwardChain u R) M (inverseTable S) fun i => (cbcChain S (x i), fun j => x i j.castSucc)) l = inverseTable S := hl
      rw [e.symm_apply_apply, ev, hl', tu_inv2 hS]
      have id' : (fun a => inverseTable S (S a)) = fun a => a := funext (tu_inv hS)
      unfold tu_test
      refine ite_eq_left ?_
      exact congrArg (fun f : SBox u => ((f, fun i => cbcChain S (x i)) : SBox u × (Fin M → V u))) id') _ (e l).2
  have one (p : Prop) [Decidable p] : (if p then (1 : F2) else 0) = 1 → p := fun h => by
    by_contra c
    rw [ite_eq_right c] at h
    exact absurd h (by decide)
  have q := one _ ok
  have q1 := congrFun (congrArg Prod.fst q)
  exact ⟨fun a b ab => (q1 a).symm.trans ((congrArg (inverseTable _) ab).trans (q1 b)), congrFun (congrArg Prod.snd q)⟩

end BlockCiphers.LargeSBoxes
