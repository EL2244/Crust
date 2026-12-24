import Reproof.RecursiveCircuit
import Reproof.RecursiveGadgets
/-! Programs for the two blocks exist, with a count of their products. -/
open Finset Classical Polynomial Module
set_option synthInstance.maxSize 4096
noncomputable section
namespace Reproofs
variable {F : Type} [Field F]

namespace Par
variable (P : Par F)
/-- input wires of a child block, and of the circuit -/
def inWires : ℕ := 2 + P.nx + P.n + P.t + P.e * (2 * P.κ + 2) + P.L.card * P.σ
  + (P.I.card + P.t) + (2 * (P.I.card + P.t) + P.I.card - 2) + P.t * (2 * P.κ + 2 + P.e)
def allWires : ℕ := P.nx + P.n + 1 + 2 * P.inWires + P.nw + 4 * P.n + P.e' + P.e' * P.n
def assertions : ℕ := 2 * (2 + P.t * (P.σ + 2)) + P.na + P.n + 1
/-- inputs with the challenges, and with the shared state -/
abbrev ChildW := P.In × ((Fin 2 × Fin P.κ → F) × F) × (Fin P.t → F)
abbrev AccW := P.AccIn × (Fin P.r → F)
end Par
namespace Hashes
variable {P : Par F} (H : Hashes P)
/-- products of a child block -/
def childCost : ℕ := H.first.k + H.query.k + 2 * (P.nx + P.n + 3) +
  P.t * (H.leaf.k + P.L.card * (3 + P.σ) + P.e * (2 * P.κ + 2) + P.σ + 2 * (P.I.card + P.t)
    + 2 * (2 * (P.I.card + P.t) + P.I.card - 2) + 3 * P.κ + 3 * P.I.card + P.nr + 2)
/-- products of the accumulation block -/
def accCost : ℕ := H.pad.k + H.seed.k + ∑ i ∈ range (P.n + 1), (H.G i).k + P.e' * P.n + 3 * P.n + 2
  + 2 * (P.t + 1) * (2 ^ P.nb + 2 ^ P.nl + 3 * P.n + 4)
def gates : ℕ := 2 * H.childCost + H.app.k + H.accCost + 1
/-- the wires fit in κ × I and the rows in 2^nr -/
def Fits : Prop := 1 + P.allWires + H.gates ≤ P.κ * P.I.card ∧
  P.nx + P.n + 2 + 2 * H.gates + P.assertions ≤ 2 ^ P.nr
end Hashes

section
variable {U Y : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y] {s : ℕ}
@[fun_prop] theorem Aff.extend {α β : Type} (e : α → β) {f : U → α → F} (h : Aff F f) :
    Aff F fun u => Function.extend e (f u) 0 :=
  Aff.pi fun z => by
    simp only [Function.extend_def]
    split_ifs <;> fun_prop

theorem Comp.polyEval {m : ℕ} {c : U → Fin m → F} {z : U → F} (hc : Aff F c) (hz : Aff F z) :
    Comp F (2 * m) fun u => (poly (c u)).eval (z u) :=
  ((((Comp.powers m).on (f := fun u => (1, z u)) (by fun_prop)).bind
    (Comp.dot (f := fun v => c v.1) (g := fun v => v.2) (by fun_prop) (by fun_prop))).mono
    (by simp; omega)).congr fun u => by simp [poly, eval_finsetSum]
theorem Comp.smul' [FiniteDimensional F Y] {f : U → F} {g : U → Y} (hf : Aff F f) (hg : Comp F s g) :
    Comp F (s + finrank F Y) fun u => f u • g u :=
  hg.bind (Comp.smul (f := fun v => f v.1) (g := fun v => v.2) (by fun_prop) (by fun_prop))
theorem Comp.ext3 {κ : Type} [Fintype κ] {f : U → Fin 2 × κ → F} (h : Aff F f) :
    Comp F (Fintype.card κ) fun u => ext3 (f u) := by
  have := (Comp.pi (f := fun u k => f u (0, k) * f u (1, k)) fun k =>
    Comp.mul₀ (by fun_prop) (by fun_prop)).post (g := fun (v : U × (κ → F)) (p : Fin 3 × κ) =>
      if p.1 = 0 then f v.1 (0, p.2) else if p.1 = 1 then f v.1 (1, p.2) else v.2 p.2) (by fun_prop)
  refine (this.mono (by simp)).congr fun u => funext fun ⟨b, k⟩ => ?_
  fin_cases b <;> rfl

theorem sum_pad {m n : ℕ} (h : m ≤ n) (f : Fin m → F) (g : ℕ → F) :
    ∑ i : Fin n, g i * pad f i = ∑ i : Fin m, g i * f i := by
  rw [Fin.sum_univ_eq_sum_range fun i => g i * pad f i, ← sum_subset (range_mono h),
    ← Fin.sum_univ_eq_sum_range fun i => g i * pad f i]
  · simp [pad]
  · intro i _ hi; rw [pad, dif_neg (by simpa using hi), mul_zero]

/-- outputs can be made gate outputs, at one product each -/
theorem Gates.copy {k : ℕ} (gs : Gates F U k) : ∀ {m : ℕ} (a : U × (Fin k → F) → Fin m → F), Aff F a →
    ∃ (gs' : Gates F U (k + m)) (w : Fin m → Fin (k + m)) (e : Fin k → Fin (k + m)),
      (∀ u i, gs'.run u (e i) = gs.run u i) ∧ ∀ u j, gs'.run u (w j) = a (u, gs.run u) j
  | 0, _, _ => ⟨gs, Fin.elim0, id, fun _ _ => rfl, fun _ j => j.elim0⟩
  | m + 1, a, ha => by
    obtain ⟨gs', w, e, h1, h2⟩ := gs.copy (fun v => Fin.tail (a v)) (by fun_prop)
    obtain ⟨b, hb⟩ : Aff F fun v : U × (Fin (k + m) → F) => a (v.1, fun i => v.2 (e i)) 0 := by
      fun_prop
    refine ⟨gs'.snoc b (AffineMap.const _ _ 1), Fin.cons 0 fun j => (w j).succ, fun i => (e i).succ,
      h1, fun u j => Fin.cases ?_ (h2 u) j⟩
    simp [run, hb, h1]
end

namespace Hashes
variable {P : Par F} (H : Hashes P)

theorem child_comp (h : P.nx + (P.n + 1) + 1 ≤ 2 ^ P.nr) : Comp F H.childCost H.childFun := by
  have a := (Comp.prog H.first).on (f := fun u : P.In => ((u.1.2.1, u.1.2.2.2), u.1.2.2.1.1, u.1.2.2.1.2.1))
    (by fun_prop)
  have b := (Comp.prog H.query).on (f := fun u : P.In =>
    (((u.1.2.1, u.1.2.2.2), u.1.2.2.1.1, u.1.2.2.1.2.1), u.1.2.2.1.2.2.1)) (by fun_prop)
  have c1 := Comp.mul₀ (F := F) (f := fun v : P.ChildW => v.1.1.1) (g := fun v => v.1.1.1 - 1)
    (by fun_prop) (by fun_prop)
  have c2 : Comp F _ fun v : P.ChildW => v.1.1.1 * (∑ a ∈ P.I, (poly v.1.1.2.2.1.2.2.1.2).eval a
      - ∑ ρ : Fin _, v.2.1.2 ^ ((ρ : ℕ) + 1) * P.xhat (v.1.1.2.1, v.1.1.2.2.2) ρ) :=
    (Comp.aff (by fun_prop)).mul ((Comp.aff (by
      simp only [poly, eval_finsetSum, eval_monomial]; fun_prop)).sub
      ((((Comp.powers _).on (f := fun v : P.ChildW => (v.2.1.2, v.2.1.2)) (by fun_prop)).bind
        (Comp.dot (f := fun v => v.2) (g := fun v =>
          (Fin.cons 1 (P.pub (v.1.1.1.2.1, v.1.1.1.2.2.2)) : Fin (_ + 1) → F)) (by fun_prop)
          (by unfold Par.pub; fun_prop))).congr fun v => by
            simp only [← pow_succ']; exact (sum_pad h _ fun i => v.2.1.2 ^ (i + 1)).symm))
  have c3 : ∀ j, Comp F _ fun v : P.ChildW => v.1.1.1 • (∑ a, Par.lag P.L (v.2.2 j) a • v.1.1.2.2.1.2.1 a
      - H.leaf.eval (v.2.2 j, (v.1.1.2.2.1.2.2.2 j).1 + keyOf v.1.1.2.2.1.1 (v.1.1.2.2.1.2.2.2 j).2,
        (v.1.1.2.2.1.2.2.2 j).2)) := fun j =>
    Comp.smul' (by fun_prop) ((((Comp.lagrange P.L).on (f := fun v : P.ChildW => v.2.2 j) (by fun_prop)).bind
      (Comp.comb (f := fun v => v.2) (g := fun v => v.1.1.1.2.2.1.2.1) (by fun_prop) (by fun_prop))).sub
      ((Comp.prog H.leaf).comp ((Comp.comb (f := fun v : P.ChildW => (v.1.1.2.2.1.2.2.2 j).2)
        (g := fun v => v.1.1.2.2.1.1) (by fun_prop) (by fun_prop)).post
        (g := fun v => (v.1.2.2 j, (v.1.1.1.2.2.1.2.2.2 j).1 + v.2, (v.1.1.1.2.2.1.2.2.2 j).2))
        (by fun_prop))))
  have c4 : ∀ j, Comp F _ fun v : P.ChildW => v.1.1.1 * ((poly v.1.1.2.2.1.2.2.1.1).eval (v.2.2 j)
      - ((v.1.1.2.2.1.2.2.2 j).1.2.1 + ∑ i, v.2.1.1 i * (v.1.1.2.2.1.2.2.2 j).1.1 i)) := fun j =>
    (Comp.aff (by fun_prop)).mul ((Comp.polyEval (by fun_prop) (by fun_prop)).sub
      ((Comp.aff (by fun_prop)).add (Comp.dot (by fun_prop) (by fun_prop))))
  have c5 : ∀ j, Comp F _ fun v : P.ChildW => v.1.1.1 * ((poly v.1.1.2.2.1.2.2.1.2).eval (v.2.2 j)
      - ((v.1.1.2.2.1.2.2.2 j).1.2.2 + v.1.2 j)) := fun j =>
    (Comp.aff (by fun_prop)).mul ((Comp.polyEval (by fun_prop) (by fun_prop)).sub
      (Comp.aff (by fun_prop)))
  have c6 : ∀ j, Comp F _ fun v : P.ChildW => (((v.2.1.2, fun i => v.2.1.2 ^ 2 ^ (i : ℕ),
      ext3 (v.1.1.2.2.1.2.2.2 j).1.1, Par.lag P.I (v.2.2 j)) : P.Desc), v.1.2 j) := fun j =>
    ((Comp.aff (by fun_prop)).pair (((Comp.squares _).on (by fun_prop)).pair
      ((Comp.ext3 (by fun_prop)).pair ((Comp.lagrange P.I).on (by fun_prop))))).pair
      (Comp.aff (by fun_prop))
  have d := (a.pair b).bind ((c1.pair (c2.pair (Comp.pi (f := fun v j => (_, _, _)) fun j =>
    (c3 j).pair ((c4 j).pair (c5 j))))).pair ((Comp.pi (f := fun v j => _) c6).pair
      (Comp.aff (f := fun v : P.ChildW => v.1.1.2.2.2) (by fun_prop))))
  refine d.mono (le_of_eq ?_)
  simp [childCost]; ring

theorem E_comp {U : Type} [AddCommGroup U] [Module F U] {c : U → P.Claims} {ρ : U → P.Pt}
    (hc : Aff F c) (hρ : Aff F ρ) (a) :
    Comp F (2 ^ P.nb + 2 ^ P.nl + 3 * P.n + 1) (fun u => P.E (P.claim (c u) a).1 (ρ u)) ∧
      Aff F fun u => (P.claim (c u) a).2 := by
  cases a with
  | none =>
    refine ⟨?_, by simp only [Par.claim]; fun_prop⟩
    exact ((Comp.prodFin _).comp (Comp.pi (f := fun u i => _) fun i => (Comp.mul₀
      (f := fun u => (c u).2.1 i) (g := fun u => ρ u i) (by fun_prop) (by fun_prop)).add
      (Comp.mul₀ (f := fun u => 1 - (c u).2.1 i) (g := fun u => 1 - ρ u i) (by fun_prop)
        (by fun_prop)))).mono (by generalize 2 ^ P.nb + 2 ^ P.nl = a; simp; omega)
  | some j =>
    refine ⟨?_, by simp only [Par.claim]; fun_prop⟩
    have a := (Comp.prodFin _).comp (Comp.pi (f := fun u i => _) fun i =>
      (Comp.aff (f := fun _ => (1 : F)) (by fun_prop)).add (Comp.mul₀
        (f := fun u => ρ u (Fin.castAdd _ i)) (g := fun u => ((c u).1 j).1.2.1 i - 1)
        (by fun_prop) (by fun_prop)))
    have b := (Comp.mle _).on (f := fun u => (Function.extend P.blk ((c u).1 j).1.2.2.1 0,
      fun i => ρ u ((i.castAdd _).natAdd _))) (by fun_prop)
    have d := (Comp.mle _).on (f := fun u => (Function.extend P.pnt ((c u).1 j).1.2.2.2 0,
      fun i => ρ u ((i.natAdd _).natAdd _))) (by fun_prop)
    refine (((Comp.aff (f := fun u => ((c u).1 j).1.1) (by fun_prop)).mul a).mul (b.mul d)).mono ?_
    have := Nat.one_le_two_pow (n := P.nb)
    have := Nat.one_le_two_pow (n := P.nl)
    simp [Par.n]; omega

theorem acc_comp : Comp F (H.accCost - (P.n + 2)) H.accFun := by
  have a := (Comp.prog H.seed).comp (((Comp.prog H.pad).comp ((Comp.comb
    (f := fun u : P.AccIn => u.2.2.2.2.1) (g := fun u => u.2.2.2.2.2.1) (by fun_prop) (by fun_prop)).post
    (g := fun v => (v.1.2.2.1 + v.1.2.2.2.1 + v.2, v.1.2.2.2.2.1)) (by fun_prop))).post
    (g := fun v => (v.1.1.1, v.1.2.1, v.1.2.2.2.2.2.1, v.1.2.2.2.1, v.2)) (by fun_prop))
  have g := Comp.pi' (f := fun (v : P.AccW) (i : Fin P.n) => _) fun i => (Comp.prog (H.G (i + 1))).on
    (f := fun v : P.AccW => (v.2, fun j => if j ≤ i then v.1.2.2.2.2.2.2 j else 0)) (by fun_prop)
  have p := (Comp.powers P.n'').comp (((Comp.prog (H.G 0)).on (f := fun v : P.AccW => (v.2, 0))
    (by fun_prop)).post (g := fun v => (1, v.2)) (by fun_prop))
  have e := fun ι => E_comp (c := fun v : P.AccW × (Fin P.n'' → F) => (v.1.1.2.1 (P.idx ι).1).2) (ρ := fun v => v.1.1.1.2.1)
    (by fun_prop) (by fun_prop) (P.idx ι).2
  have u := (Comp.pi (f := fun v ι => _) fun ι => (e ι).1).bind
    (Comp.dot (f := fun v => v.1.2) (g := fun v => v.2) (by fun_prop) (by fun_prop))
  have y := (Comp.gamEnd _).comp ((Comp.dot (f := fun v : P.AccW × (Fin P.n'' → F) => v.2) (by fun_prop)
    (Aff.pi fun ι => (e ι).2)).post (g := fun v => (v.1.1.1.1.2.1, v.1.1.1.2.2.2.2.2.2, v.2))
    (by fun_prop))
  refine ((a.bind (g.pair (p.bind (u.pair y)))).mono (le_of_eq ?_)).congr fun v => ?_
  · rw [accCost, sum_range_succ', ← Fin.sum_univ_eq_sum_range fun i => (H.G (i + 1)).k]
    refine (Nat.sub_eq_of_eq_add ?_).symm
    simp [Par.n'']; ring
  · refine Prod.ext (funext fun i => ?_) (by simp only [one_mul]; rfl)
    have l : (sofar v.2.2.2.2.2.2 i).length = i + 1 := by simp [sofar]
    simp only [accFun, chain, l]
    congr 2
    funext j
    split_ifs with h
    · have : (j : ℕ) < i + 1 := Nat.lt_succ_of_le h
      simp [sofar, this]
    · have : ¬ (j : ℕ) < i + 1 := fun c => h (Nat.le_of_lt_succ c)
      simp [sofar, List.getElem?_take, this]

/-- programs for the two blocks exist and fit -/
theorem build (ok : P.OK) (h : H.Fits) : Nonempty (Build H) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨pc, hc, ec⟩ := H.child_comp (by omega)
  obtain ⟨pa, ha, ea⟩ := H.acc_comp
  obtain ⟨gs, w, -, -, hw⟩ := pa.gates.copy (m := P.n + 2)
    (fun v => Fin.cons (pa.out v).2.1 (Fin.cons (pa.out v).2.2 (pa.out v).1)) (by fun_prop)
  have cg : Fintype.card (AllGates pc.k H.app.k (pa.k + (P.n + 2))) ≤ H.gates := by
    have : P.n + 2 ≤ H.accCost := by unfold accCost; omega
    simp [gates]; omega
  have w1 : finrank F P.AllIn = P.allWires := by
    simp [Par.allWires, Par.inWires, finrank_pi_fintype]; ring
  have w2 : finrank F P.AllAsserts = P.assertions := by
    simp [Par.assertions, finrank_pi_fintype]; ring
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le (β := Fin P.κ × P.I)
    (α := Sys.Slot F P.AllIn (AllGates pc.k H.app.k (pa.k + (P.n + 2))))
    (by rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, w1]; simp only [Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]; omega)
  refine ⟨⟨ok, pc, ec, _, gs, fun i => w i.succ.succ, w 0, w 1, fun u => ?_,
    fun s => ((pos s).1, (pos s).2), fun s s' e => pos.injective ?_, fun s => (pos s).2.2, ?_⟩⟩
  · simp only [hw, ← ea]; rfl
  · exact Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)
  · rw [finrank_prod, w2, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]; omega
end Hashes
end Reproofs
