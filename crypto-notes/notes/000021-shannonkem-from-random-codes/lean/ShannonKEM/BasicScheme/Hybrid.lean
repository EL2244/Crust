import ShannonKEM.BasicScheme.Blocks
import ShannonKEM.BasicScheme.Programs
/-!
# One syndrome at a time

Replace the syndromes of a transcript by uniform vectors one at a time, first the recipient's and then the
sender's. Each step is a distinguisher for one syndrome, which computes the other vectors itself. The
square roots telescope, so the steps add up.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Sum Function Solver Bridge
variable {D : Dimensions} {X J ρ : Type} {W : Wires X} {c ℓ : ℕ} {d : ℝ}

/-- The entries of a family of columns, as wires. -/
abbrev entriesOf (M : J → Bits ρ) : Bits (J × ρ) := fun p => M p.1 p.2

/-- `ψ` is the probability that a randomized program of cost `c` accepts a family of columns. -/
abbrev HasCost (c : ℕ) (ψ : (J → Bits ρ) → ℝ) : Prop := IsTest c (vec entriesOf) unused ψ

theorem has_entry (j : J) (i : ρ) : Has (vec entriesOf) fun M : J → Bits ρ => M j i := .inl ⟨(j, i), rfl⟩

/-- No distinguisher of cost `c` moves the square root by more than `d`. -/
def Dimensions.HidesOneSyndrome (D : Dimensions) (c : ℕ) (d : ℝ) : Prop :=
  ∀ ψ : D.Sample → ℝ, HasCost c ψ → √(D.p₁ ψ) ≤ √(D.p₀ ψ) + d

theorem Dimensions.Admissible.sizes (hD : D.Admissible) :
    4 ≤ D.k ∧ D.n = 2 * D.k ∧ D.ℓA + D.c ≤ D.k ∧ D.ℓB ≤ 2 * D.k ∧ D.t ≤ D.k := by
  obtain ⟨_, rows, few⟩ := hD
  simp only [Dimensions.n, Dimensions.r, true_and] at rows few ⊢
  omega

variable (hD : D.Admissible)
include hD

private theorem syn_cost {C : X → Fin D.k → Bits D.Row} (hC : HasM W C) (e : D.Secret) (i : D.Row) :
    C1 (3 * D.n) W fun x => syn (C x) e i := by
  have := hD.sizes
  simp only [syn, Pi.add_apply, combine_apply]
  exact (C1.op (n := 0) (· + ·) (Has.const _).c1
    (C1.dot (x := fun x j => C x j i) (y := fun _ => e ∘ inr) (hC · i) fun _ => Has.const _)).le
    (by rw [Nat.card_fin]; omega)

private theorem vectors_cost (few : ℓ ≤ D.n) {C : X → Fin D.k → Bits D.Row} (hC : HasM W C)
    {v : X → Fin ℓ → Bits D.Row} (hv : ∀ j i, C1 (3 * D.n) W fun x => v x j i) :
    Cost (6 * D.n ^ 3) W (vec fun x => entriesOf (C x ⧺ v x)) := by
  have := hD.sizes
  refine (Cost.vec (n := 3 * D.n) fun | (inl j, i) => (hC j i).c1 | (inr j, i) => hv j i).le ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc _ ≤ 2 * D.n * D.n * (3 * D.n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring

/-- `ℓ` syndromes under one matrix move the square root by at most `ℓ d`. -/
theorem one_at_a_time (few : ℓ ≤ D.n) (one : D.HidesOneSyndrome (6 * D.n ^ 3 + c) d)
    {g : (Fin D.k ⊕ Fin ℓ → Bits D.Row) → ℝ} (cost : HasCost c g) :
    √((unif _).ex fun C => (D.secretVector.iid (Fin ℓ)).ex fun e => g (C ⧺ fun j => syn C (e j))) ≤
      √((unif _).ex g) + ℓ * d := by
  -- Each vector has coins for both cases, and in hybrid `b` the first `b` vectors are syndromes.
  let pair := D.secretVector.prod (unif (Bits D.Row))
  let vectors (b : ℕ) (C) (ω : Fin ℓ → D.Secret × Bits D.Row) (j : Fin ℓ) : Bits D.Row :=
    if j.1 < b then syn C (ω j).1 else (ω j).2
  let hybrid b := (unif _).ex fun C => (pair.iid (Fin ℓ)).ex fun ω => g (C ⧺ vectors b C ω)
  have step (j : Fin ℓ) : √(hybrid (j + 1)) ≤ √(hybrid j) + d := by
    let G C s := (pair.iid (Fin ℓ)).ex fun ω => g (C ⧺ update (vectors j C ω) j s)
    have isolate (b C) (hb : b = j.1 ∨ b = j.1 + 1) :
        ((pair.iid (Fin ℓ)).ex fun ω => g (C ⧺ vectors b C ω)) =
          pair.ex fun a => G C (if j.1 < b then syn C a.1 else a.2) := by
      rw [Law.ex_pi_update _ j, Law.ex_comm]
      refine pair.ex_congr fun a => (pair.iid _).ex_congr fun ω =>
        congrArg (fun v => g (C ⧺ v)) (funext fun i => ?_)
      by_cases same : i = j
      · simp [vectors, same]
      · have : i.1 < b ↔ i.1 < j.1 := by have := Fin.val_ne_of_ne same; omega
        simp only [vectors, update_of_ne same, this]
    have distinguisher : HasCost (6 * D.n ^ 3 + c) fun M : D.Sample => G (M ∘ some) (M none) :=
      .ex _ fun ω => cost.comp _ (vectors_cost hD few (fun j => has_entry (some j)) fun l i => by
        simp only [update_apply, vectors]
        split_ifs
        exacts [(has_entry none i).c1, syn_cost hD (fun j => has_entry (some j)) _ i, (Has.const _).c1])
    have before : D.p₀ (fun M => G (M ∘ some) (M none)) = hybrid j :=
      (ex_option _).trans ((unif _).ex_congr fun C => by
        rw [isolate j C (.inl rfl)]; simp only [pair, Law.ex_prod, lt_irrefl, ite_false]
        exact (D.secretVector.ex_const _).symm)
    have after : D.p₁ (fun M => G (M ∘ some) (M none)) = hybrid (j + 1) :=
      (D.secretVector.ex_comm _ _).trans ((unif _).ex_congr fun C => by
        rw [isolate (j + 1) C (.inr rfl)]
        simp only [pair, Law.ex_prod, Nat.lt_add_one, ite_true, Law.ex_const]; rfl)
    simpa only [before, after] using one _ distinguisher
  have telescope (b : ℕ) (hb : b ≤ ℓ) : √(hybrid b) ≤ √(hybrid 0) + b * d := by
    induction b with
    | zero => simp
    | succ b ih => push_cast; linarith [ih (by omega), step ⟨b, hb⟩]
  have marginal {A : Type} (f : D.Secret × Bits D.Row → A) (φ) :
      ((pair.iid (Fin ℓ)).ex fun ω => φ fun j => f (ω j)) = ((pair.map f).iid (Fin ℓ)).ex φ := by
    rw [Law.iid, Law.iid, Law.pi_map (fun _ => pair) fun _ => f]; rfl
  have first : hybrid 0 = (unif _).ex g := by
    rw [ex_append g]
    refine (unif _).ex_congr fun C => (marginal Prod.snd fun v => g (C ⧺ v)).trans ?_
    rw [Law.prod_map_snd, ← unif_fun]
  have last : hybrid ℓ = (unif _).ex fun C =>
      (D.secretVector.iid (Fin ℓ)).ex fun e => g (C ⧺ fun j => syn C (e j)) :=
    (unif _).ex_congr fun C => by
      simpa only [vectors, Fin.is_lt, ite_true, pair, Law.prod_map_fst] using
        marginal Prod.fst fun e => g (C ⧺ fun j => syn C (e j))
  simpa only [first, last] using telescope ℓ le_rfl

/-- **The hybrid argument.** The matrix `Â` is the transpose of `A` and its syndromes. Once these are
uniform, so is `Â`, and the same argument applies to the sender's syndromes. -/
theorem hybrid_argument (one : D.HidesOneSyndrome (12 * D.n ^ 3 + c) d) {test : Bits D.Transcript → ℝ}
    (cost : IsTest c (vec id) unused test) :
    √(D.realTranscript.ex test) ≤ √((unif _).ex test) + (D.ℓA + D.ℓB) * d := by
  have sizes := hD.sizes
  have cheaper {c'} (le : c' ≤ 12 * D.n ^ 3 + c) : D.HidesOneSyndrome c' d :=
    fun ψ h => one ψ (h.imp fun _ f => f.le le)
  let g (M : Fin D.k ⊕ Fin D.ℓB → Bits D.Row) := test fun p => M p.2 p.1
  let send C := (D.secretVector.iid (Fin D.ℓB)).ex fun f => g (C ⧺ fun j => syn C (f j))
  let transpose : (D.Row → Bits D.Row) →+ (Fin D.k → Bits D.Row) :=
    .mk' (fun M c r => M r (inl c)) fun _ _ => rfl
  have hg : HasCost (0 + c) g := cost.comp _ (.done (HasV.vec fun p => has_entry p.2 p.1))
  have sender := one_at_a_time hD hD.few (cheaper (by omega)) hg
  have has : HasM (vec entriesOf) fun M => transpose M := fun c r => has_entry r (inl c)
  have recipient := one_at_a_time hD (ℓ := D.ℓA) (c := 6 * D.n ^ 3 + (0 + c)) (by omega)
    (cheaper (by omega)) (g := fun M => send (transpose M))
    (.ex _ fun f => hg.comp _ (vectors_cost hD hD.few has fun j => syn_cost hD has (f j)))
  rw [ex_unif_comp (law_of_surjective transpose fun C => ⟨fun r => (C · r) ⧺ 0, rfl⟩) send] at recipient
  have uniform : (unif _).ex test = (unif _).ex g :=
    ex_of_inverse (fun M p => M p.2 p.1) (fun x c r => x (r, c)) (fun _ => rfl) (fun _ => rfl) test
  have real : D.realTranscript.ex test = (unif _).ex fun C =>
      (D.secretVector.iid (Fin D.ℓA)).ex fun e => send (transpose (C ⧺ fun j => syn C (e j))) := by
    let top : (Fin D.k → Bits D.Row) →+ Matrix (Fin D.k) (Fin D.k) Bit :=
      .mk' (fun C => .of fun c r => C r (inl c)) fun _ _ => rfl
    rw [Dimensions.realTranscript, ← law_of_surjective top fun A => ⟨fun r => (A · r) ⧺ 0, rfl⟩]
    refine (unif _).ex_congr fun C => (D.secretVector.iid _).ex_congr fun e => ?_
    have key : transpose (C ⧺ fun j => syn C (e j)) = fun c r => D.withPublicKey (top C) e r c := by
      funext c r
      rcases r with r | i
      exacts [rfl, congrArg (e i (inl c) + ·) (combine_apply (e i ∘ inr) C (inl c))]
    rw [key]
    refine (D.secretVector.iid _).ex_congr fun f => congrArg test ?_
    funext ⟨r, c⟩
    cases c
    exacts [rfl, congrFun (syndrome_eq_syn _ _) r]
  rw [real, uniform]
  linarith

end ShannonKEM.KEM.Basic
