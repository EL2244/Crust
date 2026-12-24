import LossyFunctions.Meter.Layers
import LossyFunctions.Meter.Loops
import LossyFunctions.Meter.Tools
import LossyFunctions.Hybrids.Hardness

/-!
# A meter decides Statistical Difference

Toss a coin `b`, draw `y` from `D b`, and append `j` fresh bits. These distributions form a ladder on which the meter
reads 0 at the bottom and `γ` at the top. Now append the coin too. If the two distributions are far apart, this only
renames the values. If they are close, it leads one rung up. So the changes in the reading add up to 0 in the first case
and to `γ` in the second.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

section
variable {Ω Y : Type} {L : ℕ}

/-- The first `j` bits of `ρ`, then the bit `c`, and then zeros. -/
def appended (j : ℕ) (c : F2) (ρ : Str L) : Str L := fun a => if a.val < j then ρ a else if a.val = j then c else 0

/-- The circuit on rung `j`, with or without the coin. -/
def rung (D : F2 × Ω → Y) (j : ℕ) (withCoin : Bool) (x : (F2 × Ω) × Str L) : Y × Str L :=
  (D x.1, appended j (if withCoin then x.1.1 else 0) x.2)

theorem pr_appended_succ (j : ℕ) (E : Str L → Prop) : ((unif (Str L)).pr fun ρ => E (appended (j + 1) 0 ρ)) =
    (unif F2).ex fun c => (unif (Str L)).pr fun ρ => E (appended j c ρ) := by
  rcases lt_or_ge j L with lt | le
  · have fresh (ρ : Str L) (c) : appended (j + 1) 0 (update ρ ⟨j, lt⟩ c) = appended j c ρ := funext fun a => by
      simp only [appended, update_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    rw [unif_fun, Law.iid, Law.pr_pi_update _ (⟨j, lt⟩ : Fin L)]
    simp only [fresh]
    exact Law.ex_comm ..
  · have full (j') (h : L ≤ j') (c) (ρ : Str L) : appended j' c ρ = ρ := funext fun a => ite_eq_left (a.2.trans_le h)
    simp [full j le, full (j + 1) (by omega)]

variable [Finite Ω] [Nonempty Ω] (D : F2 × Ω → Y)

/-- The distance between the two distributions. -/
def distance : ℝ := statDist (law fun ω => D (0, ω)) (law fun ω => D (1, ω))

/-- If the distributions are close, the coin is as good as a fresh bit. -/
theorem rung_up (j : ℕ) : statDist (law (rung (L := L) D (j + 1) false)) (law (rung D j true)) ≤ distance D := by
  refine Close.statDist_le fun E => ?_
  have near (c : F2) := abs_le.1 ((close_statDist (law fun ω => D (0, ω)) (law fun ω => D (1, ω))).abs_ex_sub_le
    (φ := fun y => (unif (Str L)).pr fun ρ => E (y, appended j c ρ))
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _)
  have up (y) := pr_appended_succ j fun ρ : Str L => E (y, ρ)
  simp only [pr_law, pr_unif_prod, rung, Bool.false_eq_true, ite_false, ite_true, up, ex_unif_pair, ex_unif_F2,
    Law.ex_div_const, Law.ex_add, ex_law, distance] at near ⊢
  exact abs_le.2 ⟨by linarith [near 0, near 1], by linarith [near 0, near 1]⟩

/-- If they are far apart, the sample nearly determines the coin, and appending it is a renaming. -/
theorem rung_renamed (j : ℕ) : ∃ φ : Equiv.Perm (Y × Str L),
    statDist ((law (rung D j false)).map φ) (law (rung D j true)) ≤ 1 - distance D := by
  classical
  obtain ⟨E, best⟩ : ∃ E : Y → Prop,
      distance D = ((unif Ω).pr fun ω => E (D (0, ω))) - (unif Ω).pr fun ω => E (D (1, ω)) :=
    ⟨fun y => (law fun ω => D (1, ω)).mass y < (law fun ω => D (0, ω)).mass y, statDist_eq_pr_sub_pr _ _⟩
  let guess (y : Y) : F2 := if E y then 0 else 1
  refine ⟨Equiv.prodCongrRight fun y => Equiv.addRight (appended j (guess y) 0), ?_⟩
  rw [law_map]
  refine le_trans (Close.statDist_le (close_map_map (unif ((F2 × Ω) × Str L)) _ _)) ?_
  refine le_trans (Law.pr_mono _ (E' := fun x : (F2 × Ω) × Str L => guess (D x.1) ≠ x.1.1)
    fun x => mt fun right => ?_) ?_
  · refine Prod.ext rfl (funext fun a => ?_)
    show appended j 0 x.2 a + appended j (guess (D x.1)) 0 a = appended j x.1.1 x.2 a
    simp only [appended, right]
    split_ifs <;> simp
  rw [pr_unif_fst fun x : F2 × Ω => guess (D x) ≠ x.1, pr_unif_prod, ex_unif_F2,
    Law.pr_congr (unif Ω) (F := fun ω => ¬ E (D (0, ω))) (E := fun ω => guess (D (0, ω)) ≠ 0) (by simp [guess]),
    Law.pr_congr (unif Ω) (F := fun ω => E (D (1, ω))) (E := fun ω => guess (D (1, ω)) ≠ 1) (by simp [guess]),
    Law.pr_not]
  linarith [show distance D ≤ 1 from statDist_le_one _ _]

theorem mass_top_rung {j : ℕ} (top : L ≤ j) (v : Y × Str L) : (law (rung D j false)).mass v ≤ 1 / 2 ^ L := by
  rw [Law.mass_def, pr_law]
  refine (Law.pr_mono _ (E' := fun x => x.2 = v.2) ?_).trans ?_
  · rintro x rfl
    exact funext fun a => (ite_eq_left (a.2.trans_le top)).symm
  · rw [pr_unif_snd (· = v.2), pr_unif_eq]
    simp

end

variable [Regime] [Attackers] {u w ℓ n s : Scale} {γ : Index → ℝ} {K Ω : Index → Type} [∀ i, Bits (K i)]
  [∀ i, Data (K i)] [∀ i, Bits (Ω i)] {b : Index → ℕ}

/-- A sum of polynomially many terms is estimated by choosing a term at random. -/
theorem estimable_sum {e : Index → ℕ} (few : Poly ⊤ fun i => 2 ^ e i) {φ : ∀ i, K i → ℕ → ℝ}
    (h : Estimable s fun i (p : K i × Str (e i)) => φ i p.1 (num p.2)) :
    Estimable s fun i k => ∑ j ∈ Finset.range (2 ^ e i), φ i k j :=
  ((Estimable.average (φ := fun i k (j : Str (e i)) => φ i k (num j)) h).nat_mul few).congr fun i k => by
    rw [ex_unif_num, ex_below (Nat.two_pow_pos _), mul_div_cancel₀ _ (by positivity)]

/-- **The ladder.** Let `D` turn the yes-instances of a hard problem into distributions that are very far apart, and the
no-instances into distributions that are very close. Then no meter has a noticeable range `γ`. -/
theorem IsMeter.alike [∀ i, Data (Ω i)] {Ψ : ∀ i, ((F2 × Ω i) × Str (3 * n i) → Str (b i) × Str (3 * n i)) → ℝ}
    (meter : IsMeter u w ℓ n γ Ψ) (wℓ : w ≪ ℓ) (ℓn : ℓ ≤ n) {α : Type} [Coded α] [Nonempty α] {A : PromiseProblem α}
    (hard : HardAt u A) (D : ∀ i, Str (u i) → F2 × Ω i → Str (b i)) (hD : Small₂ ℓ D)
    (far : ∀ i, ∀ a ∈ A.yes, codeLength a ≤ u i → 1 - 1 / 2 ^ ℓ i ≤ distance (D i (input (u i) a)))
    (close : ∀ i, ∀ a ∈ A.no, codeLength a ≤ u i → distance (D i (input (u i) a)) ≤ 1 / 2 ^ ℓ i) :
    Alike (fun _ => 0) γ := by
  -- The number of rungs is rounded up to a power of two. Those above `3n` are all the same.
  obtain ⟨e, few, enough, -⟩ := Poly.exists_digits (s := n) (f := fun i => 3 * n i) (by small)
  have he : Poly n e := few.of_le (.of_forall fun _ => Nat.lt_two_pow_self.le)
  have each (withCoin) :=
    meter.observer (fun i (p : Str (u i) × Str (e i)) => rung (D i p.1) (num p.2) withCoin) (by small)
  have total := estimable_sum (φ := fun i x j => Ψ i (rung (D i x) j true) - Ψ i (rung (D i x) j false)) (by small)
    ((each true).sub (each false))
  have rungs : Exp u fun i => (Finset.range (2 ^ e i)).card := by simpa using Exp.of_poly (s := u) (few.mono le_top)
  have tiny {d : Index → ℝ} (nonneg : ∀ i, 0 ≤ d i) (h : ∀* i, d i ≤ 1 / 2 ^ ℓ i) : d ~[w] fun _ => 0 :=
    .of_le_inv_two_pow wℓ (.const 1) (h.mono fun i h => by rwa [sub_zero, abs_of_nonneg (nonneg i), Nat.cast_one])
  have isSmall (x : ∀ i, Str (u i)) (j : Index → ℕ) (withCoin) :
      Small n fun i => rung (L := 3 * n i) (D i (x i)) (j i) withCoin := by small
  refine hard.alike total (fun a ha => Near.alike (s := u) ?yes) fun a ha => Near.alike (s := u) ?no
  case yes =>
    refine (Near.sum (ψ := fun _ _ => 0) rungs fun j _ => ?_).congr (fun _ => rfl) (by simp)
    choose φ renamed using fun i => rung_renamed (L := 3 * n i) (D i (input (u i) (a i))) (j i)
    exact (meter.close φ (isSmall _ j false) (isSmall _ j true) (tiny (fun _ => statDist_nonneg _ _)
      (ha.mono fun i ha => (renamed i).trans (by linarith [far i _ ha.1 ha.2])))).symm.of_sub_eq (by simp)
  case no =>
    let x (i) := input (u i) (a i)
    let reading (i j) := Ψ i (rung (D i (x i)) j false)
    have bottom : (fun i => reading i 0) ~[u] fun _ => 0 :=
      meter.few (isSmall x _ false) ⟨fun i => Finset.univ.image fun y => (y, 0),
        hD.cod.card.of_le (.of_forall fun _ => Finset.card_image_le),
        .of_forall fun i z =>
          Finset.mem_image.2 ⟨_, Finset.mem_univ _, Prod.ext rfl (funext fun _ => by simp [rung, appended])⟩⟩
    have top : (fun i => reading i (2 ^ e i)) ~[u] γ :=
      meter.many (isSmall x _ false) (.of_forall fun i => mass_top_rung _ (enough i).le)
    calc _ ~[u] fun i => ∑ j ∈ Finset.range (2 ^ e i), (reading i (j + 1) - reading i j) := .sum rungs fun j _ =>
          (meter.close (fun _ => 1) (isSmall x (fun i => j i + 1) false) (isSmall x j true)
            (tiny (fun _ => statDist_nonneg _ _)
            (ha.mono fun i ha => (rung_up _ (j i)).trans (close i _ ha.1 ha.2)))).symm.sub (.refl _)
      _ ~[u] γ := (top.sub bottom).congr (fun i => Finset.sum_range_sub _ _) (by simp)

end LossyFunctions.Meter
