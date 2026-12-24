import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-! Algebraic core of the soundness proof of the rational opening.  Convention: k = κ + 1, so a = 2k-2+s0 = 2κ+s0.
ι = positions, R = rows, J = witness columns, E = positions passing the proximity test (response z1; z2 is the linear test's polynomial). -/
open Polynomial Finset

namespace RationalOpening
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {ι R J : Type*} [Fintype R] [Fintype J]

/-- the pairing <ψ,s> -/
def pair (ψ s : R → J → K) : K := ∑ j, ∑ i, ψ i j * s i j

open Classical in
/-- positions of E that also pass the z2 check -/
noncomputable def pass (x : ι → F) (v : ι → R → F) (E : Finset ι) (hat : R → F[X]) (z : F[X]) :
    Finset ι := E.filter fun s => z.eval (x s) = ∑ i, (hat i).eval (x s) * v s i

/-- the conclusion of the bad-challenge bound for the set E -/
def Explained (κ s0 : ℕ) (x : ι → F) (v : ι → R → F) (E : Finset ι) (p : F[X]) (g : R → F[X]) :
    Prop :=
  p ≠ 0 ∧ p.natDegree ≤ s0 ∧ (∀ i, (g i).natDegree ≤ s0 + κ) ∧
    ∀ s ∈ E, ∀ i, p.eval (x s) * v s i = (g i).eval (x s)

/-- degree of T = p z - Σ_i hat_i g_i -/
theorem T_natDegree_le {κ s0 : ℕ} {p z : F[X]} {g hat : R → F[X]} (hp : p.natDegree ≤ s0)
    (hg : ∀ i, (g i).natDegree ≤ s0 + κ) (hh : ∀ i, (hat i).natDegree ≤ κ)
    (hz : z.natDegree ≤ 2 * κ) : (p * z - ∑ i, hat i * g i).natDegree ≤ 2 * κ + s0 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by omega)
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have := hg i; have := hh i; omega

open Classical in
/-- T = 0, or at most a distinct x-values pass both checks (x may repeat) -/
theorem T_zero_or_few {κ s0 : ℕ} {x : ι → F} {v : ι → R → F} {E : Finset ι} {p z : F[X]}
    {g hat : R → F[X]} (H : Explained κ s0 x v E p g) (hh : ∀ i, (hat i).natDegree ≤ κ)
    (hz : z.natDegree ≤ 2 * κ) :
    p * z = ∑ i, hat i * g i ∨ ((pass x v E hat z).image x).card ≤ 2 * κ + s0 := by
  obtain ⟨_, hp, hg, hE⟩ := H
  by_contra hc
  push Not at hc
  refine hc.1 (sub_eq_zero.mp ?_)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((pass x v E hat z).image x) ?_
    (lt_of_le_of_lt (T_natDegree_le hp hg hh hz) hc.2)
  intro a ha
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
  obtain ⟨hsE, hs⟩ := mem_filter.mp hs
  rw [eval_sub, eval_mul, hs, eval_finsetSum, mul_sum, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [eval_mul, ← hE s hsE i]; ring

/-- gcd reduction: the reduced tuple has no common zero in the extension K -/
theorem gcd_reduce {p : F[X]} (hp : p ≠ 0) (g : R → F[X]) :
    ∃ (h p' : F[X]) (g' : R → F[X]), h ≠ 0 ∧ p = h * p' ∧ (∀ i, g i = h * g' i) ∧
      ∀ ζ : K, aeval ζ p' = 0 → (fun i => aeval ζ (g' i)) ≠ 0 := by
  classical
  obtain ⟨P, hP, h1⟩ := Finset.extract_gcd (s := (univ : Finset (Option R)))
    (fun o => o.elim p g) univ_nonempty
  refine ⟨_, P none, fun i => P (some i), ?_, hP none (mem_univ _),
    fun i => hP (some i) (mem_univ _), ?_⟩
  · intro h0
    have := hP none (mem_univ _)
    rw [h0, zero_mul] at this
    exact hp this
  · intro ζ h0 hg
    apply minpoly.not_isUnit F ζ
    apply isUnit_of_dvd_one
    rw [← h1]
    refine Finset.dvd_gcd fun o _ => minpoly.dvd F ζ ?_
    cases o with
    | none => exact h0
    | some i => exact congrFun hg i

/-- T = 0 passes to the reduced tuple -/
theorem T_cancel {h p' z : F[X]} {g' hat : R → F[X]} (hh : h ≠ 0)
    (H : h * p' * z = ∑ i, hat i * (h * g' i)) : p' * z = ∑ i, hat i * g' i := by
  apply mul_left_cancel₀ hh
  rw [← mul_assoc, H, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- no pole: the sum check gives the pairing of ψ with the extracted array g'/p' -/
theorem pole_free_relation {p' z : F[X]} {g' hat : R → F[X]} {ζ : J → K} {ψ : R → J → K}
    (hψ : ∀ i j, aeval (ζ j) (hat i) = ψ i j) (hp : ∀ j, aeval (ζ j) p' ≠ 0)
    (H : p' * z = ∑ i, hat i * g' i) :
    ∑ j, aeval (ζ j) z = pair ψ fun i j => aeval (ζ j) (g' i) / aeval (ζ j) p' := by
  refine sum_congr rfl fun j _ => ?_
  have := congrArg (aeval (ζ j)) H
  simp only [map_mul, map_sum, hψ] at this
  apply mul_left_cancel₀ (hp j)
  rw [this, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := hp j
  field_simp

omit [Fintype J] in
/-- at a pole ζ_j of g'/p', T = 0 forces Σ_i ψ_ij g'_i(ζ_j) = 0 -/
theorem pole_kills_inner {p' z : F[X]} {g' hat : R → F[X]} {ζ : J → K} {ψ : R → J → K}
    (hψ : ∀ i j, aeval (ζ j) (hat i) = ψ i j) {j : J} (hp : aeval (ζ j) p' = 0)
    (H : p' * z = ∑ i, hat i * g' i) : ∑ i, ψ i j * aeval (ζ j) (g' i) = 0 := by
  have := congrArg (aeval (ζ j)) H
  simp only [map_mul, map_sum, hψ, hp, zero_mul] at this
  exact this.symm

/-- an affine equation A + γ B = 0 with (A,B) ≠ 0 has at most one solution -/
theorem one_gamma {A B : K} (h : A ≠ 0 ∨ B ≠ 0) : ∃ γ0 : K, ∀ γ, A + γ * B = 0 → γ = γ0 := by
  refine ⟨-A / B, fun γ hγ => ?_⟩
  have hB : B ≠ 0 := by
    rintro rfl
    simp at h hγ; exact h hγ
  field_simp
  linear_combination hγ

theorem pair_add (ψ' ψ0 s : R → J → K) (γ : K) :
    pair (fun i j => ψ' i j + γ * ψ0 i j) s = pair ψ' s + γ * pair ψ0 s := by
  simp only [pair, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- batching, regular case: a false claim survives for at most one γ, whatever ψ0, y0 -/
theorem batch_false_claim {ψ' s : R → J → K} {y' : K} (h : pair ψ' s ≠ y') (ψ0 : R → J → K) (y0 : K) :
    ∃ γ0 : K, ∀ γ, pair (fun i j => ψ' i j + γ * ψ0 i j) s = y' + γ * y0 → γ = γ0 := by
  obtain ⟨γ0, H⟩ := one_gamma (A := pair ψ' s - y') (B := pair ψ0 s - y0)
    (Or.inl (sub_ne_zero.mpr h))
  exact ⟨γ0, fun γ hγ => H γ (by rw [pair_add] at hγ; linear_combination hγ)⟩

/-- batching, pole case: a nonzero inner product with w survives for at most one γ -/
theorem batch_pole_killer {a u w : R → K} (h : ∑ i, u i * w i ≠ 0) :
    ∃ γ0 : K, ∀ γ, ∑ i, (a i + γ * u i) * w i = 0 → γ = γ0 := by
  obtain ⟨γ0, H⟩ := one_gamma (A := ∑ i, a i * w i) (Or.inr h)
  refine ⟨γ0, fun γ hγ => H γ ?_⟩
  rw [← hγ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

open Classical in
/-- kernel of a surjective additive map onto K has density exactly 1/|K| -/
theorem card_ker {Ω : Type*} [AddCommGroup Ω] [Fintype Ω] [Fintype K] (f : Ω →+ K)
    (hf : Function.Surjective f) :
    (univ.filter fun ω => f ω = 0).card * Fintype.card K = Fintype.card Ω := by
  have h1 := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.card_top] at h1
  simp only [Nat.card_eq_fintype_card] at h1
  rw [← h1]
  congr 1
  rw [Fintype.card_subtype]
  congr 1
  ext ω; simp [AddMonoidHom.mem_ker]

open Classical in
/-- A source of pole-killing challenges: each fixed (j, w ≠ 0) is hit with probability ≤ 1/|K|. -/
def Killer [Fintype K] {Ω : Type*} [Fintype Ω] (ψ0 : Ω → R → J → K) : Prop :=
  ∀ (j : J) (w : R → K), w ≠ 0 →
    (univ.filter fun ω => ∑ i, ψ0 ω i j * w i = 0).card * Fintype.card K ≤ Fintype.card Ω

open Classical in
/-- #{u ∈ K^r : <u,w> = 0} * |K| = |K|^r -/
theorem card_orth [Fintype K] {w : R → K} (hw : w ≠ 0) :
    (univ.filter fun u : R → K => ∑ i, u i * w i = 0).card * Fintype.card K
      = Fintype.card (R → K) := by
  obtain ⟨i0, hi⟩ := Function.ne_iff.mp hw
  have hi : w i0 ≠ 0 := hi
  let f : (R → K) →+ K := AddMonoidHom.mk' (fun u => ∑ i, u i * w i)
    (fun a b => by simp [add_mul, sum_add_distrib])
  have := card_ker f fun y => ⟨Pi.single i0 (y / w i0), by
    show ∑ i, _ = y
    rw [sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
    simp [hi]⟩
  convert this
  rfl

omit [Fintype J] in
open Classical in
/-- challenges with ψ0_ij = u_i, independent of j, are pole killers -/
theorem killer_row [Fintype K] : Killer (fun (u : R → K) (i : R) (_ : J) => u i) :=
  fun _ _ hw => by convert (card_orth hw).le

open Classical in
/-- the full challenge: ψ0 uniform in K^{r × k/D} -/
theorem killer_full [Fintype K] : Killer (fun (ψ : R → J → K) => ψ) := by
  intro j w hw
  obtain ⟨i0, hi⟩ := Function.ne_iff.mp hw
  have hi : w i0 ≠ 0 := hi
  let f : (R → J → K) →+ K := AddMonoidHom.mk' (fun u => ∑ i, u i j * w i)
    (fun a b => by simp [add_mul, sum_add_distrib])
  have := card_ker f fun y => ⟨fun i _ => if i = i0 then y / w i0 else 0, by
    show ∑ i, _ = y
    rw [sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
    simp [hi]⟩
  convert this.le
  rfl

/-- number of q-subsets of the domain inside A -/
theorem card_queries [Fintype ι] [DecidableEq ι] {A : Finset ι} {a : ℕ} (hA : A.card ≤ a) (q : ℕ) :
    ((powersetCard q (univ : Finset ι)).filter (· ⊆ A)).card ≤ a.choose q := by
  have : (powersetCard q (univ : Finset ι)).filter (· ⊆ A) = powersetCard q A := by
    ext Q; simp [mem_powersetCard, and_comm]
  rw [this, card_powersetCard]
  exact Nat.choose_le_choose q hA

theorem prob_queries [Fintype ι] [DecidableEq ι] {A : Finset ι} {a : ℕ} (hA : A.card ≤ a) (q : ℕ) :
    (((powersetCard q (univ : Finset ι)).filter (· ⊆ A)).card : ℚ)
        / (powersetCard q (univ : Finset ι)).card
      ≤ (a.choose q : ℚ) / (Fintype.card ι).choose q := by
  rw [card_powersetCard, card_univ]
  gcongr
  exact_mod_cast card_queries hA q

open Classical in
/-- |S|_x, the number of distinct x-values (x may repeat) -/
noncomputable def nx (x : ι → F) (S : Finset ι) : ℕ := (S.image x).card

/-- what is known outside the bad-challenge event (N = κ + e) -/
def PinGood (κ e s0 : ℕ) (x : ι → F) (v : ι → R → F) (E : Finset ι) : Prop :=
  nx x E ≤ κ + e + s0 ∨ ∃ p g, Explained κ s0 x v E p g

/-- Deterministic core.  The data (s*, or (j,w)) is chosen before ψ, hat, z. -/
theorem core {κ e s0 : ℕ} (he : e ≤ κ) {x : ι → F} {v : ι → R → F}
    {E : Finset ι} (H : PinGood κ e s0 x v E) (ζ : J → K) :
    (∃ s : R → J → K, ∀ (ψ : R → J → K) (hat : R → F[X]) (z : F[X]),
        (∀ i, (hat i).natDegree ≤ κ) → (∀ i j, aeval (ζ j) (hat i) = ψ i j) →
        z.natDegree ≤ 2 * κ →
        nx x (pass x v E hat z) ≤ 2 * κ + s0 ∨ ∑ j, aeval (ζ j) z = pair ψ s) ∨
    (∃ (j : J) (w : R → K), w ≠ 0 ∧ ∀ (ψ : R → J → K) (hat : R → F[X]) (z : F[X]),
        (∀ i, (hat i).natDegree ≤ κ) → (∀ i j, aeval (ζ j) (hat i) = ψ i j) →
        z.natDegree ≤ 2 * κ →
        nx x (pass x v E hat z) ≤ 2 * κ + s0 ∨ ∑ i, ψ i j * w i = 0) := by
  classical
  rcases H with H | ⟨p, g, H⟩
  · refine Or.inl ⟨0, fun ψ hat z _ _ _ => Or.inl ?_⟩
    have : nx x (pass x v E hat z) ≤ nx x E :=
      card_le_card (image_subset_image (filter_subset _ _))
    omega
  obtain ⟨h, p', g', h0, hp, hg, hc⟩ := gcd_reduce (K := K) H.1 g
  have key : ∀ (hat : R → F[X]) (z : F[X]), (∀ i, (hat i).natDegree ≤ κ) → z.natDegree ≤ 2 * κ →
      nx x (pass x v E hat z) ≤ 2 * κ + s0 ∨ p' * z = ∑ i, hat i * g' i := by
    intro hat z hh hz
    rcases T_zero_or_few H hh hz with hT | hT
    · refine Or.inr (T_cancel h0 ?_)
      rw [← hp, hT]; simp only [hg]
    · exact Or.inl hT
  by_cases hz : ∀ j, aeval (ζ j) p' ≠ 0
  · exact Or.inl ⟨_, fun ψ hat z hh hψ hd => (key hat z hh hd).imp_right (pole_free_relation hψ hz)⟩
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    exact Or.inr ⟨j, _, hc _ hj, fun ψ hat z hh hψ hd => (key hat z hh hd).imp_right (pole_kills_inner hψ hj)⟩

/-- Round-by-round form.  s and the bad set B depend only on the early state of the protocol
(so ψ0 may be drawn at any time after z1). -/
theorem rbr [Fintype K] {Ω : Type*} [Fintype Ω] {ψ0 : Ω → R → J → K} (hK : Killer ψ0)
    {κ e s0 : ℕ} (he : e ≤ κ) {x : ι → F} {v : ι → R → F}
    {E : Finset ι} (H : PinGood κ e s0 x v E) (ζ : J → K) :
    ∃ (s : R → J → K) (B : Finset Ω), B.card * Fintype.card K ≤ Fintype.card Ω ∧
      ∀ (ψ' : R → J → K) (y' : K), pair ψ' s ≠ y' → ∀ ω ∉ B, ∀ y0 : K, ∃ γ0 : K, ∀ γ ≠ γ0,
        ∀ (hat : R → F[X]) (z : F[X]), (∀ i, (hat i).natDegree ≤ κ) →
          (∀ i j, aeval (ζ j) (hat i) = ψ' i j + γ * ψ0 ω i j) → z.natDegree ≤ 2 * κ →
          ∑ j, aeval (ζ j) z = y' + γ * y0 → nx x (pass x v E hat z) ≤ 2 * κ + s0 := by
  classical
  rcases core he H ζ with ⟨s, hs⟩ | ⟨j, w, hw, hs⟩
  · refine ⟨s, ∅, by simp, fun ψ' y' hy ω _ y0 => ?_⟩
    obtain ⟨γ0, h0⟩ := batch_false_claim hy (ψ0 ω) y0
    refine ⟨γ0, fun γ hγ hat z hh hψ hz hsum => ?_⟩
    exact (hs _ hat z hh hψ hz).resolve_right fun h => hγ (h0 γ (h ▸ hsum))
  · refine ⟨0, _, hK j w hw, fun ψ' y' _ ω hω y0 => ?_⟩
    obtain ⟨γ0, h0⟩ := batch_pole_killer (a := fun i => ψ' i j) (u := fun i => ψ0 ω i j) (w := w)
      (by simpa using hω)
    refine ⟨γ0, fun γ hγ hat z hh hψ hz _ => ?_⟩
    exact (hs _ hat z hh hψ hz).resolve_right fun h => hγ (h0 γ h)

open Classical in
/-- three-stage counting -/
theorem count3 {Ω Γ Q : Type*} [Fintype Ω] [Fintype Γ] (S : Finset Q) (acc : Ω → Γ → Q → Prop)
    (B : Finset Ω) (hB : B.card * Fintype.card Γ ≤ Fintype.card Ω) (c : ℕ)
    (h : ∀ ω ∉ B, ∃ γ0, ∀ γ ≠ γ0, (S.filter (acc ω γ)).card ≤ c) :
    ∑ ω, ∑ γ, (S.filter (acc ω γ)).card
      ≤ 2 * Fintype.card Ω * S.card + Fintype.card Ω * Fintype.card Γ * c := by
  have h1 : ∀ ω, ∑ γ, (S.filter (acc ω γ)).card
      ≤ (if ω ∈ B then Fintype.card Γ * S.card else 0) + (S.card + Fintype.card Γ * c) := by
    intro ω
    split_ifs with hω
    · have := sum_le_card_nsmul (univ : Finset Γ) (fun γ => (S.filter (acc ω γ)).card) S.card
        fun γ _ => card_le_card (filter_subset _ _)
      simp only [card_univ, smul_eq_mul] at this
      omega
    · obtain ⟨γ0, h0⟩ := h ω hω
      calc ∑ γ, (S.filter (acc ω γ)).card ≤ ∑ γ, ((if γ = γ0 then S.card else 0) + c) := by
            refine sum_le_sum fun γ _ => ?_
            split_ifs with hγ
            · exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_right _ _)
            · simpa using h0 γ hγ
        _ = _ := by simp [sum_add_distrib]
  refine (sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [sum_add_distrib, sum_ite_mem, univ_inter]
  simp only [sum_const, card_univ, smul_eq_mul]
  have := Nat.mul_le_mul_right S.card hB
  nlinarith

open Classical in
/-- Soundness of the degree check, sum check and queries against an adaptive prover (y0 depends on ω; z on ω and γ; even the incoming
claim (ψ',y') may depend on ω): if the claim is false of the extracted s, the verifier accepts
(degree check, sum check, all q distinct queries pass both checks) with probability at most
2/|K| + C(a,q)/C(n,q) over uniform (ω, γ, Q). -/
theorem sound_adaptive [Fintype K] [Fintype ι] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ψ0 : Ω → R → J → K} (hK : Killer ψ0)
    {κ e s0 : ℕ} (he : e ≤ κ) {x : ι → F} (hx : Function.Injective x) {v : ι → R → F}
    {E : Finset ι} (H : PinGood κ e s0 x v E) (ζ : J → K)
    (hat : (R → J → K) → R → F[X]) (hdeg : ∀ ψ i, (hat ψ i).natDegree ≤ κ)
    (hval : ∀ ψ i j, aeval (ζ j) (hat ψ i) = ψ i j) (q : ℕ) (hq : q ≤ Fintype.card ι) :
    ∃ s : R → J → K, ∀ (ψ' : Ω → R → J → K) (y' : Ω → K), (∀ ω, pair (ψ' ω) s ≠ y' ω) →
      ∀ (y0 : Ω → K) (z : Ω → K → F[X]),
      (((univ ×ˢ univ ×ˢ powersetCard q (univ : Finset ι)).filter
          fun t : Ω × K × Finset ι =>
            (z t.1 t.2.1).natDegree ≤ 2 * κ ∧
            ∑ j, aeval (ζ j) (z t.1 t.2.1) = y' t.1 + t.2.1 * y0 t.1 ∧
            ∀ s ∈ t.2.2, s ∈ E ∧ (z t.1 t.2.1).eval (x s)
              = ∑ i, (hat (fun i j => ψ' t.1 i j + t.2.1 * ψ0 t.1 i j) i).eval (x s) * v s i).card : ℚ)
        / (Fintype.card Ω * Fintype.card K * (Fintype.card ι).choose q)
      ≤ 2 / Fintype.card K + ((2 * κ + s0).choose q : ℚ) / (Fintype.card ι).choose q := by
  obtain ⟨s, B, hB, hs⟩ := rbr hK he H ζ
  refine ⟨s, fun ψ' y' hy y0 z => ?_⟩
  have hc := count3 (powersetCard q (univ : Finset ι))
    (fun ω γ Q => (z ω γ).natDegree ≤ 2 * κ ∧ ∑ j, aeval (ζ j) (z ω γ) = y' ω + γ * y0 ω ∧
      ∀ s ∈ Q, s ∈ E ∧ (z ω γ).eval (x s)
        = ∑ i, (hat (fun i j => ψ' ω i j + γ * ψ0 ω i j) i).eval (x s) * v s i)
    B hB ((2 * κ + s0).choose q) (by
      intro ω hω
      obtain ⟨γ0, h0⟩ := hs (ψ' ω) (y' ω) (hy ω) ω hω (y0 ω)
      refine ⟨γ0, fun γ hγ => ?_⟩
      by_cases hz : (z ω γ).natDegree ≤ 2 * κ ∧ ∑ j, aeval (ζ j) (z ω γ) = y' ω + γ * y0 ω
      · have hp := h0 γ hγ _ _ (hdeg _) (hval _) hz.1 hz.2
        rw [nx, card_image_of_injective _ hx] at hp
        refine le_trans (card_le_card ?_) (card_queries hp q)
        intro Q hQ
        simp only [mem_filter] at hQ ⊢
        exact ⟨hQ.1, fun a ha => mem_filter.mpr (hQ.2.2.2 a ha)⟩
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        simp only [card_eq_zero, filter_eq_empty_iff]
        exact fun Q _ hQ => hz ⟨hQ.1, hQ.2.1⟩)
  rw [card_powersetCard, card_univ] at hc
  simp only [card_filter] at hc
  rw [card_filter, sum_product]
  simp only [sum_product]
  have h1 : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℚ) < (Fintype.card ι).choose q := by exact_mod_cast Nat.choose_pos hq
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ((2 * Fintype.card Ω * (Fintype.card ι).choose q
        + Fintype.card Ω * Fintype.card K * (2 * κ + s0).choose q : ℕ) : ℚ) := by
        apply Nat.cast_le.mpr; convert hc
    _ = _ := by push_cast; field_simp

open Classical in
/-- γ is drawn together with the last batching vector.  Claims (Ψ u, y u), one of
which (u0) is the pole killer, one of which is false of s; uniform β ∈ K^U errs w.p. ≤ 1/|K|. -/
theorem rbr_joint [Fintype K] {Ω U : Type*} [Fintype Ω] [Fintype U] {ψ0 : Ω → R → J → K}
    (hK : Killer ψ0) {κ e s0 : ℕ} (he : e ≤ κ) {x : ι → F} {v : ι → R → F}
    {E : Finset ι} (H : PinGood κ e s0 x v E) (ζ : J → K) :
    ∃ (s : R → J → K) (B : Finset Ω), B.card * Fintype.card K ≤ Fintype.card Ω ∧
      ∀ ω ∉ B, ∀ (Ψ : U → R → J → K) (y : U → K), (∃ u0, Ψ u0 = ψ0 ω) →
        (∃ u, pair (Ψ u) s ≠ y u) →
        ∃ B' : Finset (U → K), B'.card * Fintype.card K ≤ Fintype.card (U → K) ∧ ∀ β ∉ B',
        ∀ (hat : R → F[X]) (z : F[X]), (∀ i, (hat i).natDegree ≤ κ) →
          (∀ i j, aeval (ζ j) (hat i) = ∑ u, β u * Ψ u i j) → z.natDegree ≤ 2 * κ →
          ∑ j, aeval (ζ j) z = ∑ u, β u * y u → nx x (pass x v E hat z) ≤ 2 * κ + s0 := by
  rcases core he H ζ with ⟨s, hs⟩ | ⟨j, w, hw, hs⟩
  · refine ⟨s, ∅, by simp, fun ω _ Ψ y _ ⟨u, hu⟩ => ?_⟩
    have hne : (fun u => pair (Ψ u) s - y u) ≠ 0 := fun h => hu (sub_eq_zero.mp (congrFun h u))
    refine ⟨_, (card_orth hne).le, fun β hβ hat z hh hψ hz hsum => ?_⟩
    refine (hs _ hat z hh hψ hz).resolve_right fun h => hβ ?_
    simp only [mem_filter, mem_univ, true_and, mul_sub, sum_sub_distrib]
    rw [← hsum, h, sub_eq_zero]
    simp only [pair, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  · refine ⟨0, _, hK j w hw, fun ω hω Ψ y ⟨u0, h0⟩ _ => ?_⟩
    have hne : (fun u => ∑ i, Ψ u i j * w i) ≠ 0 := fun h => hω (by
      have := congrFun h u0
      simpa [h0] using this)
    refine ⟨_, (card_orth hne).le, fun β hβ hat z hh hψ hz _ => ?_⟩
    refine (hs _ hat z hh hψ hz).resolve_right fun h => hβ ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [← h]
    simp only [mul_sum, sum_mul, mul_assoc]
    exact sum_comm

omit [Fintype R] in
/-- the interpolants used in the sum check (and the encoding f_i) exist: ζ_j of full degree D = [K:F],
pairwise non-conjugate, |J|·D = k. -/
theorem hat_exists [FiniteDimensional F K] {κ : ℕ} (ζ : J → K)
    (hD : ∀ j, (minpoly F (ζ j)).natDegree = Module.finrank F K)
    (hinj : Function.Injective fun j => minpoly F (ζ j))
    (hk : Fintype.card J * Module.finrank F K = κ + 1) :
    ∃ hat : (R → J → K) → R → F[X], (∀ ψ i, (hat ψ i).natDegree ≤ κ) ∧
      ∀ ψ i j, aeval (ζ j) (hat ψ i) = ψ i j := by
  classical
  have hint : ∀ j, IsIntegral F (ζ j) := fun j => IsIntegral.of_finite F _
  let φ : degreeLT F (κ + 1) →ₗ[F] (J → K) :=
    (LinearMap.pi fun j => (aeval (ζ j)).toLinearMap) ∘ₗ (degreeLT F (κ + 1)).subtype
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, hf⟩ h0
    have hd : (∏ j, minpoly F (ζ j)) ∣ f := by
      refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_)
        fun j => minpoly.dvd F _ (congrFun h0 j)
      show IsCoprime _ _
      rw [(minpoly.irreducible (hint a)).coprime_iff_not_dvd]
      intro h
      exact hab (hinj (eq_of_monic_of_associated (minpoly.monic (hint a)) (minpoly.monic (hint b))
        ((minpoly.irreducible (hint a)).associated_of_dvd (minpoly.irreducible (hint b)) h)))
    ext1
    by_contra hne
    have h1 := natDegree_le_of_dvd hd hne
    rw [natDegree_prod _ _ fun j _ => minpoly.ne_zero (hint j)] at h1
    simp only [hD, sum_const, card_univ, smul_eq_mul, hk] at h1
    have := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp hf)
    exact absurd h1 (not_le.mpr this)
  haveI : FiniteDimensional F (degreeLT F (κ + 1)) :=
    (degreeLTEquiv F (κ + 1)).symm.finiteDimensional
  have hs : Function.Surjective φ := by
    rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    rw [(degreeLTEquiv F (κ + 1)).finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [hk]
  choose σ hσ using hs
  refine ⟨fun ψ i => (σ (ψ i)).1, fun ψ i => ?_, fun ψ i j => congrFun (hσ (ψ i)) j⟩
  have := mem_degreeLT.mp (σ (ψ i)).2
  by_cases h0 : (σ (ψ i)).1 = 0
  · simp [h0]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr this)

/-- completeness of the sum check and queries for the honest z2 = Σ hat_i f_i -/
theorem complete_sum {κ : ℕ} {ζ : J → K} {ψ s : R → J → K} {hat f : R → F[X]}
    (hh : ∀ i, (hat i).natDegree ≤ κ) (hf : ∀ i, (f i).natDegree ≤ κ)
    (hψ : ∀ i j, aeval (ζ j) (hat i) = ψ i j) (hs : ∀ i j, aeval (ζ j) (f i) = s i j) :
    (∑ i, hat i * f i).natDegree ≤ 2 * κ ∧ ∑ j, aeval (ζ j) (∑ i, hat i * f i) = pair ψ s ∧
      ∀ a, (∑ i, hat i * f i).eval a = ∑ i, (hat i).eval a * (f i).eval a := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_, ?_, ?_⟩
  · have := hh i; have := hf i; omega
  · simp [pair, hψ, hs]
  · simp [eval_finsetSum]

end RationalOpening
#print axioms RationalOpening.T_zero_or_few
#print axioms RationalOpening.gcd_reduce
#print axioms RationalOpening.T_cancel
#print axioms RationalOpening.pole_free_relation
#print axioms RationalOpening.pole_kills_inner
#print axioms RationalOpening.batch_false_claim
#print axioms RationalOpening.batch_pole_killer
#print axioms RationalOpening.card_orth
#print axioms RationalOpening.killer_row
#print axioms RationalOpening.killer_full
#print axioms RationalOpening.prob_queries
#print axioms RationalOpening.core
#print axioms RationalOpening.rbr
#print axioms RationalOpening.sound_adaptive
#print axioms RationalOpening.rbr_joint
#print axioms RationalOpening.hat_exists
#print axioms RationalOpening.complete_sum
