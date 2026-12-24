import SymmetricActions.Protocol.Tests
import SymmetricActions.Protocol.Explicit
import SymmetricActions.Clusters

/-! # Step 2: a false symmetry gives a key

The parties run the derivation of every layout on their list. They do not know which cluster of each cell looks interchangeable
with the anchors, and they need not: the tests try all the choices (the proof of Theorem 15.4, Step 1).

The files of this folder can be read in this order.
* One exchange: `Equations`, `Cards`, `Lines`, `Gadget`, `Exchange`.
* From a derivation to a chain of exchanges: `Program`, `Wires`, `Square`, `Coefficients`, `Compile`, `Explicit`.
* From a chain to a key: `Run`, `Reading`, `Hybrid`, `FirstGadget`, `Amplify`, `Parties`, `Security`.
* Machines and circuits: `CardParties`, `Conversation`, the three files on time, `Setup`, `Tests`.
* The converse: `Soundness`, `Sifting`, `Opening`, `Eavesdropper`, `Converse`. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Filter Complexity Cryptography
set_option synthInstance.maxSize 2000

variable {n : ℕ}

/-- The setup has a program that derives the conclusion of this layout from its premise. -/
def Setup.Covers {d : ℕ → ℕ} (U : Setup d) (L : Layout n) : Prop :=
  ∃ j, (U.program n j).conclusion = L.conclusion ∧ ∀ Λ, L.LooksSymmetric Λ → (U.program n j).premise.SatisfiedBy Λ

theorem looksSymmetric_mono {L : Layout n} {Λ Λ' : Claim n → Prop} (h : L.LooksSymmetric Λ) (le : ∀ ρ, Λ ρ → Λ' ρ) :
    L.LooksSymmetric Λ' :=
  ⟨fun p hp => le _ (h.1 p hp), fun V hV => (h.2 V hV).imp fun _ h => ⟨h.1, h.2.1, fun p hp => le _ (h.2.2 p hp)⟩⟩

/-- A layout can look symmetric only if each cell has room for a cluster. -/
theorem looksSymmetric_true_iff (L : Layout n) : L.LooksSymmetric (fun _ => True) ↔ ∀ V ∈ L.cells, L.ζ ≤ V.card := by
  simp only [Layout.LooksSymmetric, implies_true, true_and, and_true]
  refine forall₂_congr fun V _ => ⟨fun ⟨β, injective, mem⟩ => ?_, fun le => ?_⟩
  · simpa using Finset.card_le_card_of_injOn (s := .univ) β (fun k _ => mem k) injective.injOn
  · obtain ⟨β, sub⟩ := Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin _).trans_le le)
    exact ⟨β, β.injective, Set.range_subset_iff.1 sub⟩

/-- The parties can write down programs for all the layouts that might be false symmetries. -/
theorem exists_setup (derivable : RotationIsDerivable) {d : ℕ → ℕ} {layouts : ∀ n, List (Layout n)} (usable : Usable d layouts) :
    ∃ U : Setup d, ∀ᶠ n in atTop, ∀ L ∈ layouts n, L.LooksSymmetric (fun _ => True) → U.Covers L := by
  obtain ⟨ζ, r, valid⟩ := usable.valid
  obtain ⟨n₀, derivable⟩ := derivable ζ r
  obtain ⟨good, hgood, mem⟩ : ∃ good : ∀ n, List (Layout n), PTime (clock d) good ∧
      ∀ n L, L ∈ good n ↔ L ∈ layouts n ∧ n₀ ≤ n ∧ L.LooksSymmetric fun _ => True :=
    ⟨fun n => (layouts n).filter fun L => n₀ ≤ n ∧ ∀ V ∈ L.cells, L.ζ ≤ V.card, by polytime [usable.listed],
      by simp [looksSymmetric_true_iff]⟩
  let J (n : ℕ) := Fin (good n).length
  let L (p : Σ n, J n) : Layout p.1 := (good p.1)[p.2.1]
  have hJ : Listed (clock d) J := .fin hgood.length
  have hL : PTime (ext (clock d) J) L := by unfold L J; polytime
  have spec (p) := (mem _ (L p)).1 (List.getElem_mem _)
  obtain ⟨premise, satisfied, derives⟩ := derivable _ (ext (clock d) J) _ L ptime_degree.weaken hL fun p =>
    let ⟨valid, small, cells⟩ := valid _ _ (spec p).1
    ⟨valid, small, (spec p).2.1, cells⟩
  obtain ⟨S, m, P, hS, hm, hP, program⟩ := exists_programs ptime_degree hJ (ptime_layout_conclusion ptime_degree.weaken hL) derives
    fun p => satisfied p _ (spec p).2.2
  have few (p) : (freePoints (L p).conclusion).card ≤ d p.1 :=
    le_trans (Finset.card_le_card fun q h => Finset.mem_compl.2 fun mem =>
      (Finset.mem_filter.1 h).2 _ (mem_agrees.2 ⟨mem, rfl⟩)) (usable.testable _ _ (spec p).1)
  refine ⟨{ J, I := fun n => Register n (Named (S n)), m, program := P, slack := usable.slack, listedJ := hJ
            listedI := by polytime, ptime_m := hm, ptime_program := hP, opens := fun n j => (program n j).2.2.2
            runnable := fun n pos => ⟨pos, fun j => (program n j).1, fun j => (program n j).2.1 ▸ few ⟨n, j⟩⟩ }, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n large L listed room
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem ((mem n L).2 ⟨listed, large, room⟩)
  exact ⟨⟨j, lt⟩, (program n _).2.1, fun Λ h => (program n _).2.2.1 Λ (satisfied ⟨n, j, lt⟩ Λ h)⟩

/-- There are few ways to choose a cluster in each cell, and each way needs only small claims. -/
theorem exists_choices {L : Layout n} (valid : L.Valid) {k : ℕ} (small : L.points.card < k) :
    ∃ choices : List (Claim n → Prop), choices.length ≤ n ^ k ∧ (∀ Λ ∈ choices, L.LooksSymmetric Λ ∧ ∀ ρ, Λ ρ → ρ.card ≤ k) ∧
      ∀ looksTrue, L.LooksSymmetric looksTrue → ∃ Λ ∈ choices, ∀ ρ, Λ ρ → looksTrue ρ := by
  classical
  let all : Finset (L.cells.toFinset → Cluster n L.ζ) := {β | ∀ V, Function.Injective (β V) ∧ ∀ i, β V i ∈ V.1}
  let claims (β : L.cells.toFinset → Cluster n L.ζ) (ρ : Claim n) : Prop :=
    ∃ p ∈ L.rest, ρ = L.claim (L.anchor 2) {p} ∨ ∃ V, ρ = L.claim (β V) {p}
  have size (β p) : (L.claim β {p}).card ≤ k := Finset.card_image_le.trans ((Finset.card_union_le ..).trans small)
  refine ⟨all.toList.map claims, ?_, List.forall_mem_map.2 fun β hβ => ⟨⟨fun p hp => ⟨p, hp, .inl rfl⟩, fun V hV => ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    obtain empty | ⟨β, hβ⟩ := all.eq_empty_or_nonempty
    · simp [empty]
    replace hβ := (Finset.mem_filter.1 hβ).2
    have fit : Fintype.card (Fin L.ζ × L.cells.toFinset) ≤ L.points.card := by
      refine Finset.card_le_card_of_injOn (s := .univ) (fun q => β q.2 q.1)
        (fun q _ => Layout.mem_points.2 (.inr ⟨_, List.mem_toFinset.1 q.2.2, (hβ _).2 _⟩)) ?_
      rintro ⟨i, V⟩ - ⟨i', V'⟩ - (eq : β V i = β V' i')
      obtain rfl : V = V' := Subtype.ext <| by_contra fun ne => Finset.disjoint_left.1
        (valid.cells.forall (List.mem_toFinset.1 V.2) (List.mem_toFinset.1 V'.2) ne)
        ((hβ V).2 i) (eq ▸ (hβ V').2 i')
      rw [(hβ V).1 eq]
    refine (Finset.card_le_univ all).trans (le_of_eq_of_le ?_ (Nat.pow_le_pow_right valid.rest.choose.pos (fit.trans small.le)))
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul]
  · have spec := (Finset.mem_filter.1 (Finset.mem_toList.1 hβ)).2 ⟨V, List.mem_toFinset.2 hV⟩
    exact ⟨_, spec.1, spec.2, fun p hp => ⟨p, hp, .inr ⟨_, rfl⟩⟩⟩
  · rintro _ ⟨p, -, rfl | ⟨V, rfl⟩⟩ <;> exact size ..
  · rintro looksTrue ⟨anchor, cells⟩
    choose β injective mem looks using fun V : L.cells.toFinset => cells V (List.mem_toFinset.1 V.2)
    refine ⟨claims β,
      List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun V => ⟨injective V, mem V⟩⟩)), ?_⟩
    rintro _ ⟨p, hp, rfl | ⟨V, rfl⟩⟩
    exacts [anchor p hp, looks V p hp]

/-- Several short lists are collected in one. -/
theorem exists_collected {ι β : Type} {l : List ι} {B : ℕ} {good : β → Prop} {R : ι → List β → Prop}
    (h : ∀ i ∈ l, ∃ part : List β, part.length ≤ B ∧ (∀ t ∈ part, good t) ∧ R i part) :
    ∃ all : List β, all.length ≤ l.length * B ∧ (∀ t ∈ all, good t) ∧ ∀ i ∈ l, ∃ part, part ⊆ all ∧ R i part := by
  choose! part short good spec using h
  refine ⟨l.flatMap part, ?_, List.forall_mem_flatMap.2 good, fun i hi => ⟨part i, fun _ => List.mem_flatMap_of_mem hi, spec i hi⟩⟩
  simpa using (l.map fun i => (part i).length).sum_le_length_nsmul B (List.forall_mem_map.2 short)

theorem le_pow_of_pbound {d B : ℕ → ℕ} (h : PBound (clock d) B) : ∃ C, ∀ n k, 2 ≤ n → d n < k → B n ≤ n ^ (C * k) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨4 * c, fun n k two lt => (hc n).trans ?_⟩
  have first : n ≤ n ^ k := Nat.le_self_pow (by omega) n
  have second : n ^ d n ≤ n ^ k := Nat.pow_le_pow_right (by omega) lt.le
  have room : 2 ^ 3 * n ^ k ≤ (n ^ k) ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (two.trans first) 3)
  have size : (clock d n).size = (enc n).size + (enc (n ^ d n)).size + 1 := rfl
  rw [mul_comm, pow_mul, pow_mul, size, size_enc_nat, size_enc_nat]
  exact Nat.pow_le_pow_left (by omega) c

/-- Against the protocol of a setup, an eavesdropper with advantage `η` exposes every false symmetry that the setup covers. -/
theorem Setup.exposes {d : ℕ → ℕ} (U : Setup d) {layouts : ∀ n, List (Layout n)} (usable : Usable d layouts)
    (covers : ∀ᶠ n in atTop, ∀ L ∈ layouts n, L.LooksSymmetric (fun _ => True) → U.Covers L) {A : Action} (hA : A.IsEfficient)
    (Q : QuantumModel) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (∀ x, (((U.protocol n).acting (A.Object n)).on x).error ≤ 1 / 2 ^ n) ∧
      ∀ k, d n < k → k ≤ n → (∀ L ∈ layouts n, L.points.card < k) →
        ∀ (eve : ((U.protocol n).acting (A.Object n)).Eavesdropper) (S : ℝ), 1 ≤ S → Q.Computes eve S →
          ∃ tests : List (Test A n k), tests.length ≤ n ^ (C * k) ∧ (∀ test ∈ tests, Q.Computes test (S * (n : ℝ) ^ (C * k))) ∧
            ∀ x (η : ℝ), 1 / 2 ^ n ≤ η → η ≤ ((U.protocol n).acting (A.Object n)).advantage x eve → ∀ L ∈ layouts n,
              ¬L.IsFalseSymmetry (MulAction.stabilizer _ x) (LooksTrue tests (η / (n : ℝ) ^ (C * k)) x) := by
  obtain ⟨B, hB, exists_tests⟩ := U.exists_tests hA
  obtain ⟨C, bound⟩ := le_pow_of_pbound ((usable.listed.length.pbound.mul hB).add (((PBound.const 4).mul hB).add (.const 1)))
  refine ⟨C + 1, ?_⟩
  filter_upwards [covers, eventually_ge_atTop 2] with n covers two
  refine ⟨fun x => U.error_le (by omega) x, fun k lt le small eve S one heve => ?_⟩
  replace bound := bound n k two lt
  have large : 4 * (B n : ℝ) + 1 ≤ (n : ℝ) ^ ((C + 1) * k) := by
    exact_mod_cast ((Nat.le_add_left ..).trans bound).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k C.le_succ))
  have each : ∀ L ∈ layouts n, ∃ tests : List (Test A n k), tests.length ≤ n ^ k * B n ∧
      (∀ test ∈ tests, Q.Computes test (S + B n)) ∧ ∀ x (γ : ℝ), 0 ≤ γ →
        L.IsFalseSymmetry (MulAction.stabilizer _ x) (LooksTrue tests γ x) →
          ((U.protocol n).acting (A.Object n)).advantage x eve ≤ B n * γ + 1 / 2 ^ (n + 1) := fun L listed => by
    by_cases room : L.LooksSymmetric fun _ => True
    swap
    · exact ⟨[], by simp, by simp, fun _ _ _ h => absurd (looksSymmetric_mono h.1 fun _ _ => trivial) room⟩
    obtain ⟨j, conclusion, satisfied⟩ := covers L listed room
    obtain ⟨choices, few, fit, choice⟩ := exists_choices (usable.valid.choose_spec.choose_spec n L listed).1 (small L listed)
    obtain ⟨tests, short, size, parts⟩ := exists_collected fun Λ hΛ =>
      exists_tests n (by omega) Q eve S heve k le j Λ (fit Λ hΛ).2 (satisfied Λ (fit Λ hΛ).1)
    refine ⟨tests, short.trans (Nat.mul_le_mul_right _ few), size, fun x γ nonneg ⟨looks, refuted⟩ => ?_⟩
    obtain ⟨Λ, hΛ, looks⟩ := choice _ looks
    obtain ⟨part, sub, secure⟩ := parts Λ hΛ
    exact secure x γ nonneg ((active_iff ..).2 (conclusion ▸ refuted)) fun ρ hρ test mem => looks ρ hρ test (sub mem)
  obtain ⟨tests, short, size, parts⟩ := exists_collected each
  have nonneg := (B n).cast_nonneg (α := ℝ)
  refine ⟨tests, short.trans ?_, fun test mem => (size test mem).mono ?_, fun x η noticeable advantage L listed ⟨looks, refuted⟩ => ?_⟩
  · rw [add_one_mul, pow_add, mul_comm (n ^ k), ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans bound)
  · calc S + B n ≤ S * (1 + B n) := by linarith [mul_le_mul_of_nonneg_right one nonneg]
      _ ≤ _ := by gcongr; linarith
  obtain ⟨part, sub, secure⟩ := parts L listed
  have pos : 0 < η := lt_of_lt_of_le (by positivity) noticeable
  have little := secure x (η / (n : ℝ) ^ ((C + 1) * k)) (by positivity)
    ⟨looksSymmetric_mono looks fun ρ h test mem => h test (sub mem), refuted⟩
  have quarter : B n * (η / (n : ℝ) ^ ((C + 1) * k)) ≤ η / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left large pos.le]
  rw [pow_succ, ← div_div] at little
  linarith

end SymmetricActions.Cards
