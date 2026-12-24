import RigidMatrices.Claims.Compile
import RigidMatrices.Claims.Fewer
import RigidMatrices.Claims.Products
import RigidMatrices.Claims.NumberedField

/-!
# Many equations, a fixed number of claims

Each equation reduces to some claims, and any number of claims reduces to a fixed number. This file translates the
result into the terms of `Claims/Program.lean`, where only the tables are mentioned.
-/

noncomputable section

namespace RigidMatrices.Claims

open RankCode

variable {K α β : Type} [Field K] [Fintype K] {κ : Constants K} {N n C s v : ℕ}

/-- A property of the functions and the code of a setting. -/
abbrev Property (κ : Constants K) (N n : ℕ) : Type :=
  ∀ ⦃size⦄ ⦃F : NumberedField size⦄, Jets K κ.σ κ.length n (Element F) → Code κ.grid N (Element F) → Prop

/-- Some setting of size at most `(2 N) ^ C` explains the tables, and has the property `p`. -/
def Explained (κ : Constants K) (C : ℕ) (T : Tables K κ.format N n) (p : Property κ N n) : Prop :=
  ∃ size ≤ (2 * N) ^ C, ∃ (F : NumberedField size) (S : Setting κ T (Element F)),
    S.jets.count ≤ (2 * N) ^ C ∧ p S.jets S.code

/-- The same, in the order in which things are guessed. -/
theorem explained_iff {T : Tables K κ.format N n} {p : Property κ N n} : Explained κ C T p ↔
    ∃ size ≤ (2 * N) ^ C, ∃ F : NumberedField size, ∃ J : {J : Jets K κ.σ κ.length n _ // J.count ≤ (2 * N) ^ C},
      ∃ c, (∃ S : Setting κ T (Element F), S.jets = J.1 ∧ S.code = c) ∧ p J.1 c := by
  refine exists_congr fun _ => and_congr_right' (exists_congr fun _ => ⟨?_, ?_⟩)
  · exact fun ⟨S, few, h⟩ => ⟨⟨_, few⟩, _, ⟨S, rfl, rfl⟩, h⟩
  · rintro ⟨⟨_, few⟩, _, ⟨S, rfl, rfl⟩, h⟩
    exact ⟨S, few, h⟩

/-- The tables come from some setting of polynomial size. -/
def Valid (κ : Constants K) (C : ℕ) ⦃N n : ℕ⦄ (T : Tables K κ.format N n) : Prop := Explained κ C T fun _ _ _ _ => True

theorem Valid.lifts {T : Tables K κ.format N n} : Valid κ C T → T.Lifts := fun ⟨_, _, _, S, _⟩ => S.lifts

/-! ## Claims, as read from the tables -/

/-- The term for a coefficient matrix. -/
def Computed.term {F : Quantity κ α} (h : Computed F) (k : Fin κ.length) : Term κ.format α := Exists.choose (h k.val)

/-- What a claim about the first coefficient matrices of a computed quantity means. -/
theorem Computed.member_iff {F : Quantity κ α} (h : Computed F) (r : Run κ α) (c : CodeName) :
    (r.tables.Member c fun k => r.val (h.term k)) ↔
      ∃ y, Represents r.jets (κ.codeLevel c) (κ.codePrecision c) (F r) y ∧ (c = .vanishing → y = 0) := by
  have value (k : Fin κ.length) : r.val (h.term k) = coefficient k.val (F r) := (Exists.choose_spec (h k.val) r).symm
  simp only [value]
  refine (r.setting.member_iff c _).trans (exists_congr fun y => and_congr_left' ?_)
  exact forall₂_congr fun u v => IsJet.congr_iff (agree_ofJet (F r u v) (κ.codePrecision_le c))

theorem Computed.short_iff {F : Quantity κ α} (h : Computed F) (r : Run κ α) :
    (r.tables.Member .short fun k => r.val (h.term k)) ↔ ∃ y, r.HasValue (F r) y :=
  (h.member_iff r .short).trans ⟨fun ⟨y, h, _⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, h, nofun⟩⟩

theorem Computed.vanishing_iff {F : Quantity κ α} (h : Computed F) (r : Run κ α) :
    (r.tables.Member .vanishing fun k => r.val (h.term k)) ↔ r.HasValue (F r) 0 :=
  (h.member_iff r .vanishing).trans ⟨fun ⟨y, h, zero⟩ => by rw [← zero rfl]; exact h, fun h => ⟨0, h, fun _ => rfl⟩⟩

/-- Whether the claims are true can be read from the tables, without the setting. -/
theorem Run.satisfies_iff (r : Run κ α) (S Z : List (Claimed κ α)) : r.Satisfies S Z ↔
    (∀ F ∈ S, r.tables.Member .short fun k => r.val (Computed.term F.2 k)) ∧
      ∀ F ∈ Z, r.tables.Member .vanishing fun k => r.val (Computed.term F.2 k) :=
  and_congr (forall₂_congr fun F _ => (Computed.short_iff F.2 r).symm)
    (forall₂_congr fun F _ => (Computed.vanishing_iff F.2 r).symm)

/-- So the honest prover may have a different setting in mind. -/
theorem Reduces.any_setting {P Q : Run κ α → Prop} (h : Reduces P Q s v) :
    Reduces (fun r => ∃ (L : Type) (field : Field L) (finite : Fintype L) (setting : Setting κ r.tables L),
      P { r with L, field, finite, setting }) Q s v := by
  obtain ⟨S, Z, D, hS, hZ, h⟩ := h
  refine ⟨S, Z, D, hS, hZ, fun r => ⟨?_, (h r).2⟩⟩
  rintro honest ⟨L, field, finite, setting, p⟩
  let other : Run κ α := { r with L, field, finite, setting }
  have := (other.satisfies_iff S Z).1 ((h other).1 honest p)
  exact (r.satisfies_iff S Z).2 this

/-- A list may be filled up with a member that has the property. -/
theorem forall_getD {γ : Type*} {l : List γ} (p : γ → Prop) {d : γ} (le : l.length ≤ s) (h : p d) :
    (∀ i : Fin s, p (l.getD i.val d)) ↔ ∀ x ∈ l, p x := by
  simp only [List.getD_eq_getElem?_getD]
  refine ⟨fun all x mem => ?_, fun all i => ?_⟩
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    simpa only [List.getElem?_eq_getElem lt, Option.getD_some] using all ⟨i, by omega⟩
  · cases e : l[i.val]? with
    | none => exact h
    | some x => exact all x (List.mem_of_getElem? e)

/-- A reduction gives a test. Its lists are filled up with claims about the zero matrix. -/
theorem Reduces.exists_test {P Q : Run κ α → Prop} (h : Reduces P Q s v) (default : α) :
    ∃ (t : Test κ.format α (s + v)) (D : ℕ), ∀ {N n} {T : Tables K κ.format N n} {b x y}
      {L : Type} [Field L] [Fintype L] (S : Setting κ T L), Runs T b (x ∘ t.input) t.program y →
        ∃ (val : Term κ.format α → Square N (Fin n → K)) (obeys : ∀ t : Term κ.format α, t.Obeys T b val),
          (∀ a, val (.input a) = x a) ∧ (b = 0 → P ⟨N, n, T, b, val, obeys, L, S⟩ → t.Passes T y) ∧
          (D * b < N → t.Passes T y → Q ⟨N, n, T, b, val, obeys, L, S⟩) := by
  obtain ⟨S, Z, D, hS, hZ, h⟩ := h
  let blank : Claimed κ α := ⟨fun _ => 0, Computed.zero⟩
  let claim : Fin s ⊕ Fin v → Claimed κ α :=
    Sum.elim (fun i => S.getD i.val blank) fun i => Z.getD i.val blank
  let code : Fin s ⊕ Fin v → CodeName := Sum.elim (fun _ => .short) fun _ => .vanishing
  obtain ⟨R, source, program, result, correct⟩ := Term.exists_program (K := K) default
    fun i : (Fin s ⊕ Fin v) × Fin κ.length => Computed.term (claim i.1).2 i.2
  have number : Fin (s + v) ≃ Fin s ⊕ Fin v := finSumFinEquiv.symm
  refine ⟨⟨R, source, program, fun i => code (number i), fun i k => result (number i, k)⟩, D, ?_⟩
  intro N n T b x y L _ _ setting runs
  obtain ⟨val, obeys, inputs, results⟩ := correct (x := x) setting.lifts runs
  let r : Run κ α := ⟨N, n, T, b, val, obeys, L, setting⟩
  have zero : r.HasValue (blank.1 r) 0 := fun _ _ => .zero (κ.codeLevel_le .short) (κ.codePrecision_le .short)
  have shorts := (forall_congr' fun i => Computed.short_iff (claim (.inl i)).2 r).trans
    (forall_getD (fun F : Claimed κ α => ∃ y, r.HasValue (F.1 r) y) (d := blank) hS ⟨0, zero⟩)
  have zeros := (forall_congr' fun i => Computed.vanishing_iff (claim (.inr i)).2 r).trans
    (forall_getD (fun F : Claimed κ α => r.HasValue (F.1 r) 0) (d := blank) hZ zero)
  have same : (∀ i, T.Member (code (number i)) fun k => y (result (number i, k))) ↔ r.Satisfies S Z := by
    refine (number.forall_congr_right (q := fun i => T.Member (code i) fun k => y (result (i, k)))).trans ?_
    simp only [results, Sum.forall]
    exact and_congr shorts zeros
  exact ⟨val, obeys, inputs, fun honest p => same.2 ((h r).1 honest p),
    fun small passes => (h r).2 small (same.1 passes)⟩

/-- The number of claims that are left in the end: a batch of short claims, and a vanishing claim for each slot. -/
abbrev Constants.claims (κ : Constants K) : ℕ := κ.σ.batch + Fintype.card κ.grid.Slot

/-- If one instance of a condition reduces to claims, then any number of instances are checked by a fixed number of
claims. -/
theorem batching_of_reduces (contracts : κ.Contracts) {P : Condition K κ.format β} {helpers : ℕ}
    {Helped : Condition K κ.format (β ⊕ Fin helpers)} (default : β)
    (exists_helpers : ∀ {N n} {T : Tables K κ.format N n} {x}, Valid κ C T → P T x → ∃ h, Helped T (Sum.elim x h))
    (reduces : ∀ (α : Type) (input : β ⊕ Fin helpers → α), ∃ s v,
      Reduces (fun r : Run κ α => Helped r.tables fun a => r.input (input a))
        (fun r => P r.tables fun a => r.input (input (.inl a))) s v) :
    Batching (Valid κ C) P Helped κ.claims := by
  refine ⟨exists_helpers, fun g pos => ?_⟩
  choose s v each using fun i : Fin g => reduces _ (Prod.mk i)
  have common (i) :=
    (each i).mono (Finset.le_sup (f := s) (Finset.mem_univ i)) (Finset.le_sup (f := v) (Finset.mem_univ i))
  obtain ⟨t, D, correct⟩ := ((Reduces.all common).bounded contracts).exists_test (⟨0, pos⟩, .inl default)
  refine ⟨t, D, ?_⟩
  rintro N n T b x y ⟨_, _, _, S, _⟩ runs
  obtain ⟨val, obeys, inputs, h⟩ := correct (x := x) S runs
  obtain rfl : (fun a => val (.input a)) = x := funext inputs
  exact h

/-! ## The three kinds of equations -/

/-- Sums need no helpers. -/
theorem batching_sum (contracts : κ.Contracts) : Batching (Valid κ C) IsSum (helpers := 0)
    (fun _ _ T x => IsSum T fun a => x (.inl a)) κ.claims := by
  refine batching_of_reduces contracts 0 (fun _ h => ⟨Fin.elim0, h⟩) fun α input => ?_
  have x (i) := ComputedMatrix.input (κ := κ) (input (.inl i))
  exact ⟨_, _, ((x 0).add (x 1)).costs_eq (x 2)⟩

/-- Neither do membership equations. -/
theorem batching_member (contracts : κ.Contracts) (c : CodeName) : Batching (Valid κ C) (IsMember c) (helpers := 0)
    (fun _ _ T x => IsMember c T fun a => x (.inl a)) κ.claims := by
  refine batching_of_reduces contracts (0 : Fin κ.length) (fun _ h => ⟨Fin.elim0, h⟩) fun α input => ?_
  have sizes := κ.sizes
  have costs {F : Quantity κ α} (h : Computed F) : ∃ s v,
      Costs (fun r => ∃ y, Represents r.jets (κ.codeLevel c) (κ.codePrecision c) (F r) y ∧
        (c = .vanishing → y = 0)) s v := by
    cases c <;> simp only [Constants.codeLevel, Constants.codePrecision, reduceCtorEq, false_imp_iff, and_true,
      forall_true_left, exists_eq_right]
    exacts [⟨_, _, h.costs_function (by omega)⟩, ⟨_, _, h.costs_function (by omega)⟩,
      ⟨_, _, h.short⟩, ⟨_, _, h.vanishing⟩]
  have inputs (k) := ComputedMatrix.input (κ := κ) (input (.inl k))
  have computed := Computed.ofJets inputs
  obtain ⟨s, v, h⟩ := costs computed
  exact ⟨s, v, h.of_iff fun r => r.setting.member_iff c fun k => r.input (input (.inl k))⟩

/-- The number of helper matrices for one product. -/
@[irreducible] def Constants.helpers (κ : Constants K) : ℕ := Fintype.card (κ.Helper × Fin κ.length)

/-- Where a coefficient matrix of a helper is kept. -/
def Constants.helper (κ : Constants K) : κ.Helper × Fin κ.length ≃ Fin κ.helpers :=
  Fintype.equivFinOfCardEq (Constants.helpers.eq_1 κ).symm

/-- The helpers among the matrices `x` are right for some setting. -/
def HelpedProduct (κ : Constants K) (C : ℕ) : Condition K κ.format (Fin 3 ⊕ Fin κ.helpers) := fun _ _ T x =>
  Explained κ C T fun _ _ J c =>
    ∃ W, Encoded J c (fun i => x (.inl i)) (fun h => ofJets fun k => x (.inr (κ.helper (h, k)))) W

/-- With valid tables, a true product has helpers. -/
theorem Valid.exists_helpers {T : Tables K κ.format N n} {x : Fin 3 → Square N (Fin n → K)} (valid : Valid κ C T)
    (product : x 0 * x 1 = x 2) : ∃ h, HelpedProduct κ C T (Sum.elim x h) := by
  obtain ⟨size, small, F, S, few, -⟩ := valid
  obtain ⟨H, W, h⟩ := S.exists_encoded product
  refine ⟨fun i => coefficient (κ.helper.symm i).2.val (H (κ.helper.symm i).1), size, small, F, S, few, W, ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
  exact ⟨fun i u v => (IsJet.congr_iff (agree_ofJet (H i u v) le_rfl)).2 (h.values i u v),
    fun i => (coefficient_ofJets (fun k : Fin κ.length => coefficient k.val (H (i, none))) 0).trans (h.leading i),
    h.encodes, h.product⟩

/-- Products are checked with these helpers. -/
theorem batching_product (contracts : κ.Contracts) :
    Batching (Valid κ C) IsProduct (HelpedProduct κ C) κ.claims := by
  refine batching_of_reduces contracts 0 (fun valid product => valid.exists_helpers product) fun α input => ?_
  have x (i) := ComputedMatrix.input (κ := κ) (input (.inl i))
  have coefficients (h k) := ComputedMatrix.input (κ := κ) (input (.inr (κ.helper (h, k))))
  have H (h) := Computed.ofJets (coefficients h)
  obtain ⟨s, v, h⟩ := reduces_product x H
  exact ⟨s, v, h.any_setting.imp (fun _ ⟨_, _, F, S, _, helped⟩ => ⟨Element F, _, inferInstance, S, helped⟩)
    fun _ => id⟩

end RigidMatrices.Claims
