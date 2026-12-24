import Standards.Rfc9591Second
import Theorems.Field
import Mathlib.LinearAlgebra.Lagrange

/-! RFC 9591 in terms of Mathlib's polynomials and of discrete logarithms, and the proofs that the definitions which
run compute the same. -/
namespace Standards.Rfc9591Second.Mathematics
open Polynomial Rfc9591Second.Group

/-! ## Results without the names of errors -/

section
variable {α β : Type}

@[simp] theorem toOption_orError (e) (x : Option α) : (orError e x).toOption = x := by cases x <;> rfl
@[simp] theorem toOption_pure (a : α) : (pure a : Except Error α).toOption = some a := rfl
@[simp] theorem toOption_throw (e : Error) : (throw e : Except Error α).toOption = none := rfl
@[simp] theorem toOption_bind (x : Except Error α) (f : α → Except Error β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
@[simp] theorem toOption_map (f : α → β) (x : Except Error α) : (f <$> x).toOption = x.toOption.map f := by
  cases x <;> rfl
@[simp] theorem toOption_ite (c : Prop) [Decidable c] (x y : Except Error α) :
    (if c then x else y).toOption = if c then x.toOption else y.toOption := by split <;> rfl
@[simp] theorem toOption_mapM (f : α → Except Error β) (l : List α) :
    (l.mapM f).toOption = l.mapM fun a => (f a).toOption := by
  induction l <;> simp_all [Option.map_eq_bind]

end

/-! ## Polynomials -/

section
variable {p : ℕ} [NeZero p] [GF.OddPrime p]

/-- 4.2: the polynomial with a list of coefficients. -/
noncomputable def polynomial (a : List (GF p)) : (GF p)[X] := ∑ j : Fin a.length, monomial j a[j]

private theorem sum_zipIdx {α M : Type} [AddCommMonoid M] (f : α × ℕ → M) (a : List α) :
    (a.zipIdx.map f).sum = ∑ j : Fin a.length, f (a[j], j) := by
  rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) (by simp)

theorem evaluate_eq (a : List (GF p)) (x) : evaluate a x = (polynomial a).eval x := by
  simp [evaluate, polynomial, sum_zipIdx, eval_finsetSum]

theorem degree_polynomial (a : List (GF p)) : (polynomial a).degree < a.length := by
  simpa [polynomial, C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin a.length => a[j]

theorem lagrange_eq (L : List (GF p)) (x) : lagrange L x =
    if x ∈ L ∧ L.Nodup then .ok ((Lagrange.basis L.toFinset id x).eval 0) else .error .invalidParameters := by
  unfold lagrange; split
  · rename_i h
    rw [← List.prod_toFinset _ (h.2.erase x), h.2.erase_eq_filter, Lagrange.basis, eval_prod]
    refine congrArg Except.ok (Finset.prod_congr (by ext; simp [and_comm]) fun y _ => ?_)
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, id]
    rw [← neg_sub y, inv_neg]; ring
  · rfl

/-- C.1.1: the constant term of the polynomial of degree below the number of points. -/
theorem interpolate_eq {points : List (GF p × GF p)} {f : (GF p)[X]} (distinct : (points.map (·.1)).Nodup)
    (low : f.degree < points.length) (on : ∀ P ∈ points, P.2 = f.eval P.1) : interpolate points = .ok (f.eval 0) := by
  have each (l : List (GF p × GF p)) (h : l ⊆ points) :
      l.mapM (fun (x, y) => do return y * (← lagrange (points.map (·.1)) x)) = Except.ok
        ((l.map (·.1)).map fun x => f.eval x * (Lagrange.basis (points.map (·.1)).toFinset id x).eval 0) := by
    induction l with
    | nil => rfl
    | cons P l ih =>
      have m := h List.mem_cons_self
      rw [List.mapM_cons, ih (List.subset_of_cons_subset h)]
      simp only [lagrange_eq, List.mem_map_of_mem m, distinct, on P m]; rfl
  have := Lagrange.eq_interpolate (s := (points.map (·.1)).toFinset) (v := id) (f := f) Function.injective_id.injOn
    (by rwa [List.toFinset_card_of_nodup distinct, List.length_map])
  rw [interpolate, each _ fun _ h => h]
  conv_rhs => rw [this]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, id]
  rw [List.sum_toFinset _ distinct]; rfl

end

/-! ## The group -/

/-- 3.1: `log A a` says that `A` is the multiple `a B`, in a group of prime order with canonical encodings. -/
structure Logarithm (G : Group) (log : G.Element → G.Scalar → Prop) : Prop where
  I : log G.I 0
  B : log G.B 1
  add {A A' a a'} : log A a → log A' a' → log (G.add A A') (a + a')
  times {A a} (k : G.Scalar) : log A a → log (G.times k.val A) (k * a)
  name_eq_none {A a} : log A a → (G.name A = none ↔ a = 0)
  name_inj {A A' a a'} : log A a → log A' a' → (G.name A = G.name A' ↔ a = a')
  named {buf A} : G.named buf = some A → G.name A = some buf ∧ ∃ a, log A a
  named_name {buf A a} : log A a → G.name A = some buf → (G.named buf).isSome

section
variable {G : Group} [GF.OddPrime G.p] {log : G.Element → G.Scalar → Prop} (h : Logarithm G log)
include h

/-- A formal sum with a logarithm for each element. -/
theorem log_value {s : G.Sum} {a : List G.Scalar} (hs : List.Forall₂ (fun t a => log t.2 a) s a) :
    log s.value (List.zipWith (fun t a => t.1 * a) s a).sum := by
  induction hs with
  | nil => exact h.I
  | cons e _ ih => exact h.add (h.times _ e) ih

theorem vanishes_iff {s : G.Sum} {a : List G.Scalar} (hs : List.Forall₂ (fun t a => log t.2 a) s a) :
    s.Vanishes ↔ (List.zipWith (fun t a => t.1 * a) s a).sum = 0 := h.name_eq_none (log_value h hs)

theorem log_base (k : G.Scalar) : log (base k) k := by
  simpa [base] using log_value h (s := [(k, G.B)]) (.cons h.B .nil)

omit h in
theorem log_inExponent {A : List G.Element} {f} (hA : List.Forall₂ log A f) (x) :
    List.Forall₂ (fun t a => log t.2 a) (inExponent A x) f ∧
      (List.zipWith (fun t a => t.1 * a) (inExponent A x) f).sum = (polynomial f).eval x := by
  have := hA.length_eq
  refine ⟨List.forall₂_of_length_eq_of_get (by simpa [inExponent]) fun i h₁ h₂ => ?_, ?_⟩
  · simpa [inExponent] using hA.get (by simpa [inExponent] using h₁) h₂
  · rw [← evaluate_eq, evaluate]; congr 1
    exact List.ext_getElem (by simp [inExponent, this]) (by simp [inExponent, mul_comm])

/-- C.2: a share passes if and only if it lies on the committed polynomial. -/
theorem vssVerify_iff {T : Threshold G.p} {A : Vector G.Element T.min} {f} (hA : List.Forall₂ log A.toList f)
    (share : Share G) : vssVerify T share A ↔ share.sk = (polynomial f).eval share.id.val := by
  obtain ⟨e, e'⟩ := log_inExponent hA share.id
  rw [vssVerify, decide_eq_true_eq, vanishes_iff h (.cons h.B e), List.zipWith_cons_cons, List.sum_cons, e']
  simp [neg_add_eq_zero]

theorem log_keys {T : Threshold G.p} {A : Vector G.Element T.min} {f} (hA : List.Forall₂ log A.toList f)
    (i : Fin T.max) : log (T.groupInfo A).keys[i] ((polynomial f).eval (T.identifier i).val) := by
  obtain ⟨e, e'⟩ := log_inExponent hA (T.identifier i)
  simpa [Threshold.groupInfo, e'] using log_value h e

/-- 4.5: the logarithm of the group commitment is `∑ (dᵢ + ρᵢ eᵢ)`. -/
theorem log_groupCommitment {l : List (Commitment G)} {n : List (Nonces G)}
    (hl : List.Forall₂ (fun c n => log c.D n.d ∧ log c.E n.e) l n) {ρ s} (e : (groupCommitment l ρ).toOption = some s) :
    ∃ r, l.mapM (fun c => (ρ c.id).toOption) = some r ∧
      log s.value (List.zipWith (fun n ρ => n.d + ρ * n.e) n r).sum := by
  simp only [groupCommitment, toOption_map, toOption_mapM, toOption_bind, toOption_pure, Option.map_eq_some_iff] at e
  obtain ⟨t, e, rfl⟩ := e
  induction hl generalizing t with
  | nil => cases e; exact ⟨[], rfl, h.I⟩
  | cons hc _ ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨_, ⟨k, hk, rfl⟩, t, e, rfl⟩ := e
    obtain ⟨r, hr, ih⟩ := ih t e
    refine ⟨_, ⟨k, hk, r, hr, rfl⟩, ?_⟩
    simpa [Sum.value, add_assoc] using h.add (h.times 1 hc.1) (h.add (h.times k hc.2) ih)

end

/-! ## The protocol -/

private theorem lookup_mapM {α β : Type} [BEq α] [LawfulBEq α] {F : α → Option β} {l : List α} {B}
    (e : l.mapM (fun i => (F i).bind fun b => some (i, b)) = some B) (i) : B.lookup i = if i ∈ l then F i else none := by
  induction l generalizing B with
  | nil => cases e; rfl
  | cons j l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, ⟨b, hb, rfl⟩, B, e, rfl⟩ := e
    by_cases h : i = j
    · simp [h, hb]
    · simp [List.lookup_cons, ih e, h, beq_false_of_ne h]

/-- 4.4: the function of the identifier is the list. -/
theorem factor_eq {S : Suite} {σ : Session S} {B} (e : σ.factors.toOption = some B) (i) :
    (σ.factor i).toOption = (factorIn B i).toOption := by
  simp only [Session.factors, toOption_bind, toOption_mapM, toOption_pure, Option.bind_eq_some_iff] at e
  obtain ⟨t, ht, e⟩ := e
  rw [factorIn, toOption_orError, lookup_mapM e]
  split <;> simp [Session.factor, *]

theorem R_eq {S : Suite} (σ : Session S) : σ.R.toOption =
    σ.factors.toOption.bind fun B => (groupCommitment σ.commitments (factorIn B)).toOption.map Sum.value := by
  cases e : σ.factors.toOption with
  | some B =>
    obtain ⟨t, ht, -⟩ := Option.bind_eq_some_iff.1 ((toOption_bind ..).symm.trans e)
    simp [Session.R, groupCommitment, ht, factor_eq e, Function.comp_def]
  | none =>
    simp only [Session.R, Session.factors, groupCommitment, identifiers, toOption_bind, toOption_map, toOption_mapM,
      toOption_pure, List.mapM_map, Function.comp_def] at e ⊢
    cases ht : σ.transcript.toOption <;> simp only [ht, Option.bind_none, Option.bind_some, Option.map_eq_none_iff] at e ⊢
    generalize σ.commitments = l at e ⊢
    induction l with
    | nil => cases e
    | cons c l ih => 
      cases h : (σ.factor c.id).toOption
      · simp [h]
      · rw [List.mapM_cons, ih]; · simp
        rw [List.mapM_cons, h] at e
        revert e; cases List.mapM (m := Option) _ l <;> simp

variable {S : Suite} [GF.OddPrime S.p] {log : S.Element → S.Scalar → Prop} (h : Logarithm S.toGroup log)
include h

/-- B: the equation `z = r + c sk`. -/
theorem schnorrVerify_eq {R PK r sk} (hR : log R r) (hPK : log PK sk) (msg z) :
    S.schnorrVerify msg (R, z) PK = (fun c => decide (z = r + c * sk)) <$> S.challenge R PK msg := by
  have (c : S.Scalar) : Sum.Vanishes [(z, S.B), (-1, R), (-c, PK)] ↔ z = r + c * sk := by
    rw [vanishes_iff h (.cons h.B (.cons hR (.cons hPK .nil)))]; simp; grind
  simp only [Suite.schnorrVerify, this, bind_pure_comp]

/-- 5.3: a share passes if and only if it is the output of `sign`. -/
theorem verifyShare_eq (σ : Session S) {c : Commitment S.toGroup} {n : Nonces S.toGroup} {PK sk} (hD : log c.D n.d)
    (hE : log c.E n.e) (hPK : log PK sk) (z) :
    σ.verifyShare c PK z = (fun z' => decide (z = z')) <$> σ.sign ⟨c.id, sk⟩ n := by
  have (ρ w : S.Scalar) : Sum.Vanishes [(z, S.B), (-1, c.D), (-ρ, c.E), (-w, PK)] ↔ z = n.d + ρ * n.e + w * sk := by
    rw [vanishes_iff h (.cons h.B (.cons hD (.cons hE (.cons hPK .nil))))]; simp; grind
  simp only [Session.verifyShare, Session.sign, this, bind_pure_comp, map_bind, Functor.map_map]

/-- 6: in a group of prime order, an encoded signature is read and verified as in Appendix B. -/
theorem verify_eq (prime : S.point = S.named ∧ S.cofactor = 1) (PK msg sig) : S.verify PK msg sig =
    match S.named (first S.Ne sig.toList), S.named PK, deserializeScalar (sig.toList.drop S.Ne) with
    | some R, some A, .ok z => S.schnorrVerify msg (R, z) A
    | _, _, _ => pure false := by
  simp only [Suite.verify, prime]
  split
  · rename_i R A z hR hA hz
    obtain ⟨⟨eR, r, lR⟩, eA, a, lA⟩ := And.intro (h.named hR) (h.named hA)
    have (c : S.Scalar) : S.name (S.times 1 (Sum.value [(z, S.B), (-1, R), (-c, A)])) = none ↔
        Sum.Vanishes [(z, S.B), (-1, R), (-c, A)] := by
      have l := log_value h (s := [(z, S.B), (-1, R), (-c, A)]) (.cons h.B (.cons lR (.cons lA .nil)))
      have one : (1 : S.Scalar).val = 1 := Nat.mod_eq_of_lt (Fact.out : S.p.Prime).one_lt
      rw [h.name_eq_none (one ▸ h.times 1 l), Sum.Vanishes, h.name_eq_none l, one_mul]
    simp only [hR, hA, hz, Suite.schnorrVerify, Suite.challenge, serializeElement, eR, eA, this]; rfl
  · split
    · rename_i no _ _ _ _ _ _ hR hA hz; exact (no _ _ _ hR hA hz).elim
    · rfl

end Standards.Rfc9591Second.Mathematics
