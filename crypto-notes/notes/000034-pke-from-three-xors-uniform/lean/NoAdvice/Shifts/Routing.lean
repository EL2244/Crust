import NoAdvice.Shifts.Polynomials
import Foundations.PolyTime.Bits.Spanned

/-! # Finding the summands

The proof for circuits shows that some polynomial lies in a sum of spaces, and then chooses its summands. A reduction
has to compute them. Each of the spaces is described monomial by monomial. So it is enough to split the coefficient of
each monomial among the spaces that allow this monomial, and that is a linear system. This is the argument of Lemma 19.4
of the paper, for any spaces of this kind. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Unif MvPolynomial Classical

/-! ## Monomials -/

/-- The exponents of a product of variables. -/
def exponents {N : Type} (l : List N) : N →₀ ℕ := Multiset.toFinsupp l

theorem exponents_apply {N : Type} (l : List N) (ν : N) : exponents l ν = l.count ν := Multiset.coe_count ..

theorem exponents_diff {N : Type} (l l' : List N) : exponents (l.diff l') = exponents l - exponents l' := by
  ext ν
  simp only [Finsupp.tsub_apply, exponents_apply, List.count_diff]

theorem toMultiset_exponents {N : Type} (l : List N) : (exponents l).toMultiset = l := Multiset.toFinsupp_toMultiset _

theorem mem_support_exponents {N : Type} {l : List N} {ν : N} : ν ∈ (exponents l).support ↔ ν ∈ l := by
  simp [exponents]

theorem prod_map_X {X N : Type} (l : List N) : (l.map MvPolynomial.X).prod = (monomial (exponents l) 1 : Poly X N) := by
  induction l with
  | nil => simp [exponents]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, MvPolynomial.X, monomial_mul_monomial, one_mul, ← Multiset.toFinsupp_singleton,
      exponents, ← map_add]
    rfl

theorem term_eq {X N : Type} (t : Table X × List N) : term t = monomial (exponents t.2) t.1 := by
  rw [term, prod_map_X, C_mul_monomial, mul_one]

variable {α : Type} {e : α → Unif.Tree} {X N D P : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (N a)]
  [∀ a, Coded (D a)] [∀ a, Fintype (D a)] [∀ a, Coded (P a)] [∀ a, Fintype (P a)]

theorem ptime_diff {l l' : ∀ a, List (N a)} (hl : PTime e l) (hl' : PTime e l') : PTime e fun a => (l a).diff (l' a) :=
  (PTime.foldl_of_small (f := fun _ => List.erase) hl' hl
    (PTime.congr (f := fun p => p.1.2.take (p.1.2.idxOf p.2) ++ p.1.2.drop (p.1.2.idxOf p.2 + 1)) (by ptime)
      fun _ => (List.erase_eq_eraseIdx_of_idxOf rfl).trans (List.eraseIdx_eq_take_drop_succ ..))
    hl.size fun _ _ => size_enc_le_of_sublist (by rw [← List.diff_eq_foldl]; exact List.diff_sublist ..)).congr
    fun _ => List.diff_eq_foldl ..

/-! ## Splitting a vector -/

/-- A vector in a sum of spaces with computed generators is split by a computed linear map. -/
theorem exists_split {U : ∀ a, D a → Submodule F2 (P a → F2)} (hP : Unif.Listed e P) (hD : Unif.Listed e D)
    (hU : USpan (ext e D) fun p => U p.1 p.2) :
    ∃ σ : ∀ a, D a → (P a → F2) →+ P a → F2, PTime (ext (ext e D) fun p => P p.1 → F2) (fun q => σ q.1.1 q.1.2 q.2) ∧
      (∀ a x t, σ a x t ∈ U a x) ∧ ∀ a, ∀ t ∈ ⨆ x, U a x, ∑ x, σ a x t = t := by
  obtain ⟨l, hl, span⟩ := hU
  obtain ⟨l, rfl⟩ : ∃ l' : ∀ a, D a → List (P a → F2), l = fun p : Σ a, D a => l' p.1 p.2 :=
    ⟨fun a x => l ⟨a, x⟩, rfl⟩
  obtain ⟨M, hM, solves⟩ := PTime.exists_solver (e := e) (ι := fun a => Σ x, Fin (l a x).length)
    (v := fun a i => (l a i.1)[i.2.1]) (by ptime) hP
  refine ⟨fun a x => .mk' (fun t => ∑ i : Fin (l a x).length, (∑ k, t k * M a k ⟨x, i⟩) • (l a x)[i.1]) fun t t' => ?_,
    ?_, fun a x t => ?_, fun a t mem => ?_⟩
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
  · show PTime _ fun q : Σ p : (Σ a, D a), P p.1 → F2 => ∑ i : Fin (l q.1.1 q.1.2).length,
      (∑ k, q.2 k * M q.1.1 k ⟨q.1.2, i⟩) • (l q.1.1 q.1.2)[i.1]
    ptime
  · rw [AddMonoidHom.mk'_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((span ⟨a, x⟩).le (Submodule.subset_span (List.getElem_mem _)))
  · refine ((solves a t (SetLike.le_def.1 (iSup_le fun x => ?_) mem)).trans (Fintype.sum_sigma _)).symm
    exact (span ⟨a, x⟩).ge.trans (Submodule.span_mono fun y (hy : y ∈ l a x) =>
      let ⟨i, hi, eq⟩ := List.getElem_of_mem hy
      ⟨⟨x, i, hi⟩, eq⟩)

/-! ## Splitting a polynomial -/

/-- Let the space `Sp x` consist of the polynomials whose monomials satisfy `ok x` and whose coefficients lie in `U x`.
Then a polynomial in the sum of the spaces `Sp x · ∏ (vars x)`, for x in a given set s, is split by a map that keeps
computed polynomials computed. -/
theorem exists_routing {Sp : ∀ a, D a → Submodule F2 (Poly (X a) (N a))} {vars : ∀ a, D a → List (N a)}
    {emb : ∀ a, D a → Poly (X a) (N a) →ₗ[F2] Poly (X a) (N a)} {ok : ∀ a, D a → (N a →₀ ℕ) → Prop}
    {U : ∀ a, D a → Keys.Sub (X a)}
    (spaces : ∀ a x f, f ∈ Sp a x ↔ ∀ m, f.coeff m ≠ 0 → ok a x m ∧ f.coeff m ∈ U a x)
    (maps : ∀ a x f, emb a x f = f * ((vars a x).map MvPolynomial.X).prod)
    (hZ : Unif.Listed e fun a => X a → F2) (hD : Unif.Listed e D) (hvars : PTime (ext e D) fun p => vars p.1 p.2)
    (hok : PDec (ext (ext e D) fun p => List (N p.1)) fun q => ok q.1.1 q.1.2 (exponents q.2))
    (hU : USpan (ext e D) fun p => U p.1 p.2) :
    ∃ r : ∀ a, Finset (D a) → Poly (X a) (N a) → D a → Poly (X a) (N a), (∀ a s f x, r a s f x ∈ Sp a x) ∧
      (∀ a s, ∀ f ∈ ⨆ x ∈ s, (Sp a x).map (emb a x), ∑ x ∈ s, emb a x (r a s f x) = f) ∧
      ∀ {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) {s : ∀ a, Finset (D (φ a))} {f : ∀ a, Poly (X (φ a)) (N (φ a))}
        {x : ∀ a, D (φ a)}, (PTree e' fun a => e (φ a)) → PTime e' s → UPoly e' f → PTime e' x →
        UPoly e' fun a => r (φ a) (s a) (f a) (x a) := by
  -- For every set E of spaces, a way to split a coefficient among them.
  obtain ⟨l, hl, span⟩ := hU
  obtain ⟨σ, hσ, mem, sum⟩ := exists_split (e := ext e fun a => Finset (D a)) (P := fun p => X p.1 → F2)
    (U := fun p x => if x ∈ p.2 then U p.1 x else ⊥) (hZ.pull _ ptree_ext) (hD.pull _ ptree_ext)
    ⟨fun q => if q.2 ∈ q.1.2 then l ⟨q.1.1, q.2⟩ else [],
      .ite (by ptime) (hl.pull _ (PTree.ext_map ptree_ext D)) .nil, fun q => by
        dsimp only
        split_ifs
        exacts [span ⟨q.1.1, q.2⟩, by simp]⟩
  -- The spaces in s that allow the monomial m.
  let E (a) (s : Finset (D a)) (m : N a →₀ ℕ) : Finset (D a) :=
    s.filter fun x => exponents (vars a x) ≤ m ∧ ok a x (m - exponents (vars a x))
  let piece (a s x) (m : N a →₀ ℕ) (t : Table (X a)) : Poly (X a) (N a) :=
    monomial (m - exponents (vars a x)) (σ ⟨a, E a s m⟩ x t)
  have zero (a s x m) : piece a s x m 0 = 0 := by simp only [piece, map_zero]
  have inside {a s m x t} (ne : σ ⟨a, E a s m⟩ x t ≠ 0) : x ∈ E a s m ∧ σ ⟨a, E a s m⟩ x t ∈ U a x := by
    have := mem ⟨a, E a s m⟩ x t
    dsimp only at this
    split_ifs at this with h
    exacts [⟨h, this⟩, (ne ((Submodule.mem_bot _).1 this)).elim]
  refine ⟨fun a s f x => (AddMonoidAlgebra.coeff f).sum (piece a s x), fun a s f x => ?_, fun a s f hf => ?_, ?_⟩
  · -- Each summand lies in its space.
    refine Submodule.sum_mem _ fun m _ => (spaces ..).2 fun m' ne => ?_
    simp only [piece, coeff_monomial] at ne ⊢
    split_ifs at ne ⊢ with same
    exacts [⟨same ▸ (Finset.mem_filter.1 (inside ne).1).2.2, (inside ne).2⟩, (ne rfl).elim]
  · -- The summands add up to f, because each coefficient of f lies in the sum of the spaces that allow its monomial.
    have splits (m) : f.coeff m ∈ ⨆ x, if x ∈ E a s m then U a x else ⊥ := by
      refine SetLike.le_def.1 (iSup₂_le fun x hx => ?_ :
        _ ≤ (⨆ x, if x ∈ E a s m then U a x else ⊥).comap ((lcoeff (Table (X a)) m).restrictScalars F2)) hf
      rintro _ ⟨g, hg, rfl⟩
      show (emb a x g).coeff m ∈ ⨆ x, if x ∈ E a s m then U a x else ⊥
      rw [maps, prod_map_X, coeff_mul_monomial', mul_one]
      by_cases le : exponents (vars a x) ≤ m
      · rw [ite_eq_left le]
        by_cases ne : g.coeff (m - exponents (vars a x)) = 0
        · exact ne ▸ zero_mem _
        obtain ⟨good, mem⟩ := (spaces ..).1 hg _ ne
        exact Submodule.mem_iSup_of_mem x (by rwa [ite_eq_left (Finset.mem_filter.2 ⟨hx, le, good⟩)])
      · rw [ite_eq_right le]
        exact zero_mem _
    show ∑ x ∈ s, emb a x (∑ m ∈ f.support, piece a s x m (f.coeff m)) = f
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans f.as_sum.symm
    conv_rhs => rw [← sum ⟨a, E a s m⟩ _ (splits m), map_sum]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun x _ out => ?_)
    · by_cases ne : σ ⟨a, E a s m⟩ x (f.coeff m) = 0
      · simp only [piece, ne, map_zero]
      · have le := (Finset.mem_filter.1 (inside ne).1).2.1
        rw [maps, prod_map_X, monomial_mul_monomial, mul_one]
        exact congrArg (monomial · _) (Finsupp.ext fun ν => Nat.sub_add_cancel (le ν))
    · rw [not_not.1 fun ne => out (Finset.mem_filter.1 (inside ne).1).1, map_zero]
  · -- The map is additive, so it can be applied to a list of terms one by one.
    rintro α' e' φ s f x hφ hs ⟨d, ts, hts, eq⟩ hx
    have hvars := hvars.pull _ (hφ.ext_map D)
    have hok := hok.pull _ ((hφ.ext_map D).ext_map fun p => List (N p.1))
    dsimp only at hvars hok
    have hE : PTime (ext e' fun a => Table (X (φ a)) × List (N (φ a))) fun p =>
        E (φ p.1) (s p.1) (exponents p.2.2) := by
      refine PTime.congr (f := fun p : Σ a, Table (X (φ a)) × List (N (φ a)) => (s p.1).filter fun x =>
        (∀ ν ∈ vars (φ p.1) x, ((vars (φ p.1) x).filter (· = ν)).length ≤ (p.2.2.filter (· = ν)).length) ∧
          ok (φ p.1) x (exponents (p.2.2.diff (vars (φ p.1) x)))) (by ptime [ptime_diff])
        fun p => Finset.filter_congr fun x _ => ?_
      have count (l : List (N (φ p.1))) (ν) : (l.filter (· = ν)).length = l.count ν := List.countP_eq_length_filter.symm
      simp only [exponents_diff, Finsupp.le_def, exponents_apply, count]
      exact and_congr_left' ⟨fun h ν _ => h ν, fun h ν =>
        (Classical.em _).elim (h ν) fun out => (List.count_eq_zero.2 out).trans_le (Nat.zero_le _)⟩
    refine (UPoly.listSum (f := fun a t => term (σ ⟨φ a, E (φ a) (s a) (exponents t.2)⟩ (x a) t.1,
      (t.2.diff (vars (φ a) (x a))).take d)) hts (.of_term (.pair
        (hσ.pull (fun p : Σ a, Table (X (φ a)) × List (N (φ a)) => ⟨⟨⟨φ p.1, _⟩, x p.1⟩, p.2.1⟩)
          ((((hφ.pull _ ptree_ext).node hE).node hx.weaken).node PTime.var.fst))
        (by ptime [ptime_diff])) fun _ => List.length_take_le ..)).congr fun a => ?_
    dsimp only
    let F : Poly (X (φ a)) (N (φ a)) →+ Poly (X (φ a)) (N (φ a)) :=
      .mk' (fun f => (AddMonoidAlgebra.coeff f).sum (piece (φ a) (s a) (x a)))
        fun _ _ => Finsupp.sum_add_index' (zero _ _ _) fun _ _ _ => by simp only [piece, map_add]
    change F _ = _
    rw [← (eq a).2, ← List.sum_map_hom, Function.comp_def]
    refine congrArg _ (List.map_congr_left fun t mem => ?_)
    rw [List.take_of_length_le ((List.diff_sublist ..).length_le.trans ((eq a).1 t mem)), term_eq, term_eq,
      exponents_diff]
    exact sum_monomial_eq (zero ..)

end NoAdvice.Shifts
