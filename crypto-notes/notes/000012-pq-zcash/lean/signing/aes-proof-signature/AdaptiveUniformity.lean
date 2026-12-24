import MessageUniformity
/-! Uniformity with adaptive coins, the bound on the rows with extra coefficients, and the verifier's check on V for the honest messages. -/
open Finset Polynomial
namespace AesProofSig
theorem Unif.comp {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y] {f : A → X} (hf : Unif f) (e : X ≃ Y) :
    Unif fun a => e (f a) := fun y => by
  rw [← Fintype.card_congr e, ← hf (e.symm y)]; simp only [Equiv.eq_symm_apply]
def regroup {s a b c d e f g : Type} : ((((((s × a) × b) × c) × d) × e) × f) × g ≃ (a × b × c × d × e × f × g) × s where
  toFun t := ((t.1.1.1.1.1.1.2, t.1.1.1.1.1.2, t.1.1.1.1.2, t.1.1.1.2, t.1.1.2, t.1.2, t.2), t.1.1.1.1.1.1.1)
  invFun t := (((((((t.2, t.1.1), t.1.2.1), t.1.2.2.1), t.1.2.2.2.1), t.1.2.2.2.2.1), t.1.2.2.2.2.2.1), t.1.2.2.2.2.2.2)

variable {S L P ι X Rw Y Dd I : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd] [DecidableEq Dd]
  [Fintype I] [DecidableEq I] {κ a m q n1 n2 η l : ℕ}

/-- mbar, eps, o, (c', column messages, top of V less one), rows at J, low V, R. -/
abbrev Sent (S L Rw Dd : Type) (κ a m q n1 n2 η l : ℕ) (j0 : Cube κ) :=
  ((Fin q → L) × (Fin m → L × L)) × (Cube a → L) × ((Fin n1 → L) × (Fin n2 → L)) ×
    (L × (Fin κ → L × L) × ({j // j ≠ j0} → L)) × (Rw ⊕ Dd → Fin l → S) × (Fin l → L) × (Fin η → Fin l ⊕ Cube κ → S)

namespace Lay
variable (z : Lay S L ι X Rw Y Dd (I → S) κ a m q n1 n2)
noncomputable def sent (k : Coins S L P X Rw Dd κ a m n1 n2 η l) (x : P → S) (N : Fin l → S[X]) (N' : Cube κ → S[X])
    (j0 : Cube κ) (T : Tape S L Rw Dd (I → S) κ a m q n1 n2 η l) : Sent S L Rw Dd κ a m q n1 n2 η l j0 :=
  (regroup (z.view k x N N' j0 T)).1
noncomputable def row (N : Fin l → S[X]) (N' : Cube κ → S[X]) (T : Tape S L Rw Dd (I → S) κ a m q n1 n2 η l) (r : Rw) : S[X] :=
  ∑ j, z.tbl T.1.1.1.1 r j • N' j + ∑ i, T.1.1.2 (.inl r) i • N i

/-- Coins are any function of what is sent (with eq(rho, j0) nonzero), and run is the
transcript that is honest for the coins it determines. Extra coefficient i (a spare) is entry jz of row sr i, at degree l,
whose other cells do not depend on the extra coefficients. (a) What is sent is uniform, whatever the wires are.
(b) Jointly with any value v of it, the rows sr i at a position outside J take any value c with probability at most
1/|Sent| times |S|^(-|I|). -/
theorem sim (x : P → S) (hx : Function.Injective x) (N : Fin l → S[X]) (hN : LinearIndependent S N)
    (hd : ∀ i, (N i).natDegree < l) (N' : Cube κ → S[X]) (j0 jz : Cube κ) (hz : (N' jz).degree = l)
    (sr : I → Rw) (hs : ∀ f i, z.tbl f (sr i) jz = f.1.1.1 i)
    (ho : ∀ s s' ζ a o i j, j ≠ jz → z.tbl (((s, ζ), a), o) (sr i) j = z.tbl (((s', ζ), a), o) (sr i) j)
    (coins : Sent S L Rw Dd κ a m q n1 n2 η l j0 → Coins S L P X Rw Dd κ a m n1 n2 η l)
    (h0 : ∀ v, eqv (coins v).ρ j0 ≠ 0) (run) (fix : ∀ T, z.sent (coins (run T)) x N N' j0 T = run T) :
    Unif run ∧ ∀ v p, (∀ i, (coins v).J i ≠ p) → ∀ c : I → S,
      pr (fun T => run T = v ∧ (fun i => (z.row N N' T (sr i)).eval (x p)) = c) ≤
        1 / Fintype.card (Sent S L Rw Dd κ a m q n1 n2 η l j0) / (Fintype.card S : ℚ) ^ Fintype.card I := by
  have U : ∀ v, Unif fun T => (z.sent (coins v) x N N' j0 T, T.1.1.1.1.1.1.1) := fun v =>
    (z.view_unif (coins v) x hx N hN hd N' j0 (h0 v)).comp regroup
  have : Nonempty (Tape S L Rw Dd (I → S) κ a m q n1 n2 η l) := ⟨(((((((0, 0), 0), 0), 0), 0), 0), 0)⟩
  constructor
  · refine Unif.adaptive (fun v => z.sent (coins v) x N N' j0) id run (fun v y => ?_) fix
    classical
    have : Nonempty (Sent S L Rw Dd κ a m q n1 n2 η l j0) := ⟨v⟩
    have le : ∀ y ∈ univ, pr (fun T => z.sent (coins v) x N N' j0 T = y) ≤
        1 / Fintype.card (Sent S L Rw Dd κ a m q n1 n2 η l j0) := fun y _ => by
      refine (pr_mono fun T e => ⟨_, mem_univ _, Prod.ext e rfl⟩).trans
        ((pr_union (univ : Finset (I → S)) _ fun s _ => (U v (y, s)).le).trans (le_of_eq ?_))
      have hc : (Fintype.card (I → S) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [card_univ, Fintype.card_prod (Sent S L Rw Dd κ a m q n1 n2 η l j0), Nat.cast_mul]; field_simp
    have hc : (Fintype.card (Sent S L Rw Dd κ a m q n1 n2 η l j0) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (sum_eq_sum_iff_of_le le).1 (by rw [pr_total, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hc]) y (mem_univ y)
  intro v p hp c
  have := cond_bound _ _ (fun T i => (z.row N N' T (sr i)).eval (x p)) (U v) (fun T T' e1 e2 => ?_) v c
  · rw [Fintype.card_fun, Nat.cast_pow] at this
    exact (pr_mono fun T h => ⟨by rw [← h.1]; exact fix T, h.2⟩).trans this
  have a1 : z.mbar (coins v) (z.sy T.1.1.1) = z.mbar (coins v) (z.sy T'.1.1.1) := congrArg (·.1) e1
  have a2 : z.eps (coins v) (z.sy T.1.1.1) = z.eps (coins v) (z.sy T'.1.1.1) := congrArg (·.2.1) e1
  have a3 : z.o (coins v) (z.sy T.1.1.1) = z.o (coins v) (z.sy T'.1.1.1) := congrArg (·.2.2.1) e1
  have a5 : ∀ r i, (z.row N N' T r).eval (x ((coins v).J i)) = (z.row N N' T' r).eval (x ((coins v).J i)) :=
    fun r i => congrArg (·.2.2.2.2.1 (.inl r) i) e1
  rw [o_eq _ _ _ T.1.1.1, o_eq _ _ T'.1.1.1 T.1.1.1, a2, add_right_inj] at a3
  rw [mbar_eq _ _ _ T.1.1.1, mbar_eq _ _ T'.1.1.1 T.1.1.1, add_right_inj] at a1
  rw [eps_eq _ _ _ T.1.1.1, eps_eq _ _ T'.1.1.1 T.1.1.1, add_right_inj] at a2
  obtain ⟨⟨⟨⟨⟨⟨⟨s, ζ⟩, b⟩, o⟩, pm⟩, u⟩, M⟩, Λ⟩ := T
  obtain ⟨⟨⟨⟨⟨⟨⟨s', ζ'⟩, b'⟩, o'⟩, pm'⟩, u'⟩, M'⟩, Λ'⟩ := T'
  simp only at a1 a2 a3
  subst a1 a2 a3
  funext i
  have d : z.row N N' (((((((s, ζ), b), o), pm), u), M), Λ) (sr i) - z.row N N' (((((((s', ζ), b), o), pm'), u'), M'), Λ') (sr i) =
      (s i - s' i) • N' jz + ∑ j, (u (.inl (sr i)) j - u' (.inl (sr i)) j) • N j := by
    simp only [row]
    rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib,
      sum_eq_single jz (fun j _ hj => by rw [ho s s' ζ b o i j hj, sub_self]) (by simp), hs, hs]
    simp only [sub_smul]
  have e := extra_symbol_fixed x hx (coins v).J p hp _ _ (by
    rw [d]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (natDegree_eq_of_degree_eq_some hz).le)
      (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (hd j).le))) (a5 (sr i)) (congrFun e2 i)
  rw [e, sub_self] at d
  have := congrArg (coeff · l) d
  simp only [coeff_zero, coeff_add, coeff_smul, finsetSum_coeff, coeff_eq_zero_of_natDegree_lt (hd _), smul_eq_mul,
    mul_zero, sum_const_zero, add_zero] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right (coeff_ne_zero_of_eq_degree hz))
end Lay

/-- The verifier's running value through descent rounds. -/
def dY : (n : ℕ) → (L ≃+* L) → (δ o : Fin n → L) → L → L
  | 0, _, _, _, y => y
  | n + 1, ψ, δ, o, y => dY n (ψ ^ 2) (Fin.tail δ) (Fin.tail o) (y - ψ (o 0) + δ 0 * o 0)
lemma dY_ok {U : Type} [Fintype U] (v : U → L) (r) : ∀ (n : ℕ) (ψ : L ≃+* L) δ c,
    dY n ψ δ (dM v r n ψ δ c) (lin v ψ (r + n) c) = lin v (ψ ^ 2 ^ n) r (dC n ψ δ c)
  | 0, _, _, _ => by simp [dY, dC]
  | n + 1, ψ, δ, c => by
    rw [dY, dM, dC, pow_succ' 2 n, pow_mul, ← dY_ok v r n, Fin.tail_cons, Fin.cons_zero, lin_add, lin_smul,
      ← add_assoc, lin_split]
    congr 1; ring
lemma zc_ok (e : Cube a → L) : ∀ (m : ℕ) (τ c : Fin m → L) (A B C : Cube a → Cube m → L),
    ∑ t, e t * ∑ b, eqv τ b * (A t b * B t b - C t b) +
      ∑ i, ((c i - τ i) * (zcM e m τ c A B C i).1 + (c i ^ 2 - τ i) * (zcM e m τ c A B C i).2) =
    ∑ t, e t * (mle c (A t) * mle c (B t) - mle c (C t))
  | 0, _, _, _, _, _ => by simp only [mle, sum_cube0, eqv0, one_mul, Finset.univ_eq_empty, sum_empty, add_zero]
  | m + 1, τ, c, A, B, C => by
    simp only [mle_tail c]
    rw [← zc_ok e m (Fin.tail τ), Fin.sum_univ_succ, ← add_assoc]
    congr 1
    simp only [zcM, Fin.cons_zero, sum_cube, eqv_f, eqv_t, fold, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => sum_congr rfl fun b _ => by ring

namespace Lay
variable {Sp : Type} (z : Lay S L ι X Rw Y Dd Sp κ a m q n1 n2) (k : Coins S L P X Rw Dd κ a m n1 n2 η l)
/-- The claim value Y_0 that the verifier computes from the messages alone. -/
noncomputable def Y0 (mb : (Fin q → L) × (Fin m → L × L)) (ε : Cube a → L) (o : (Fin n1 → L) × (Fin n2 → L)) (c' : L) : L :=
  dY n2 (z.φ ^ 2 ^ n1) k.δ2 o.2 (dY n1 z.φ k.δ1 o.1 (c' + k.χ * ((Lagrange.nodal univ z.hp).eval k.r * ∑ i, mb.1 i * k.r ^ i.1 +
      ∑ i, ((k.c i - k.τ1 i) * (mb.2 i).1 + (k.c i ^ 2 - k.τ1 i) * (mb.2 i).2)) - (z.f0 k ε).2) +
    (∑ t, k.θ t * (ε t - (z.G k t).2) + ∑ x, k.θ' x * -(z.Lin x).2))

/-- If the symbols v satisfy the relation, the honest messages meet the verifier's check, so the omitted
coefficient of V is the one that the verifier derives from what is sent. -/
theorem star (inj : Function.Injective z.hp) (hq : Fintype.card ι = q + 1) (v : Rows Rw Y Dd × Cube κ → L)
    (gates : ∀ t b h, z.ew v (z.A t b h) * z.ev v (z.B t b h) = z.ev v (z.C t b h)) (lins : ∀ x, z.ew v (z.Lin x) = 0) :
    last κ k.ρ (z.Y0 k (z.mbar k v) (z.eps k v) (z.o k v) (z.c' k v)) (tr κ k.ρ (z.g k (z.eps k v)) fun w j => v (w, j)) =
      ∑ w, mle k.ρ (z.g k (z.eps k v) w) * mle k.ρ fun j => v (w, j) := by
  rw [← last_tr]
  congr 1
  set Φ := Phi z.hp (eqv k.τ2) k.τ1 (fun t b h => z.ew v (z.A t b h)) (fun t b h => z.ev v (z.B t b h))
    (fun t b h => z.ev v (z.C t b h)) with hΦ
  have at' : ∀ f : ι → L, (Lagrange.interpolate univ z.hp f).eval k.r = atr z.hp k.r f := fun f =>
    (ev_atr z.hp LinearMap.id k.r f).symm
  have dI : ∀ f : ι → L, (Lagrange.interpolate univ z.hp f).natDegree ≤ q := fun f => by
    have := Lagrange.degree_interpolate_le (s := univ) f inj.injOn
    rw [card_univ, hq] at this
    exact natDegree_le_of_degree_le (by simpa using this)
  have d : Φ.natDegree ≤ 2 * q := by
    refine natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ((dI _).trans (by omega)))
    rw [two_mul]; exact add_le_add (dI _) (dI _)
  obtain ⟨Q, hQ⟩ : Lagrange.nodal univ z.hp ∣ Φ := by
    rw [Lagrange.nodal_eq]
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun h => dvd_iff_isRoot.2 ?_
    simp only [IsRoot.def, hΦ, Phi, eval_finsetSum, eval_mul, eval_C, eval_sub,
      Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ h), gates, sub_self, mul_zero, sum_const_zero]
  have hq0 : ∀ i, z.q0 k v i = Q.coeff i := fun i => by
    rw [q0, ← hΦ, hQ, mul_divByMonic_cancel_left _ Lagrange.nodal_monic]
  have hQe : Q.eval k.r = ∑ i : Fin q, Q.coeff i * k.r ^ i.1 := by
    by_cases h : Q = 0
    · simp [h]
    rw [hQ, natDegree_mul Lagrange.nodal_ne_zero h, Lagrange.natDegree_nodal, card_univ, hq] at d
    rw [eval_eq_sum_range' (n := q) (by omega), Finset.sum_range]
  have h1 := congrArg (eval k.r) hQ
  rw [eval_mul, hQe] at h1
  simp only [hΦ, Phi, eval_finsetSum, eval_mul, eval_C, eval_sub, at'] at h1
  have h2 := zc_ok (eqv k.τ2) m k.τ1 k.c (fun t b => atr z.hp k.r fun h => z.ew v (z.A t b h))
    (fun t b => atr z.hp k.r fun h => z.ev v (z.B t b h)) fun t b => atr z.hp k.r fun h => z.ev v (z.C t b h)
  have fdv : ∀ (f : Form L (Rows Rw Y Dd × Cube κ) →ₗ[L] L) A,
      mle k.c (fun b => atr z.hp k.r fun h => f (A b h)) = f (z.fd k A) := fun f A => by simp [mle, fd, atr]
  simp only [fdv] at h2
  rw [h1] at h2
  let pl : (Rw → Cube κ → L) →ₗ[L] L := (z.ev v).comp ((LinearMap.inl L _ L).comp (pad0.comp ex0))
  have h3 : z.ev v (pad (z.kpw k)) = (Lagrange.nodal univ z.hp).eval k.r * ∑ i, k.r ^ i.1 * z.ev v (pad (z.kq i)) +
      ∑ i, ((k.c i - k.τ1 i) * z.ev v (pad (z.kz i).1) + (k.c i ^ 2 - k.τ1 i) * z.ev v (pad (z.kz i).2)) := by
    show pl _ = _ * ∑ i, _ * pl _ + ∑ i, (_ * pl _ + _ * pl _)
    simp only [kpw, map_add, map_smul, map_sum, smul_eq_mul]
  have h4 : z.ev v (z.f0 k (z.eps k v)) = _ := os_id (z.ev v) (z.ew v) (eqv k.τ2) (fun t => pad (z.ka t)) z.Pi
    (fun t => z.fd k (z.A t)) (fun t => z.fd k (z.B t)) (fun t => z.fd k (z.C t)) (pad (z.kpw k)) k.χ
  rw [← h2, h3] at h4
  have h5 : lin v z.φ (n2 + n1) (z.f0 k (z.eps k v)).1 = z.ev v (z.f0 k (z.eps k v)) - (z.f0 k (z.eps k v)).2 :=
    eq_sub_iff_add_eq.2 rfl
  have h6 : ∀ f, lin v (z.φ ^ 2 ^ n1) n2 f.1 = z.ew v f - f.2 := fun f => eq_sub_iff_add_eq.2 rfl
  have h7 := dY_ok v 0 n2 (z.φ ^ 2 ^ n1) k.δ2 (z.f1 k (z.eps k v))
  classical
  refine Eq.trans ?_ (h7.trans (by simp [lin, ip, g, Fintype.sum_prod_type]))
  rw [Y0, o, zero_add]
  congr 1
  rw [f1, lin_add, lin_add, lin_sum, lin_sum, ← dY_ok, h5, h4]
  simp only [h6, lins, zero_sub]
  congr 3
  simp only [c', mbar, hq0, z0, Prod.fst_add, Prod.snd_add, add_mul, mul_add, sum_add_distrib, mul_comm (k.r ^ _)]
  ring
end Lay
end AesProofSig
#print axioms AesProofSig.Lay.sim
#print axioms AesProofSig.Lay.star
