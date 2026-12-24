import Support.PinInduction
/-! Planes. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
section
variable {F ι R K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K] [Algebra F K]
def satu (P : Submodule F[X] (PG F R)) : Submodule F (PG F R) where
  carrier := {c | ∃ f : F[X], f ≠ 0 ∧ f • c ∈ P}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f * g, mul_ne_zero a c, by
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact P.smul_mem _ b) (by rw [mul_smul]; exact P.smul_mem _ d)⟩
  smul_mem' := fun s _ ⟨f, a, b⟩ => ⟨f, a, by rw [smul_comm]; exact P.smul_of_tower_mem s b⟩

noncomputable def det3 (a b c : PG F R) (i k : R) : F[X] :=
  c.1 * (a.2 i * b.2 k - a.2 k * b.2 i) - c.2 k * cross a b i + c.2 i * cross a b k
noncomputable def evx (F R : Type) [Field F] [Algebra F K] (ξ : K) : PG F R →ₗ[F] K × (R → K) where
  toFun π := (aeval ξ π.1, fun i => aeval ξ (π.2 i))
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp
lemma evx_smul (ξ : K) (f : F[X]) (a : PG F R) : evx F R ξ (f • a) = aeval ξ f • evx F R ξ a := by
  ext <;> simp [evx]
/-- vectors of shifted degree < j -/
def Lw (κ j : ℕ) : Submodule F (PG F R) where
  carrier := {a | (∀ n, j ≤ n + κ → a.1.coeff n = 0) ∧ ∀ i n, j ≤ n → (a.2 i).coeff n = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => ⟨fun n h => by simp [ha.1 n h, hb.1 n h], fun i n h => by simp [ha.2 i n h, hb.2 i n h]⟩
  smul_mem' := fun c a ha => ⟨fun n h => by simp [ha.1 n h], fun i n h => by simp [ha.2 i n h]⟩

/-- reduced basis of a plane of degree ω -/
structure PB (κ ω : ℕ) (e1 e2 : PG F R) (N1 N2 : ℕ) : Prop where
  sum : N1 + N2 = ω + κ
  m1 : e1 ∈ Lw κ (N1 + 1)
  m2 : e2 ∈ Lw κ (N2 + 1)
  pd : ∀ (c1 c2 : F[X]) j, c1 • e1 + c2 • e2 ∈ Lw κ j →
    (∀ n, j ≤ n + N1 → c1.coeff n = 0) ∧ ∀ n, j ≤ n + N2 → c2.coeff n = 0
  sat : satu (Submodule.span F[X] {e1, e2}) ≤ (Submodule.span F[X] {e1, e2}).restrictScalars F
  p : e1.1 ≠ 0 ∨ e2.1 ≠ 0
def IsPl (κ ω : ℕ) (P : Submodule F[X] (PG F R)) : Prop :=
  ∃ e1 e2 N1 N2, PB κ ω e1 e2 N1 N2 ∧ P = Submodule.span F[X] {e1, e2}
/-- the point s lies on P -/
def OnP (x : ι → F) (v : ι → R → F) (P : Submodule F[X] (PG F R)) (s : ι) : Prop :=
  ∃ a ∈ P, a.1.eval (x s) = 1 ∧ ∀ i, (a.2 i).eval (x s) = v s i

variable [Fintype K]
lemma evx_zero {ξ : K} {a : PG F R} (h : evx F R ξ a = 0) : ∃ u, minpoly F ξ • u = a := by
  obtain ⟨p, hp⟩ := minpoly.dvd F ξ (p := a.1) (congrArg Prod.fst h)
  choose g hg using fun i => minpoly.dvd F ξ (p := a.2 i) (congrFun (congrArg Prod.snd h) i)
  exact ⟨(p, g), Prod.ext hp.symm (funext fun i => (hg i).symm)⟩

end
end SampledLists
open Polynomial Finset Module Submodule
namespace SampledLists
open PinProtocolCounts
variable {F ι R : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {κ ω j N N1 N2 : ℕ} {a e1 e2 π π' : PG F R} {P P' : Submodule F[X] (PG F R)} {x : ι → F} {v : ι → R → F}

noncomputable def emb (κ : ℕ) (a : PG F R) : Option R → F[X] := fun o => o.elim (X ^ κ * a.1) a.2
lemma emb_smul (f : F[X]) (o) : emb κ (f • a) o = f * emb κ a o := by cases o <;> simp [emb, mul_left_comm]
lemma xp_iff {f : F[X]} : (∀ n, j ≤ n → (X ^ N * f).coeff n = 0) ↔ ∀ n, j ≤ n + N → f.coeff n = 0 :=
  ⟨fun h n e => by simpa using h _ e, fun h n e => by
    rw [coeff_X_pow_mul']; split_ifs with c; exacts [h _ (by omega), rfl]⟩
lemma mem_Lw : a ∈ Lw κ j ↔ ∀ o n, j ≤ n → (emb κ a o).coeff n = 0 :=
  (and_congr_left' xp_iff.symm).trans (Option.forall (p := fun o => ∀ n, j ≤ n → (emb κ a o).coeff n = 0)).symm
noncomputable def ld (κ j : ℕ) : PG F R →ₗ[F] Option R → F where
  toFun a o := (emb κ a o).coeff j
  map_add' a b := by funext o; cases o <;> simp [emb, mul_add]
  map_smul' c a := by funext o; cases o <;> simp [emb]
lemma Lw_mono {i} (h : i ≤ j) : (Lw κ i : Submodule F (PG F R)) ≤ Lw κ j := fun _ a =>
  ⟨fun n e => a.1 n (by omega), fun r n e => a.2 r n (by omega)⟩
lemma ld_zero (h : a ∈ Lw κ (j + 1)) (e : ld κ j a = 0) : a ∈ Lw κ j := mem_Lw.2 fun o n c =>
  c.eq_or_lt.elim (fun z => z ▸ congrFun e o) (mem_Lw.1 h o n)
lemma ld_of (h : a ∈ Lw κ j) {n} (e : j ≤ n) : ld κ n a = 0 := funext fun o => mem_Lw.1 h o n e
lemma Lw_zero (h : a ∈ Lw κ 0) : a = 0 :=
  Prod.ext (Polynomial.ext fun n => h.1 n (Nat.zero_le _)) (funext fun i => Polynomial.ext fun n => h.2 i n n.zero_le)
lemma Lw_nrm (a : PG F R) : a ∈ Lw κ (κ + nrm κ a + 1) :=
  have := nrm_le.1 (le_refl (nrm κ a))
  ⟨fun n e => coeff_eq_zero_of_natDegree_lt (by omega),
    fun i n e => coeff_eq_zero_of_natDegree_lt (by have := this.2 i; omega)⟩
lemma deg_lt {f : F[X]} (f0 : f ≠ 0) (h : ∀ n, j ≤ n + N → f.coeff n = 0) : f.natDegree + N < j :=
  lt_of_not_ge fun e => f0 (leadingCoeff_eq_zero.1 (h _ e))
lemma emb_deg (h : a ∈ Lw κ (N + 1)) (o) : (emb κ a o).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.2 (mem_Lw.1 h o)
lemma Lw_smul (h : a ∈ Lw κ (N + 1)) {f : F[X]} (hf : ∀ n, j ≤ n + N → f.coeff n = 0) : f • a ∈ Lw κ j := by
  by_cases f0 : f = 0
  · simp [f0]
  refine mem_Lw.2 fun o n e => ?_
  have := deg_lt f0 hf; have := emb_deg h o
  rw [emb_smul]; exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
lemma ld_smul (h : a ∈ Lw κ (N + 1)) {f : F[X]} (hf : ∀ n, j + 1 ≤ n + N → f.coeff n = 0) :
    ld κ j (f • a) = (X ^ N * f).coeff j • ld κ N a := by
  by_cases f0 : f = 0
  · simp [f0]
  have := deg_lt f0 hf
  obtain ⟨k, rfl⟩ : ∃ k, j = k + N := ⟨j - N, by omega⟩
  funext o
  show (emb κ (f • a) o).coeff _ = _
  rw [emb_smul, coeff_X_pow_mul]
  exact coeff_mul_add_eq_of_natDegree_le (by omega) (emb_deg h o)
lemma xp_c {s : F} (h : N ≤ j ∨ s = 0) : (∀ n, j + 1 ≤ n + N → (C s * X ^ (j - N)).coeff n = 0) ∧
    (X ^ N * (C s * X ^ (j - N))).coeff j = s := by
  rcases h with h | rfl
  · exact ⟨fun n e => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)],
      by rw [coeff_X_pow_mul', ite_eq_left h]; simp⟩
  · simp

lemma pd_of (m1 : e1 ∈ Lw κ (N1 + 1)) (m2 : e2 ∈ Lw κ (N2 + 1))
    (h : ∀ s t : F, s • ld κ N1 e1 + t • ld κ N2 e2 = 0 → s = 0 ∧ t = 0) (c1 c2 : F[X]) (j)
    (e : c1 • e1 + c2 • e2 ∈ Lw κ j) :
    (∀ n, j ≤ n + N1 → c1.coeff n = 0) ∧ ∀ n, j ≤ n + N2 → c2.coeff n = 0 := by
  rw [← xp_iff, ← xp_iff]
  obtain ⟨M, hM⟩ : ∃ M, M = max (X ^ N1 * c1).natDegree (X ^ N2 * c2).natDegree := ⟨_, rfl⟩
  by_cases c : j ≤ M
  swap
  · exact ⟨fun n _ => coeff_eq_zero_of_natDegree_lt (by omega), fun n _ => coeff_eq_zero_of_natDegree_lt (by omega)⟩
  have := ld_of e c
  rw [map_add, ld_smul m1 (xp_iff.1 fun n _ => coeff_eq_zero_of_natDegree_lt (by omega)),
    ld_smul m2 (xp_iff.1 fun n _ => coeff_eq_zero_of_natDegree_lt (by omega))] at this
  obtain ⟨s, t⟩ := h _ _ this
  generalize X ^ N1 * c1 = u at *
  generalize X ^ N2 * c2 = w at *
  have a : M = u.natDegree → u = 0 := fun z => leadingCoeff_eq_zero.1 (by rwa [z] at s)
  have b : M = w.natDegree → w = 0 := fun z => leadingCoeff_eq_zero.1 (by rwa [z] at t)
  rcases le_total u.natDegree w.natDegree with k | k
  · obtain rfl := b (by omega)
    obtain rfl := a (by simp at hM; omega)
    simp
  · obtain rfl := a (by omega)
    obtain rfl := b (by simp at hM; omega)
    simp

def satX (P : Submodule F[X] (PG F R)) : Submodule F[X] (PG F R) where
  carrier := satu P
  zero_mem' := (satu P).zero_mem
  add_mem' := (satu P).add_mem
  smul_mem' := fun s _ ⟨f, a, b⟩ => ⟨f, a, by rw [smul_comm]; exact P.smul_mem s b⟩
lemma le_satX : P ≤ satX P := fun _ h => ⟨1, one_ne_zero, by simpa⟩
lemma satX_le (h : P ≤ satX P') : satX P ≤ satX P' := fun _ ⟨f, a, b⟩ =>
  let ⟨g, c, d⟩ := h b; ⟨g * f, mul_ne_zero c a, by rwa [mul_smul]⟩
lemma sp1 : e1 ∈ span F[X] {e1, e2} := subset_span (by simp)
lemma sp2 : e2 ∈ span F[X] {e1, e2} := subset_span (by simp)
lemma pair_le (h1 : e1 ∈ P) (h2 : e2 ∈ P) : span F[X] {e1, e2} ≤ P :=
  span_le.2 (by rintro _ (rfl | rfl) <;> assumption)
/-- two independent vectors of a saturated pair give it back -/
lemma sat_swap (ind : ∀ c1 c2 : F[X], c1 • e1 + c2 • e2 = 0 → c1 = 0 ∧ c2 = 0)
    (h1 : e1 ∈ satX (span F[X] {π, π'})) (h2 : e2 ∈ satX (span F[X] {π, π'})) :
    span F[X] {π, π'} ≤ satX (span F[X] {e1, e2}) := by
  obtain ⟨f1, z1, h1⟩ := h1
  obtain ⟨f2, z2, h2⟩ := h2
  obtain ⟨a, b, h1⟩ := mem_span_pair.1 h1
  obtain ⟨c, d, h2⟩ := mem_span_pair.1 h2
  have k1 : (d * f1) • e1 + (-b * f2) • e2 = (a * d - b * c) • π := by
    rw [mul_smul, mul_smul, ← h1, ← h2]; module
  have k2 : (-c * f1) • e1 + (a * f2) • e2 = (a * d - b * c) • π' := by
    rw [mul_smul, mul_smul, ← h1, ← h2]; module
  have d0 : a * d - b * c ≠ 0 := fun z => by
    rw [z, zero_smul] at k1 k2
    have p := (mul_eq_zero.1 (ind _ _ k1).2).resolve_right z2
    have q := (mul_eq_zero.1 (ind _ _ k2).2).resolve_right z2
    exact z1 (ind f1 0 (by rw [← h1, q, neg_eq_zero.1 p]; simp)).1
  exact pair_le ⟨_, d0, mem_span_pair.2 ⟨_, _, k1⟩⟩ ⟨_, d0, mem_span_pair.2 ⟨_, _, k2⟩⟩
lemma ind_of (pd : ∀ (c1 c2 : F[X]) j, c1 • e1 + c2 • e2 ∈ Lw κ j →
    (∀ n, j ≤ n + N1 → c1.coeff n = 0) ∧ ∀ n, j ≤ n + N2 → c2.coeff n = 0) (c1 c2 : F[X])
    (h : c1 • e1 + c2 • e2 = 0) : c1 = 0 ∧ c2 = 0 :=
  (pd c1 c2 0 (h ▸ zero_mem _)).imp (fun a => Polynomial.ext fun n => a n (Nat.zero_le _))
    fun a => Polynomial.ext fun n => a n (Nat.zero_le _)

theorem pl_ex (p0 : π.1 ≠ 0) (cr : cross π π' ≠ 0) : ∃ ω P, IsPl κ ω P ∧ π ∈ P ∧ π' ∈ P ∧
    ∀ a ∈ P, a ∈ satu (span F[X] {π, π'}) := by
  classical
  set S := satX (span F[X] {π, π'})
  have mn : ∀ Q : PG F R → Prop, (∃ a, Q a) → ∃ e N, Q e ∧ e ∈ Lw κ (N + 1) ∧
      ∀ a j, Q a → a ∈ Lw κ (j + 1) → N ≤ j := fun Q ⟨a, h⟩ =>
    have ex : ∃ N, ∃ e, Q e ∧ e ∈ Lw κ (N + 1) := ⟨_, a, h, Lw_nrm a⟩
    let ⟨e, b, c⟩ := Nat.find_spec ex
    ⟨e, _, b, c, fun a _ p q => Nat.find_min' ex ⟨a, p, q⟩⟩
  obtain ⟨e1, N1, ⟨s1, z1⟩, m1, l1⟩ := mn (fun a => a ∈ S ∧ a ≠ 0) ⟨π, le_satX sp1, fun e => p0 (by simp [e])⟩
  obtain ⟨e2, N2, ⟨s2, z2⟩, m2, l2⟩ := mn (fun a => a ∈ S ∧ a ∉ satX (span F[X] {e1})) (by
    by_contra! n
    obtain ⟨f, f0, h⟩ := n π (le_satX sp1)
    obtain ⟨g, g0, h'⟩ := n π' (le_satX sp2)
    obtain ⟨c, h⟩ := mem_span_singleton.1 h
    obtain ⟨d, h'⟩ := mem_span_singleton.1 h'
    refine cr (funext fun i => mul_left_cancel₀ (mul_ne_zero f0 g0) ?_)
    have a1 : c * e1.1 = f * π.1 := congrArg Prod.fst h
    have a2 : c * e1.2 i = f * π.2 i := congrFun (congrArg Prod.snd h) i
    have a3 : d * e1.1 = g * π'.1 := congrArg Prod.fst h'
    have a4 : d * e1.2 i = g * π'.2 i := congrFun (congrArg Prod.snd h') i
    simp only [cross, Pi.zero_apply]
    linear_combination (g * π'.2 i) * a1 - (g * π'.1) * a2 - (c * e1.2 i) * a3 + (c * e1.1) * a4)
  have o : N1 ≤ N2 := l1 _ _ ⟨s2, fun e => z2 (e ▸ zero_mem _)⟩ m2
  have low : ∀ {Q : PG F R → Prop} {N a}, (∀ a j, Q a → a ∈ Lw κ (j + 1) → N ≤ j) → Q a → a ∈ Lw κ N → a = 0 := by
    intro Q N a l p q
    rcases N with _ | N
    · exact Lw_zero q
    · exact absurd (l a N p q) (by omega)
  have pd := pd_of m1 m2 fun s t e => by
    have t0 : t = 0 := by
      by_contra t0
      have u := xp_c (s := s) (.inl o)
      have w := xp_c (s := t) (.inl (le_refl N2))
      have n : (C s * X ^ (N2 - N1)) • e1 + (C t * X ^ (N2 - N2)) • e2 ∉ satX (span F[X] {e1}) := fun k =>
        z2 (satX_le le_rfl ⟨C t * X ^ (N2 - N2), by simpa, (Submodule.add_mem_iff_right _
          (smul_mem _ _ (le_satX (mem_span_singleton_self _)))).1 k⟩)
      exact n (low l2 ⟨add_mem (S.smul_mem _ s1) (S.smul_mem _ s2), n⟩ (ld_zero (add_mem (Lw_smul m1 u.1)
        (Lw_smul m2 w.1)) (by rw [map_add, ld_smul m1 u.1, ld_smul m2 w.1, u.2, w.2, e])) ▸ zero_mem _)
    rw [t0, zero_smul, add_zero, smul_eq_zero] at e
    exact ⟨e.resolve_right fun z => z1 (low l1 ⟨s1, z1⟩ (ld_zero m1 z)), t0⟩
  have sat : ∀ j, ∀ a ∈ satX (span F[X] {e1, e2}), a ∈ Lw κ j → a ∈ span F[X] {e1, e2} := by
    intro j
    induction j with
    | zero => exact fun a _ h => Lw_zero h ▸ zero_mem _
    | succ j ih =>
      intro a ha h
      by_cases a0 : a = 0
      · exact a0 ▸ zero_mem _
      have aS : a ∈ S := satX_le (pair_le s1 s2) ha
      obtain ⟨f, f0, k⟩ := id ha
      obtain ⟨c1, c2, k⟩ := mem_span_pair.1 k
      have hf : ∀ n, f.natDegree + j + 1 ≤ n + j → f.coeff n = 0 := fun n e =>
        coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨b1, b2⟩ := pd c1 c2 _ (k ▸ Lw_smul h hf)
      have e := congrArg (ld κ (f.natDegree + j)) k
      rw [map_add, ld_smul m1 b1, ld_smul m2 b2, ld_smul h hf, coeff_X_pow_mul] at e
      have u := xp_c (s := (X ^ N1 * c1).coeff (f.natDegree + j)) (.inl (l1 _ _ ⟨aS, a0⟩ h))
      have w := xp_c (s := (X ^ N2 * c2).coeff (f.natDegree + j)) (N := N2) (j := j) (by
        by_cases z : c2 = 0
        · simp [z]
        refine .inl (l2 _ _ ⟨aS, fun n => z2 (satX_le le_rfl ⟨c2, z, ?_⟩)⟩ h)
        exact (Submodule.add_mem_iff_right _ (smul_mem _ c1 (le_satX (mem_span_singleton_self _)))).1 (k ▸ smul_mem _ f n))
      have m := add_mem (smul_mem _ (C ((X ^ N1 * c1).coeff (f.natDegree + j)) * X ^ (j - N1)) sp1)
        (smul_mem (span F[X] {e1, e2}) (C ((X ^ N2 * c2).coeff (f.natDegree + j)) * X ^ (j - N2)) sp2)
      have := ih _ (sub_mem (smul_of_tower_mem _ (f.coeff f.natDegree) ha) (le_satX m))
        (ld_zero (sub_mem (smul_mem _ _ h) (add_mem (Lw_smul m1 u.1) (Lw_smul m2 w.1))) (by
          rw [map_sub, map_add, ld_smul m1 u.1, ld_smul m2 w.1, u.2, w.2, map_smul, e, sub_self]))
      have := smul_of_tower_mem _ (f.coeff f.natDegree)⁻¹ (add_mem this m)
      rwa [sub_add_cancel, inv_smul_smul₀ (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.2 f0)] at this
  have sw := fun a h => sat _ a (sat_swap (ind_of pd) s1 s2 h) (Lw_nrm a)
  have p : e1.1 ≠ 0 ∨ e2.1 ≠ 0 := by
    obtain ⟨c, d, h⟩ := mem_span_pair.1 (sw π sp1)
    by_contra! n
    exact p0 (by rw [← h]; simp [n])
  have : κ ≤ N1 + N2 := p.elim (fun h => by have := deg_lt h m1.1; omega) fun h => by have := deg_lt h m2.1; omega
  exact ⟨N1 + N2 - κ, _, ⟨e1, e2, N1, N2, ⟨by omega, m1, m2, pd, fun a h => sat _ a h (Lw_nrm a), p⟩, rfl⟩,
    sw π sp1, sw π' sp2, pair_le s1 s2⟩

lemma PB.symm (B : PB κ ω e1 e2 N1 N2) : PB κ ω e2 e1 N2 N1 :=
  ⟨by have := B.sum; omega, B.m2, B.m1, fun c1 c2 j h => (B.pd c2 c1 j (by rwa [add_comm])).symm,
    by rw [Set.pair_comm]; exact B.sat, B.p.symm⟩
lemma PB.dvd (B : PB κ ω e1 e2 N1 N2) {M c1 c2 : F[X]} (M0 : M ≠ 0) (h : M • a = c1 • e1 + c2 • e2) :
    M ∣ c1 ∧ M ∣ c2 := by
  obtain ⟨d1, d2, rfl⟩ := mem_span_pair.1 (B.sat ⟨M, M0, mem_span_pair.2 ⟨_, _, h.symm⟩⟩)
  have := ind_of B.pd (c1 - M * d1) (c2 - M * d2) (by rw [← sub_eq_zero.2 h.symm]; module)
  exact ⟨⟨_, sub_eq_zero.1 this.1⟩, _, sub_eq_zero.1 this.2⟩
/-- the basis is independent at every generator ξ of K -/
theorem PB.ev {K : Type} [Field K] [Algebra F K] [Fintype K] (B : PB κ ω e1 e2 N1 N2) {ξ : K} (c1 c2 : F[X])
    (h : evx F R ξ (c1 • e1 + c2 • e2) = 0) : aeval ξ c1 = 0 ∧ aeval ξ c2 = 0 := by
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨u, e⟩ := evx_zero h
  obtain ⟨⟨d1, rfl⟩, d2, rfl⟩ := B.dvd (minpoly.ne_zero (.of_finite F ξ)) e
  simp
lemma fit_p (r : Red π) {s} (h : s ∈ Ag x v π) : π.1.eval (x s) ≠ 0 := fun z => by
  obtain ⟨-, a, b, e⟩ := r
  have := congrArg (eval (x s)) e
  simp [eval_finsetSum, ← mem_Ag.1 h, z] at this
lemma card_le_deg {S : Finset ι} (hS : Tr x S) {f : F[X]} (f0 : f ≠ 0) (h : ∀ s ∈ S, f.eval (x s) = 0) :
    S.card ≤ f.natDegree := (Z_deg (x := x)).ge.trans (natDegree_le_of_dvd (Z_dvd hS h) f0)

theorem common_points_le (H : IsPl κ ω P) (h : π ∈ P) (h' : π' ∈ P) (r : Red π) (_ : Red π') (cr : cross π π' ≠ 0)
    {S : Finset ι} (hS : Tr x S) (s1 : S ⊆ Ag x v π) (s2 : S ⊆ Ag x v π') :
    S.card + ω ≤ κ + nrm κ π + nrm κ π' := by
  obtain ⟨e1, e2, N1, N2, B, rfl⟩ := H
  obtain ⟨c1, c2, e⟩ := mem_span_pair.1 h
  obtain ⟨d1, d2, e'⟩ := mem_span_pair.1 h'
  obtain ⟨a1, a2⟩ := B.pd _ _ _ (e ▸ Lw_nrm π)
  obtain ⟨b1, b2⟩ := B.pd _ _ _ (e' ▸ Lw_nrm π')
  rw [e] at a1 a2
  rw [e'] at b1 b2
  have k0 : c1 * d2 - c2 * d1 ≠ 0 := fun z => cr (funext fun i => by
    rw [← e, ← e']
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    linear_combination (e1.2 i * e2.1 - e2.2 i * e1.1) * z)
  have k1 := card_le_deg hS k0 fun s hs => by
    have := B.ev (ξ := x s) (π'.1 * c1 - π.1 * d1) (π'.1 * c2 - π.1 * d2) (by
      rw [show _ + _ = π'.1 • π - π.1 • π' by
        generalize π.1 = p, π'.1 = p'; rw [← e, ← e']; module]
      ext i <;> simp [evx, ← mem_Ag.1 (s1 hs), ← mem_Ag.1 (s2 hs)] <;> ring)
    simp only [coe_aeval_eq_eval, eval_sub, eval_mul] at this ⊢
    refine mul_left_cancel₀ (fit_p r (s1 hs)) ?_
    linear_combination (c2.eval (x s)) * this.1 - (c1.eval (x s)) * this.2
  have k2 : ∀ {f g : F[X]} {i j M M' : ℕ}, (∀ n, i + 1 ≤ n + M → f.coeff n = 0) → (∀ n, j + 1 ≤ n + M' → g.coeff n = 0) →
      ∀ n, i + j + 1 ≤ n + (M + M') → (f * g).coeff n = 0 := fun {f g _ _ _ _} p q n c => by
    by_cases f0 : f = 0; · simp [f0]
    by_cases g0 : g = 0; · simp [g0]
    have := deg_lt f0 p; have := deg_lt g0 q
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have := deg_lt (j := κ + nrm κ π + (κ + nrm κ π') + 1) (N := N1 + N2) k0 fun n c => by rw [coeff_sub, k2 a1 b2 n c, k2 a2 b1 n (by omega), sub_zero]
  have := B.sum
  omega

lemma det3_ne {b c : PG F R} (p0 : a.1 ≠ 0) (ab : cross a b ≠ 0) (h : c ∉ satu (span F[X] {a, b})) :
    ∃ i k, det3 a b c i k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ab
  by_contra! z
  refine h ⟨a.1 * cross a b i, mul_ne_zero p0 hi, mem_span_pair.2
    ⟨cross a b i * c.1 - cross a c i * b.1, a.1 * cross a c i, Prod.ext ?_ (funext fun k => ?_)⟩⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  · have := z i k
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross, det3] at this ⊢
    linear_combination a.1 * this
lemma det3_deg {b c : PG F R} {N3 : ℕ} (h1 : a ∈ Lw κ (N1 + 1)) (h2 : b ∈ Lw κ (N2 + 1)) (h3 : c ∈ Lw κ (N3 + 1))
    {i k} (h : det3 a b c i k ≠ 0) : (det3 a b c i k).natDegree + κ ≤ N1 + N2 + N3 := by
  have t : ∀ o1 o2 o3, (emb κ a o1 * emb κ b o2 * emb κ c o3).natDegree ≤ N1 + N2 + N3 := fun _ _ _ =>
    natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add (emb_deg h1 _) (emb_deg h2 _)))
      (emb_deg h3 _))
  have s := fun {f g : F[X]} (p : f.natDegree ≤ N1 + N2 + N3) (q : g.natDegree ≤ N1 + N2 + N3) =>
    (natDegree_sub_le f g).trans (max_le p q)
  rw [← natDegree_X_pow_mul _ h]
  convert s (s (s (t (some i) (some k) none) (t (some k) (some i) none)) (s (t (some i) none (some k))
    (t none (some i) (some k)))) (s (t none (some k) (some i)) (t (some k) none (some i))) using 2
  simp only [emb, det3, cross, Option.elim]; ring

/-- a plane through a reduced π has a basis (π, ν), ν ≡ e/c -/
lemma IsPl.basis (H : IsPl κ ω P) (h : π ∈ P) (r : Red π) : ∃ ν, P = span F[X] {π, ν} ∧ satX P ≤ P ∧
    (∀ c1 c2 : F[X], c1 • π + c2 • ν = 0 → c1 = 0 ∧ c2 = 0) ∧ ∃ c b : F[X], c ≠ 0 ∧ ∃ N,
      c • ν + b • π ∈ Lw κ (N + 1) ∧ N + nrm κ π ≤ c.natDegree + ω := by
  obtain ⟨e1, e2, N1, N2, B, rfl⟩ := H
  obtain ⟨c1, c2, e⟩ := mem_span_pair.1 h
  wlog k : c1 ≠ 0 ∧ κ + nrm κ π ≤ c1.natDegree + N1 generalizing e1 e2 N1 N2 c1 c2
  · rw [Set.pair_comm] at h ⊢
    refine this e2 e1 N2 N1 B.symm h c2 c1 (by rwa [add_comm]) (by_contra fun k' => ?_)
    have z : ∀ {c : F[X]} {N}, ¬ (c ≠ 0 ∧ κ + nrm κ π ≤ c.natDegree + N) →
        ∀ n, κ + nrm κ π ≤ n + N → c.coeff n = 0 := fun {c _} p n q => by
      by_cases c0 : c = 0; · simp [c0]
      exact coeff_eq_zero_of_natDegree_lt (by have := not_and.1 p c0; omega)
    have m : π ∈ Lw κ (κ + nrm κ π) := e.subst (motive := fun a => a ∈ Lw κ (κ + nrm κ π))
      (add_mem (Lw_smul B.m1 (z k)) (Lw_smul B.m2 (z k')))
    have := deg_lt r.1.ne_zero m.1
    have : nrm κ π ≤ nrm κ π - 1 := nrm_le.2 ⟨by omega, fun i =>
      natDegree_le_iff_coeff_eq_zero.2 fun n c => m.2 i n (by omega)⟩
    omega
  obtain ⟨s, t, bz⟩ : ∃ s t, c1 * s + c2 * t = 1 := by
    obtain ⟨-, a, b, z⟩ := r
    refine ⟨a * e1.1 + ∑ i, b i * e1.2 i, a * e2.1 + ∑ i, b i * e2.2 i, ?_⟩
    rw [← z, ← e]
    simp [mul_add, sum_add_distrib, mul_sum, mul_left_comm]; ring
  have E1 : s • π + (-c2) • ((-t) • e1 + s • e2) = e1 := by
    rw [← e]; linear_combination (norm := module) bz • e1
  have E2 : t • π + c1 • ((-t) • e1 + s • e2) = e2 := by
    rw [← e]; linear_combination (norm := module) bz • e2
  refine ⟨(-t) • e1 + s • e2, le_antisymm (pair_le (mem_span_pair.2 ⟨_, _, E1⟩) (mem_span_pair.2 ⟨_, _, E2⟩))
    (pair_le h (mem_span_pair.2 ⟨_, _, rfl⟩)), B.sat, fun f g z => ?_, c1, t, k.1, N2,
    by rw [add_comm (c1 • _), E2]; exact B.m2, by have := B.sum; omega⟩
  obtain ⟨p, q⟩ := ind_of B.pd (f * c1 - g * t) (f * c2 + g * s) (by rw [← z, ← e]; module)
  exact ⟨by linear_combination s * p + t * q - f * bz, by linear_combination c1 * q - c2 * p - g * bz⟩

theorem plane_eq_of_points (H : IsPl κ ω P) (H' : IsPl κ ω P') (h : π ∈ P) (h' : π ∈ P') (r : Red π) {S : Finset ι} (hS : Tr x S)
    (on : ∀ s ∈ S, s ∉ Ag x v π ∧ OnP x v P s ∧ OnP x v P' s) (hc : 2 * ω < S.card + nrm κ π) : P = P' := by
  suffices ∀ {P P' : Submodule F[X] (PG F R)}, IsPl κ ω P → IsPl κ ω P' → π ∈ P → π ∈ P' →
      (∀ s ∈ S, s ∉ Ag x v π ∧ OnP x v P s ∧ OnP x v P' s) → P' ≤ P from
    le_antisymm (this H' H h' h fun s a => ⟨(on s a).1, (on s a).2.symm⟩) (this H H' h h' on)
  intro P P' H H' h h' on
  obtain ⟨ν, rfl, st, ind, c, b, c0, N, m, d⟩ := H.basis h r
  obtain ⟨ν', rfl, -, -, c', b', c0', N', m', d'⟩ := H'.basis h' r
  refine pair_le h (st (by_contra fun n => ?_))
  obtain ⟨i, k, z⟩ := det3_ne r.1.ne_zero (fun z => r.1.ne_zero (ind (-ν.1) π.1 (Prod.ext (by simp [mul_comm])
    (funext fun i => by
      have := congrFun z i
      simp only [cross, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Prod.snd_zero] at this ⊢
      linear_combination -this))).2) n
  have lin : ∀ c b c' b' : F[X], det3 π (c • ν + b • π) (c' • ν' + b' • π) i k = c * c' * det3 π ν ν' i k :=
    fun _ _ _ _ => by simp [det3, cross]; ring
  have k1 := det3_deg (Lw_nrm π) m m' (i := i) (k := k) (by rw [lin]; exact mul_ne_zero (mul_ne_zero c0 c0') z)
  rw [lin, natDegree_mul (mul_ne_zero c0 c0') z, natDegree_mul c0 c0'] at k1
  have k2 := card_le_deg hS z fun s hs => by
    obtain ⟨o, ⟨a, a0, a1, a2⟩, a', b0, b1, b2⟩ := on s hs
    have w : ∀ {ν a : PG F R}, a ∈ span F[X] {π, ν} → a.1.eval (x s) = 1 → (∀ i, (a.2 i).eval (x s) = v s i) →
        ∃ c b : F[X], c • ν + b • π = a ∧ c.eval (x s) ≠ 0 := fun p q t => by
      obtain ⟨b, c, rfl⟩ := mem_span_pair.1 p
      refine ⟨c, b, add_comm _ _, fun z => o (mem_Ag.2 fun i => ?_)⟩
      have t := t i
      simp [z] at q t
      linear_combination (π.2 i).eval (x s) * q - π.1.eval (x s) * t
    obtain ⟨f, g, e, f0⟩ := w a0 a1 a2
    obtain ⟨f', g', e', f0'⟩ := w b0 b1 b2
    have := congrArg (eval (x s)) (lin f g f' g')
    rw [e, e', eval_mul, eval_mul] at this
    refine (mul_eq_zero.1 (this.symm.trans ?_)).resolve_left (mul_ne_zero f0 f0')
    simp only [det3, cross, eval_add, eval_sub, eval_mul, a1, a2, b1, b2]; ring
  omega

theorem norm_le_plane_degree (H : IsPl κ ω P) (h : π ∈ P) (r : Red π) {E : Finset ι} (_ : Tr x E) (hE : E ⊆ Ag x v π) {m : ℕ}
    (hc : E.card = κ + m) (hm : nrm κ π ≤ m) (one : ∀ a ∈ P, a ∈ Vs x v κ E m → cross π a = 0) :
    nrm κ π ≤ ω := by
  obtain ⟨ν, rfl, -, ind, c, b, c0, N, l, d⟩ := H.basis h r
  by_contra n
  have e : c • ((Z x E * b / c) • π + Z x E • ν) = Z x E • (c • ν + b • π) - (Z x E * b % c) • π := by
    linear_combination (norm := module) EuclideanDomain.div_add_mod (Z x E * b) c • π
  have w : c • ((Z x E * b / c) • π + Z x E • ν) ∈ Lw κ (κ + m + c.natDegree) := by
    rw [e]
    refine sub_mem (Lw_smul l fun n p => coeff_eq_zero_of_natDegree_lt (by rw [Z_deg]; omega))
      (Lw_smul (Lw_nrm π) fun n p => coeff_eq_zero_of_degree_lt ((degree_mod_lt _ c0).trans_le
        (degree_le_natDegree.trans (by exact_mod_cast (by omega : c.natDegree ≤ n)))))
  have w' : (Z x E * b / c) • π + Z x E • ν ∈ Lw κ (κ + m) := mem_Lw.2 fun o n p =>
    coeff_div c0 le_rfl (fun n p => emb_smul (κ := κ) c o ▸ mem_Lw.1 w o n p) n (by omega)
  have z := one _ (mem_span_pair.2 ⟨_, _, rfl⟩) ⟨fun n p => w'.1 n (by omega), w'.2, fun s hs i => by
    have : (Z x E).eval (x s) = 0 := by rw [Z, eval_prod]; exact prod_eq_zero hs (by simp)
    simp [this, ← mem_Ag.1 (hE hs), mul_assoc]⟩
  refine r.1.ne_zero (ind (-ν.1) π.1 (Prod.ext (by simp [mul_comm]) (funext fun i =>
    mul_left_cancel₀ (Z_monic (x := x) (S := E)).ne_zero ?_))).2
  have := congrFun z i
  simp only [cross, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, Prod.snd_zero] at this ⊢
  linear_combination -this
end SampledLists
