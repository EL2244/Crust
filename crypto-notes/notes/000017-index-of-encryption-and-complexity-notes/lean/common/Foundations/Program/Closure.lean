import Foundations.Bits.Binary
import Foundations.Program.Universal

/-! Operations under which parity branching programs with affine labels are closed. -/

noncomputable section

namespace Pke

open Submodule

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {S T : ℕ}

theorem HasProg.mono {f : α → F2} (h : HasProg f S) (hST : S ≤ T) : HasProg f T :=
  let ⟨n, hn, hN⟩ := h; ⟨n, hn.trans hST, hN⟩
theorem HasProg.congr {f g : α → F2} (h : HasProg f S) (e : ∀ x, g x = f x) : HasProg g S := funext e ▸ h
theorem HasProg.one : HasProg (fun _ : α => 1) S := ⟨0, Nat.zero_le _, _, .start, rfl⟩
theorem IsAffine.hasProg {f : α → F2} (h : IsAffine f) : HasProg f 1 :=
  have hf : f ∈ nextNodes (inputs α) {1} := by simpa using h.mul_mem_nextNodes (N := {1}) (subset_span rfl)
  ⟨1, le_rfl, _, Nodes.start.node hf, Set.mem_insert _ _⟩
theorem Spans.bit (j : Idx α) : Spans {(bit j : α → F2)} 1 := (IsProj.id.bit j).isAffine.hasProg.spans

theorem HasProg.comp_affine {g : β → F2} {f : α → β} (hg : HasProg g S) (hf : IsAffine f) :
    HasProg (fun x => g (f x)) S :=
  let ⟨A, hA, e⟩ := hasProg_iff_pathSum.1 hg
  hasProg_iff_pathSum.2 ⟨fun u v x => A u v (f x), fun u v => (hA u v).comp hf, fun x => e (f x)⟩
theorem HasProg.add {f g : α → F2} (hf : HasProg f S) (hg : HasProg g T) :
    HasProg (fun x => f x + g x) (S + T + 1) := (hf.spans.add hg.spans).hasProg
theorem HasProg.add_const {f : α → F2} (hf : HasProg f S) (c : F2) : HasProg (fun x => f x + c) (S + 1) :=
  (hf.spans.of_subset_affSpan (Set.singleton_subset_iff.2 (add_mem (subset_affSpan rfl) (const_mem_affSpan c)))).hasProg
theorem HasProg.mul {f g : α → F2} (hf : HasProg f S) (hg : HasProg g T) :
    HasProg (fun x => f x * g x) (S + T) := by
  obtain ⟨n, hn, N, hN, hf⟩ := hf
  obtain ⟨m, hm, M, hM, hg⟩ := hg
  obtain ⟨N', hN', hsub, hmul⟩ := hN.append (subset_span hf) hM
  exact ⟨n + m, Nat.add_le_add hn hm, N', hN', Set.insert_eq_of_mem (hsub hf) ▸ hmul g hg⟩
/-- A program that tests a conjunction. -/
theorem HasProg.and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : HasProg (fun x => if p x then 1 else 0) S) (hq : HasProg (fun x => if q x then 1 else 0) T) :
    HasProg (fun x => if p x ∧ q x then 1 else 0) (S + T) :=
  (hp.mul hq).congr fun x => by by_cases p x <;> by_cases q x <;> simp [*]
theorem HasProg.sum {ι : Type} (s : Finset ι) {f : ι → α → F2} {S : ι → ℕ} (h : ∀ i ∈ s, HasProg (f i) (S i)) :
    HasProg (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, S i + 1) :=
  (Spans.sum s fun i hi => (h i hi).spans).hasProg.congr fun x => by simp
theorem HasProg.sum_const {ι : Type} (s : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ s, HasProg (f i) S) :
    HasProg (fun x => ∑ i ∈ s, f i x) (s.card * S + 1) := by
  simpa using HasProg.sum s h
theorem HasProg.prod {ι : Type} (s : Finset ι) {f : ι → α → F2} {S : ι → ℕ} (h : ∀ i ∈ s, HasProg (f i) (S i)) :
    HasProg (fun x => ∏ i ∈ s, f i x) (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasProg.one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem HasProg.prod_const {ι : Type} (s : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ s, HasProg (f i) S) :
    HasProg (fun x => ∏ i ∈ s, f i x) (s.card * S) := by
  simpa using HasProg.prod s h

private theorem Nodes.spans_comp {f : α → β} (hf : HasProgs f T) {n : ℕ} {N : Set (β → F2)}
    (h : Nodes (inputs β) n N) : Spans (LinearMap.funLeft F2 F2 f '' N) (n * (len β * T)) := by
  induction h with
  | start => exact Spans.one.subset (by rintro _ ⟨_, rfl, rfl⟩; rfl)
  | @node n N g _ hg ih =>
    obtain ⟨p₀, hp₀, p, hp, rfl⟩ := exists_eq_sum_bit hg
    have hφ : ∀ q ∈ span F2 N, LinearMap.funLeft F2 F2 f q ∈ affSpan (LinearMap.funLeft F2 F2 f '' N) :=
      fun q hq => span_mono (Set.subset_insert _ _) (apply_mem_span_image_of_mem_span _ hq)
    have := ih.insert_sum_mul Finset.univ (hφ _ hp₀) (fun j _ => hφ _ (hp j)) fun j _ => (hf j).spans
    rw [Set.image_insert_eq]
    convert this using 1
    · congr 1
      ext x
      simp [LinearMap.funLeft_apply]
    · simp [card_idx]
      ring

/-- Composition: the letters of a program are replaced by programs. -/
theorem HasProg.subst {g : β → F2} {f : α → β} (hg : HasProg g S) (hf : HasProgs f T) :
    HasProg (fun x => g (f x)) (S * (len β * T + 1)) := by
  obtain ⟨n, hn, N, hN, hg⟩ := hg
  have hspan := (hN.spans_comp hf).subset (Set.singleton_subset_iff.2 ⟨g, hg, rfl⟩)
  cases hN with
  | start => exact HasProg.one.congr fun x => congrFun hg (f x)
  | node => exact hspan.hasProg.mono (by nlinarith [Nat.mul_le_mul_right (len β * T) hn])

/-- A program for a path sum in which every label is itself computed by a program. -/
theorem HasProg.pathSum {B : ℕ} {A : Fin (B + 1) → Fin (B + 1) → α → F2} (h : ∀ u v, HasProg (A u v) T) :
    HasProg (fun x => pathSum fun u v => A u v x) ((B + 1) ^ 2 * (T + 1)) := by
  let p : Fin (B + 1) → α → F2 := fun v x => nodeSum (fun u v => A u v x) v
  have key : ∀ v : Fin (B + 1), Spans (p '' Set.Iic v) (v * ((B + 1) * T)) := by
    intro v
    induction v using Fin.induction with
    | zero => exact Spans.one.subset (by rintro _ ⟨u, hu, rfl⟩; ext x; simp [p, Fin.le_zero_iff.1 hu])
    | succ i ih =>
      have := ih.insert_sum_mul (Finset.Iio i.succ) (p := p) (zero_mem _)
        (fun u hu => subset_affSpan ⟨u, Fin.le_castSucc_iff.2 (Finset.mem_Iio.1 hu), rfl⟩)
        fun u _ => (h u i.succ).spans
      refine (this.subset ?_).mono ?_
      · rintro _ ⟨u, hu, rfl⟩
        rcases (Set.mem_Iic.1 hu).eq_or_lt with rfl | hu
        · left
          ext x
          simp [p, nodeSum_of_ne _ (Fin.succ_ne_zero i)]
        · exact Or.inr ⟨u, Fin.le_castSucc_iff.2 hu, rfl⟩
      · have : i.val + 1 ≤ B + 1 := by omega
        simp only [Finset.sum_const, Fin.card_Iio, smul_eq_mul, Fin.val_succ, Fin.val_castSucc]
        nlinarith [Nat.mul_le_mul_right T this]
  have := ((key (Fin.last B)).subset (Set.singleton_subset_iff.2 ⟨_, Set.mem_Iic.2 le_rfl, rfl⟩)).hasProg
  exact this.mono (by simp only [Fin.val_last]; nlinarith [Nat.zero_le (B * T), Nat.zero_le (B * B)])

/-- A finite acyclic graph, ordered by a rank function, yields a program with one node per vertex. -/
theorem HasProg.of_rank {N : Type} [Fintype N] (rk : N → ℕ) {p : N → α → F2} {src : N → α → F2}
    {A : N → N → α → F2} (hsrc : ∀ v, IsAffine (src v)) (hA : ∀ u v, IsAffine (A u v))
    (e : ∀ v x, p v x = src v x + ∑ u ∈ Finset.univ.filter (fun u => rk u < rk v), p u x * A u v x) (v : N) :
    HasProg (p v) (Fintype.card N) := by
  classical
  have key : ∃ M, Nodes (inputs α) (Finset.univ : Finset N).card M ∧ ∀ u ∈ Finset.univ, p u ∈ M := by
    refine rank_induction rk (P := fun T => ∃ M, Nodes (inputs α) T.card M ∧ ∀ u ∈ T, p u ∈ M)
      ⟨_, .start, by simp⟩ ?_
    rintro a T ha hlow ⟨M, hM, hT⟩
    have ea : p a = 1 * src a + ∑ u ∈ Finset.univ.filter (fun u => rk u < rk a), p u * A u a := by
      ext x
      simp [e a x]
    have hnew : p a ∈ nextNodes (inputs α) M :=
      ea ▸ add_mem ((hsrc a).mul_mem_nextNodes (subset_span hM.one_mem)) (sum_mem fun u hu =>
        (hA u a).mul_mem_nextNodes (subset_span (hT u (hlow u (Finset.mem_filter.1 hu).2))))
    refine ⟨_, Finset.card_insert_of_notMem ha ▸ hM.node hnew, fun u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (hT u hu)]
  obtain ⟨M, hM, h⟩ := key
  exact ⟨_, le_rfl, M, hM, h v (Finset.mem_univ v)⟩

/-- A program for an affine form whose coefficients come from the input. -/
theorem IsAffine.hasProg_affForm {I : Type} [Fintype I] {c : α → Option I → F2} {z : α → I → F2} (hc : IsAffine c)
    (hz : IsAffine z) : HasProg (fun x => Pke.affForm (c x) (z x)) (2 * Fintype.card I + 3) :=
  (HasProg.sum_const (S := 1 + 1) Finset.univ fun i _ => HasProg.mul (IsAffine.hasProg (by fun_prop))
    (IsAffine.hasProg (by fun_prop))).mono (by simp; omega)

theorem hasProg_univProg (B : ℕ) (I : Type) [Fintype I] :
    HasProg (fun p : (WIdx B I → F2) × (I → F2) => univProg B p.1 p.2)
      ((B + 1) ^ 2 * (2 * Fintype.card I + 4)) :=
  HasProg.pathSum fun _ _ => IsAffine.hasProg_affForm (by fun_prop) (by fun_prop)

private theorem HasProg.eqTest_of_bits [Faithful β] [DecidableEq β] {f g : α → β}
    (h : ∀ j, HasProg (fun x => bit j (f x) + bit j (g x) + 1) S) :
    HasProg (fun x => if f x = g x then 1 else 0) (len β * S) :=
  card_idx (α := β) ▸ (HasProg.prod_const Finset.univ fun j _ => h j).congr fun _ => ite_eq_prod_bits _ _

/-- Testing equality of affine maps, and of programs. -/
theorem HasProg.eqTest [Faithful β] [DecidableEq β] {f g : α → β} (hf : IsAffine f) (hg : IsAffine g) :
    HasProg (fun x => if f x = g x then 1 else 0) (len β) := by
  have bits : ∀ {f : α → β}, IsAffine f → ∀ j, IsAffine fun x => bit j (f x) := fun hf j _ => hf j
  simpa using HasProg.eqTest_of_bits fun j => (((bits hf j).add (bits hg j)).add (IsAffine.const 1)).hasProg
theorem HasProg.eqTest_progs [Faithful β] [DecidableEq β] {f g : α → β} (hf : HasProgs f S) (hg : HasProgs g T) :
    HasProg (fun x => if f x = g x then 1 else 0) (len β * (S + T + 2)) :=
  HasProg.eqTest_of_bits fun j => ((hf j).add (hg j)).add_const 1
theorem HasProg.eqTest_const [Faithful β] [DecidableEq β] {f : α → β} (hf : HasProgs f S) (v : β) :
    HasProg (fun x => if f x = v then 1 else 0) (len β * (S + 1)) :=
  HasProg.eqTest_of_bits fun j => ((hf j).add_const (bit j v + 1)).congr fun _ => add_assoc _ _ _

/-- A program that compares two numbers written in binary. -/
theorem HasProg.ltTest {b : ℕ} {f g : α → Fin b → F2} (hf : HasProgs f S) (hg : HasProgs g T) :
    HasProg (fun x => if num (f x) < num (g x) then 1 else 0) (b * (2 * (S + T) + 4) + 1) := by
  induction b with
  | zero => simpa [num] using (IsAffine.const (α := α) (0 : F2)).hasProg
  | succ b ih =>
    have low := ih (f := fun x => Fin.init (f x)) (g := fun x => Fin.init (g x))
      (fun j => hf ⟨j.1.castSucc, ()⟩) fun j => hg ⟨j.1.castSucc, ()⟩
    have hf := hf ⟨Fin.last b, ()⟩
    have hg := hg ⟨Fin.last b, ()⟩
    exact ((((hf.add_const 1).mul hg).add (low.mul ((hf.add hg).add_const 1))).congr
      fun x => ite_num_lt_succ _ _).mono (le_of_eq (by ring))
theorem HasProg.ite {c f g : α → F2} {U : ℕ} (hc : HasProg c U) (hf : HasProg f S) (hg : HasProg g T) :
    HasProg (fun x => if c x = 1 then f x else g x) (2 * U + S + T + 2) :=
  (((hc.mul hf).add ((hc.add_const 1).mul hg)).congr fun _ => F2.ite_one ..).mono (by omega)

/-- A program for a case distinction, when the indicator of each case has a program. -/
theorem HasProg.cases_of_indicator {ν : Type} [Fintype ν] [DecidableEq ν] {f : ν → α → F2} {a : α → ν}
    (ha : ∀ v, HasProg (fun x => if a x = v then 1 else 0) T) (h : ∀ v, HasProg (f v) S) :
    HasProg (fun x => f (a x) x) (Fintype.card ν * (T + S) + 1) :=
  (HasProg.sum_const Finset.univ fun v _ => (ha v).mul (h v)).congr fun x => by simp
/-- A program for a case distinction on a value in a finite type that is computed from the input. -/
theorem HasProg.cases {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {f : ν → α → F2} {a : α → ν} (ha : HasProgs a T)
    (h : ∀ v, HasProg (f v) S) : HasProg (fun x => f (a x) x) (Fintype.card ν * (S + len ν * (T + 1)) + 1) := by
  classical
  exact Nat.add_comm S _ ▸ HasProg.cases_of_indicator (HasProg.eqTest_const ha) h

/-- Table lookup, where programs compute both the table and the address. -/
theorem HasProg.lookup {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {E : α → ν → F2} {a : α → ν} (hE : HasProgs E S)
    (ha : HasProgs a T) : HasProg (fun x => E x (a x)) (Fintype.card ν * (S + len ν * (T + 1)) + 1) :=
  HasProg.cases (f := fun v x => E x v) ha fun v => hE ⟨v, ()⟩

/-- One program spans all monomials in the positions of `s`, each built from a smaller monomial. -/
private theorem spans_monomial (s : Finset (Idx α)) :
    Spans ((fun U (x : α) => monom U (bits x)) '' s.powerset) (2 ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Spans.one.subset (by rintro _ ⟨U, hU, rfl⟩; ext x; simp_all [monom, bits])
  | insert i s hi ih =>
    have := ih.union_mul s.powerset (p := fun U x => monom U (bits x)) (fun U hU => subset_affSpan ⟨U, hU, rfl⟩)
      fun _ _ => Spans.bit i
    refine (this.subset ?_).mono (by simp [Finset.card_insert_of_notMem hi, pow_succ]; omega)
    rintro _ ⟨U, hU, rfl⟩
    rw [Finset.mem_coe, Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at hU
    obtain hU | ⟨U, hU, rfl⟩ := hU
    · exact Or.inl ⟨U, hU, rfl⟩
    · have hiU : i ∉ U := fun h => hi (Finset.mem_powerset.1 hU h)
      exact Or.inr ⟨U, hU, by ext x; simp [monom, bits, Finset.prod_insert hiU, mul_comm]⟩

theorem HasProg.table_two_pow [Faithful α] (f : α → F2) : HasProg f (2 ^ (len α + 1)) := by
  have hf : f ∈ span F2 ((fun U (x : α) => monom U (bits x)) '' (Finset.univ : Finset (Idx α)).powerset) := by
    refine span_le.2 ?_ (DegLE.of_faithful f)
    rintro _ ⟨U, c, -, rfl⟩
    have : (fun x => monom U (bits x) • c) = c • fun x : α => monom U (bits x) := by ext x; simp [mul_comm]
    exact this ▸ smul_mem _ c (subset_span ⟨U, by simp, rfl⟩)
  refine ((spans_monomial Finset.univ).single hf).hasProg.mono ?_
  rw [Finset.card_univ, card_idx, pow_succ]
  have := Nat.one_le_two_pow (n := len α)
  omega

private theorem degLE_succ_le (d : ℕ) : degLE α F2 (d + 1) ≤ nextNodes (inputs α) (degLE α F2 d) := by
  classical
  refine span_le.2 ?_
  rintro _ ⟨U, c, hU, rfl⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact span_le_nextNodes (subset_span (subset_span ⟨∅, c, Nat.zero_le _, rfl⟩))
  · refine subset_span ⟨_, subset_span ⟨U.erase i, c, ?_, rfl⟩, _, bit_mem_inputs i, ?_⟩
    · rw [Finset.card_erase_of_mem hi]
      omega
    · ext x
      simp only [monom, bits, Pi.mul_apply, smul_eq_mul, ← Finset.mul_prod_erase U _ hi]
      ring

private theorem DegLE.spans {f : α → F2} {d : ℕ} (h : DegLE f d) : Spans {f} ((len α + 1) ^ d * d) := by
  induction d generalizing f with
  | zero =>
    refine Spans.one.of_subset_affSpan (Set.singleton_subset_iff.2 (span_le.2 ?_ h))
    rintro _ ⟨U, c, hU, rfl⟩
    simpa [Finset.card_eq_zero.1 (Nat.le_zero.1 hU), monom] using const_mem_affSpan c
  | succ d ih =>
    obtain ⟨p₀, hp₀, p, hp, rfl⟩ := exists_eq_sum_bit (degLE_succ_le d h)
    rw [span_eq] at hp₀ hp
    refine ((ih hp₀).add (Spans.sum _ fun j _ => (ih (hp j)).mul (Spans.bit j))).mono ?_
    have : 1 ≤ (len α + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    simp only [Finset.sum_const, Finset.card_univ, card_idx, smul_eq_mul, pow_succ]
    nlinarith [Nat.mul_le_mul_left (len α) this]

theorem DegLE.hasProg {f : α → F2} {d : ℕ} (h : DegLE f d) : HasProg f ((len α + 1) ^ d * d + 1) :=
  h.spans.hasProg
theorem HasProg.hasArith {f : α → F2} (h : HasProg f S) : HasArith f ((S + 1) ^ 2 * (len α + 3)) S := by
  obtain ⟨A, hA, e⟩ := hasProg_iff_pathSum.1 h
  have labels : HasArith (fun x u v => A u v x) _ 1 :=
    HasArith.pi_const fun u => HasArith.pi_const fun v => (hA u v).hasArith
  exact (((hasArith_pathSum S).comp labels).congr e).mono (le_of_eq (by simp; ring)) (by omega)
theorem HasProg.hasCirc {f : α → F2} (h : HasProg f S) : HasCirc f ((S + 1) ^ 2 * (len α + 3)) := h.hasArith.hasCirc

theorem hasProgs_F2 {f : α → F2} : HasProgs f S ↔ HasProg f S := ⟨fun h => h (), fun h _ => h⟩
theorem HasProgs.mono {f : α → β} (h : HasProgs f S) (hST : S ≤ T) : HasProgs f T := fun j => (h j).mono hST
theorem IsAffine.hasProgs {f : α → β} (h : IsAffine f) : HasProgs f 1 := fun j => IsAffine.hasProg fun _ => h j
theorem HasProgs.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, HasProgs (fun x => f x i) S) : HasProgs f S := fun j => h j.1 j.2
theorem HasProgs.prodMk {f : α → β} {g : α → γ} (hf : HasProgs f S) (hg : HasProgs g S) :
    HasProgs (fun x => (f x, g x)) S := fun j => match j with
  | .inl j => hf j
  | .inr j => hg j
theorem HasProgs.apply {ι : Type} [Finite ι] {f : α → ι → F2} (h : HasProgs f S) (i : ι) :
    HasProg (fun x => f x i) S := h ⟨i, ()⟩
theorem HasProgs.sumElim {ι κ : Type} [Finite ι] [Finite κ] {f : α → ι → β} {g : α → κ → β} (hf : HasProgs f S)
    (hg : HasProgs g S) : HasProgs (fun x => Sum.elim (f x) (g x)) S := by
  rintro ⟨i | i, j⟩
  exacts [hf ⟨i, j⟩, hg ⟨i, j⟩]
theorem IsProj.comp_progs {g : β → γ} {f : α → β} (hg : IsProj g) (hf : HasProgs f S) (h1 : 1 ≤ S) :
    HasProgs (fun x => g (f x)) S := fun j =>
  comp_mem_of_mem_inputs (S := {w | HasProg w S}) hf (fun c => (IsAffine.const c).hasProg.mono h1) (hg j)
theorem HasProgs.comp_affine {g : β → γ} {f : α → β} (hg : HasProgs g S) (hf : IsAffine f) :
    HasProgs (fun x => g (f x)) S := fun j => (hg j).comp_affine hf
theorem HasProgs.subst {g : β → γ} {f : α → β} (hg : HasProgs g S) (hf : HasProgs f T) :
    HasProgs (fun x => g (f x)) (S * (len β * T + 1)) := fun j => (hg j).subst hf
theorem HasProgs.smul [AddCommGroup β] [Module F2 β] [LinearBits β] {c : α → F2} {f : α → β} (hc : HasProg c S)
    (hf : HasProgs f T) : HasProgs (fun x => c x • f x) (S + T) := fun j =>
  (hc.mul (hf j)).congr fun _ => bit_smul j _ _
theorem HasProgs.localCirc {f : α → β} (h : HasProgs f S) : LocalCirc f ((S + 1) ^ 2 * (len α + 3)) :=
  fun j => (h j).hasCirc
theorem HasProgs.hasCirc {f : α → β} (h : HasProgs f S) : HasCirc f (len β * ((S + 1) ^ 2 * (len α + 3))) :=
  HasCirc.of_bits h.localCirc

/-- A program can be viewed as a program in the string of bits of its input. -/
theorem exists_prog_bits {g : β → F2} (hg : HasProg g S) :
    ∃ g' : (Idx β → F2) → F2, HasProg g' S ∧ ∀ y, g y = g' (bits y) :=
  let ⟨a, e⟩ := hasProg_iff_univ.1 hg
  ⟨_, hasProg_iff_univ_fun.2 ⟨a, rfl⟩, e⟩

/-- Programs are substituted for some of the letters; the size bound does not depend on the length of the
remaining part. -/
theorem hasProg_subst_fst {g : β × γ → F2}
    {f : α → β} (hg : HasProg g S) (hf : HasProgs f T) :
    HasProg (fun x : α × γ => g (f x.1, x.2)) ((S + 1) ^ 2 * (len β * (1 + T) + 4)) := by
  obtain ⟨A, hA, e⟩ := hasProg_iff_pathSum.1 hg
  refine (HasProg.pathSum (A := fun u v x => A u v (f x.1, x.2)) fun u v => ?_).congr fun x => e _
  obtain ⟨c, a, ea⟩ := isAffine_iff.1 (hA u v)
  have split (F : Idx β ⊕ Idx γ → F2) : ∑ i : Idx (β × γ), F i = ∑ i, F (.inl i) + ∑ i, F (.inr i) :=
    (congrArg (fun I : Fintype (Idx β ⊕ Idx γ) => ∑ i ∈ @Finset.univ _ I, F i) (Subsingleton.elim _ _)).trans
      (Fintype.sum_sum_type F)
  have left := HasProg.sum_const Finset.univ fun (i : Idx β) _ =>
    (IsAffine.const (a (.inl i))).hasProg.mul ((hf i).comp_affine (IsAffine.id (α := α × γ)).fst)
  have right : IsAffine fun x : α × γ => c + ∑ i : Idx γ, a (.inr i) * bit i x.2 :=
    (IsAffine.const c).add (IsAffine.sum _ fun i => (IsProj.id.snd.bit i).isAffine.const_mul _)
  refine ((left.add right.hasProg).congr fun x => ?_).mono (by simp [card_idx])
  rw [ea, split, add_left_comm]
  rfl

end Pke
