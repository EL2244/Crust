import ProjectedQuotients.FixedListSpreadBound
import ProjectedQuotients.ThickPartDefinitions
/-! `end_lemma`, and its form with levels. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg)
variable {B : Type} [Field B] [Fintype B]

lemma Exs_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) : Ex (fun o => c * f o) = c * Ex f := by
  unfold Ex; rw [← mul_sum, mul_div_assoc]

section
variable {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
lemma stable_smul {I : Submodule B R} (hI : ∀ a ∈ I, (X : B[X]) • a ∈ I) (f : B[X]) {u : R} (hu : u ∈ I) :
    f • u ∈ I := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul]; exact I.add_mem hp hq
  | monomial n a =>
    rw [← smul_X_eq_monomial, smul_assoc]
    refine I.smul_mem _ ?_
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ', mul_smul]; exact hI _ ih

lemma ord_le_finrank {I : Submodule B R} (hI : ∀ a ∈ I, (X : B[X]) • a ∈ I) {u : R} (hu : u ∈ I) :
    ord B u ≤ finrank B I := by
  have : Module.Finite B R := Module.Finite.of_finite
  have e := degreeLTEquiv B (finrank B I + 1)
  have : FiniteDimensional B (degreeLT B (finrank B I + 1)) := e.symm.finiteDimensional
  let g : degreeLT B (finrank B I + 1) →ₗ[B] I := LinearMap.codRestrict I
    ((LinearMap.toSpanSingleton B[X] R u).restrictScalars B ∘ₗ Submodule.subtype _)
    fun f => stable_smul hI f.1 hu
  obtain ⟨f, f1, f2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (g.ker_ne_bot_of_finrank_lt (by rw [e.finrank_eq]; simp))
  have f0 : f.1 ≠ 0 := fun z => f2 (Subtype.ext z)
  have := ord_le f0 (congrArg Subtype.val (LinearMap.mem_ker.1 f1) : f.1 • u = 0)
  have := (natDegree_lt_iff_degree_lt f0).2 (mem_degreeLT.1 f.2)
  omega
end

variable {W ι : Type} [Fintype W] [Fintype ι] {d : ℕ} {x : ι → B} {U : ι → W → B} {T : Finset ι} {j : ℕ}
  {N : Submodule B[X] (Vec B W)}

variable (d x U T N) in
/-- the part of `𝒱_T ∩ N` of norm below `l` -/
noncomputable def LvN (l : ℕ) : Submodule B (Vec B W) := SampledLists.Lv x U d T N l
lemma LvN_mono {l l' : ℕ} (h : l ≤ l') : LvN d x U T N l ≤ LvN d x U T N l' := SampledLists.Lv_mono h le_rfl
lemma Lv_le {l : ℕ} : LvN d x U T N l ≤ Lev d x U T l := fun _ h => by rw [Lev_eq]; exact h.1
lemma Part_eq (hc : #T = d + j) : Part d x U T N = LvN d x U T N j := by
  rw [Part, VS_eq hc, Lev_eq]; rfl
lemma X_Lv {l : ℕ} {a : Vec B W} (h : a ∈ LvN d x U T N l) : (X : B[X]) • a ∈ LvN d x U T N (l + 1) := by
  have := SampledLists.sh_memN h (Nat.le_succ l)
  rw [show l.succ - l = 1 by omega] at this
  exact (show SampledLists.sh 1 a = (X : B[X]) • a by ext <;> simp [SampledLists.sh]) ▸ this

lemma mem_Lev_of_nrm {l l' : ℕ} {φ : Vec B W} (h : φ ∈ Lev d x U T l) (hn : nrm d φ < l') :
    φ ∈ Lev d x U T l' := by
  obtain ⟨h1, h2⟩ := PinProtocolCounts.nrm_le.1 (le_refl (PinProtocolCounts.nrm d φ))
  rw [← nrm_eq] at h1 h2
  exact ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (by omega)), fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr (by have := h2 i; omega)),
    h.2.2⟩
lemma nrm_lt (hT : Tr x T) (hc : d ≤ #T) {l : ℕ} {φ : Vec B W} (h : φ ∈ Lev d x U T l) (h0 : φ ≠ 0) :
    nrm d φ < l := by
  rcases l with _ | l
  · exact absurd (Lev_det hT (j := 0) hc h (by simpa using h.1)) h0
  · exact Nat.lt_succ_of_le (SampledLists.Vs_nrm (Lev_eq (d := d) (x := x) (U := U) T _ ▸ h))

lemma le_ht {𝒦 : Submodule B (Vec B W)} (hK : 𝒦 ≤ Lev d x U T j) (h0 : 𝒦 ≠ ⊥) {η : ℕ} (h1 : 1 ≤ η)
    (h : η ≤ ht d j 𝒦) : η ≤ j ∧ ∃ φ ∈ 𝒦, φ ≠ 0 ∧ φ ∈ Lev d x U T (j + 1 - η) := by
  obtain ⟨a, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨φ, ⟨p1, p2⟩, p3⟩ := Nat.sInf_mem (s := nrm d '' {φ | φ ∈ 𝒦 ∧ φ ≠ 0}) ⟨_, a, ha, rfl⟩
  unfold ht at h
  exact ⟨by omega, φ, p1, p2, mem_Lev_of_nrm (hK p1) (by omega)⟩

section
variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  (ψ : W → M) (v : M)
lemma rank_defect (𝒲 : Submodule B (Vec B W)) [FiniteDimensional B 𝒲] :
    finrank B (𝒲.map ((defect ψ v).restrictScalars B)) + finrank B (kerOn ψ v 𝒲) = finrank B 𝒲 :=
  SampledLists.rank_null ((defect ψ v).restrictScalars B) 𝒲

/-- the two cases of `end_lemma`, from level `l0 = j + 1 - η` -/
lemma end_cases (hT : Tr x T) (hc : #T = d + j) {l0 ν : ℕ} (hl : l0 ≤ j) {a : Vec B W}
    (ha : a ∈ LvN d x U T N l0)
    (k : finrank B (LvN d x U T N j) ≤ finrank B (kerOn ψ v (LvN d x U T N j)) + ν) :
    (j - l0 ≤ ν ∧ finrank B (LvN d x U T N l0) ≤
      finrank B (kerOn ψ v (LvN d x U T N l0)) + (ν - (j - l0))) ∨
    ∃ m ∈ range (ν + 1), ∃ 𝒦 ≤ LvN d x U T N j, kerOn ψ v (LvN d x U T N j) ≤ 𝒦 ∧
      finrank B (LvN d x U T N j) ≤ finrank B 𝒦 + (ν - m) ∧
      ∀ b ∈ 𝒦, ord B (a.1 • defect ψ v b - b.1 • defect ψ v a) ≤ m := by
  have : Module.Finite B M := Module.Finite.of_finite
  have fin : ∀ l ≤ j, FiniteDimensional B (LvN d x U T N l) := fun l h => SampledLists.Lv_fin hT (by omega)
  have := fin j le_rfl
  have := fin l0 hl
  set f : Vec B W →ₗ[B] M := (defect ψ v).restrictScalars B
  set I : ℕ → Submodule B M := fun l => (LvN d x U T N l).map f with hI
  have mono : ∀ {l l'}, l ≤ l' → I l ≤ I l' := fun h => Submodule.map_mono (LvN_mono h)
  have r1 : finrank B (I j) + _ = _ := rank_defect ψ v (LvN d x U T N j)
  by_cases hs : ∃ l, l0 ≤ l ∧ l < j ∧ ∀ u ∈ I l, (X : B[X]) • u ∈ I l
  · obtain ⟨l, l1, l2, l3⟩ := hs
    have r2 := Submodule.finrank_mono (mono l2.le)
    have kk : kerOn ψ v (LvN d x U T N j) ≤ LvN d x U T N j ⊓ (I l).comap f := fun b hb =>
      ⟨hb.1, by
        show defect ψ v b ∈ I l
        rw [(mem_kerOn.1 hb).2]; exact zero_mem _⟩
    refine .inr ⟨finrank B (I l), mem_range.2 (by omega), _, inf_le_left, kk, ?_, fun b hb => ?_⟩
    · have r3 := rank_defect ψ v (LvN d x U T N j ⊓ (I l).comap f)
      have r4 : finrank B (I l) ≤ finrank B ((LvN d x U T N j ⊓ (I l).comap f).map f) :=
        Submodule.finrank_mono (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, ⟨LvN_mono l2.le hb, b, hb, rfl⟩, rfl⟩)
      have : FiniteDimensional B (kerOn ψ v (LvN d x U T N j ⊓ (I l).comap f)) :=
        Submodule.finiteDimensional_of_le inf_le_left
      have r5 : finrank B (kerOn ψ v (LvN d x U T N j)) ≤
          finrank B (kerOn ψ v (LvN d x U T N j ⊓ (I l).comap f)) :=
        Submodule.finrank_mono fun b hb => ⟨kk hb, hb.2⟩
      change finrank B (Submodule.map f _) + _ = _ at r3
      omega
    · exact ord_le_finrank l3 (sub_mem (stable_smul l3 _ hb.2)
        (stable_smul l3 _ ⟨a, LvN_mono l1 ha, rfl⟩))
  · have r2 : finrank B (I l0) + _ = _ := rank_defect ψ v (LvN d x U T N l0)
    have grow : ∀ t, l0 + t ≤ j → finrank B (I l0) + t ≤ finrank B (I (l0 + t)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have := ih (by omega)
        have : finrank B (I (l0 + t)) < finrank B (I (l0 + t + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono (Nat.le_succ _)) fun e =>
            hs ⟨l0 + t, by omega, by omega, by
              rintro _ ⟨b, hb, rfl⟩
              rw [e]
              exact ⟨_, X_Lv hb, (defect ψ v).map_smul _ _⟩⟩)
        rw [← add_assoc l0]; omega
    have := grow (j - l0) (by omega)
    rw [show l0 + (j - l0) = j by omega] at this
    exact .inl ⟨by omega, by omega⟩
end

variable {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
  [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}

lemma Col.pr_le {db : ℕ} {col : ℝ} (h : Col B ψ db (1 / Fintype.card B) col) (m : ℕ) (b : W → B[X]) (hb : b ≠ 0)
    (hd : ∀ i, (b i).natDegree ≤ db) :
    Pr (fun o => ord B (∑ i, b i • ψ o i) ≤ m) ≤ Fintype.card B ^ m * col := by
  have q := Q_gt (B := B)
  refine (Pr_le_Ex (f := fun o => Fintype.card B ^ m * (1 / Fintype.card B) ^ ord B (∑ i, b i • ψ o i))
    (fun _ => by positivity) fun o e => ?_).trans ?_
  · rw [one_div_pow, mul_one_div, one_le_div (by positivity)]
    exact pow_le_pow_right₀ q.le e
  · rw [Exs_mul]
    exact mul_le_mul_of_nonneg_left (h.2 b hb hd) (by positivity)

/-- `end_lemma` with levels -/
theorem end_lev (hg : ∀ o, Gap B (R o) 2) (hT : Tr x T) (hc : #T = d + j) (N : Submodule B[X] (Vec B W))
    (ν : ℕ) {l0 : ℕ} (hl : l0 ≤ j) {col : ℝ} (h : Col B ψ (j - 2) (1 / Fintype.card B) col) :
    Pr (fun o => ∃ v : R o,
      finrank B (LvN d x U T N j) ≤ finrank B (kerOn (ψ o) v (LvN d x U T N j)) + ν ∧
      Rank2 (kerOn (ψ o) v (LvN d x U T N j)) ∧ kerOn (ψ o) v (LvN d x U T N l0) ≠ ⊥) ≤
    (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 *
      Fintype.card B ^ max ν (2 * ν - (j - l0)) * col := by
  have q := Q_gt (B := B)
  have q' : (0 : ℝ) < Fintype.card B - 1 := by linarith
  have c0 := h.1
  by_cases h0 : LvN d x U T N l0 = ⊥
  · rw [Pr_false fun o ⟨v, _, _, e⟩ => e (by rw [kerOn, h0, bot_inf_eq])]; positivity
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  set Q : ℝ := (Fintype.card B : ℝ) with hQ
  set X := (Q / (Q - 1)) ^ 2 * Q ^ max ν (2 * ν - (j - l0)) * col with hX
  have t1 : 1 ≤ Q / (Q - 1) := by rw [one_le_div q']; linarith
  have A : Pr (fun o => j - l0 ≤ ν ∧ ∃ v : R o, Rank2 (kerOn (ψ o) v (LvN d x U T N j)) ∧
      finrank B (LvN d x U T N j) ≤ finrank B (kerOn (ψ o) v (LvN d x U T N j)) + ν ∧
      kerOn (ψ o) v (LvN d x U T N l0) ≠ ⊥ ∧ finrank B (LvN d x U T N l0) ≤
        finrank B (kerOn (ψ o) v (LvN d x U T N l0)) + (ν - (j - l0))) ≤ X := by
    by_cases e : j - l0 ≤ ν
    · refine (Pr_mono fun _ h => h.2).trans ((two_lists hg hT hc Lv_le (LvN_mono hl) ν _ c0
        (h.pr_zero (by positivity))).trans ?_)
      have : Q ^ (ν - (j - l0) + ν) ≤ Q ^ max ν (2 * ν - (j - l0)) := pow_le_pow_right₀ q.le (by omega)
      calc _ = (Q / (Q - 1)) ^ 2 * Q ^ (ν - (j - l0) + ν) * col := by rw [← hQ]; field_simp; ring
        _ ≤ _ := by rw [hX]; gcongr
    · rw [Pr_false fun _ h => e h.1]; positivity
  have C : Pr (fun o => ∃ m ∈ range (ν + 1), ∃ v : R o, ∃ 𝒦 ≤ LvN d x U T N j, Rank2 𝒦 ∧
      finrank B (LvN d x U T N j) ≤ finrank B 𝒦 + (ν - m) ∧
      ∀ b ∈ 𝒦, ord B (a.1 • defect (ψ o) v b - b.1 • defect (ψ o) v a) ≤ m) ≤ (ν + 1) * X := by
    refine union_le' (range (ν + 1)) _ (by positivity) (by simp) (fun m hm => ?_) fun _ h => h
    have hm := mem_range.1 hm
    refine (one_list hg hT hc Lv_le (LvN_mono hl ha) a0 (ν - m) m (by positivity) (h.pr_le m)).trans ?_
    have : Q ^ (ν - m + m) ≤ Q ^ max ν (2 * ν - (j - l0)) := pow_le_pow_right₀ q.le (by omega)
    calc _ = (Q / (Q - 1)) ^ 1 * Q ^ (ν - m + m) * col := by rw [← hQ]; field_simp; ring
      _ ≤ _ := by rw [hX]; gcongr; norm_num
  refine (Pr_mono ?_).trans ((PolyMultLevels.Pr_or_le _ _).trans ((add_le_add A C).trans (le_of_eq (by rw [hX]; ring))))
  rintro o ⟨v, k1, k2, k3⟩
  rcases end_cases (ψ o) v hT hc hl ha k1 with ⟨e1, e2⟩ | ⟨m, hm, 𝒦, e1, e2, e3, e4⟩
  · exact .inl ⟨e1, v, k2, k1, k3, e2⟩
  · obtain ⟨p, hp, p', hp', e⟩ := k2
    exact .inr ⟨m, hm, v, 𝒦, e1, ⟨p, e2 hp, p', e2 hp', e⟩, e3, e4⟩

/-- the end lemma -/
theorem end_lemma (hg : ∀ o, Gap B (R o) 2) (hT : Tr x T) (hc : #T = d + j) (N : Submodule B[X] (Vec B W))
    (ν : ℕ) {η : ℕ} (hη : 1 ≤ η) {col : ℝ} (h : Col B ψ (j - 2) (1 / Fintype.card B) col) :
    Pr (fun o => ∃ v : R o,
      finrank B (Part d x U T N) ≤ finrank B (kerOn (ψ o) v (Part d x U T N)) + ν ∧
      Rank2 (kerOn (ψ o) v (Part d x U T N)) ∧ η ≤ ht d j (kerOn (ψ o) v (Part d x U T N))) ≤
    (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 *
      Fintype.card B ^ max ν (2 * ν + 1 - η) * col := by
  have c0 := h.1
  rw [Part_eq hc]
  by_cases e : η ≤ j
  · have := end_lev (U := U) hg hT hc N ν (l0 := j + 1 - η) (by omega) h
    rw [show 2 * ν - (j - (j + 1 - η)) = 2 * ν + 1 - η by omega] at this
    refine (Pr_mono ?_).trans this
    rintro o ⟨v, k1, k2, k3⟩
    obtain ⟨-, φ, p1, p2, p3⟩ := le_ht (inf_le_left.trans Lv_le) k2.ne_bot hη k3
    rw [Lev_eq] at p3
    exact ⟨v, k1, k2, (Submodule.ne_bot_iff _).2 ⟨φ, ⟨⟨p3, p1.1.2⟩, p1.2⟩, p2⟩⟩
  · rw [Pr_false fun o ⟨v, _, k2, k3⟩ => e (le_ht (inf_le_left.trans Lv_le) k2.ne_bot hη k3).1]
    positivity
end ProjQuotientTest
