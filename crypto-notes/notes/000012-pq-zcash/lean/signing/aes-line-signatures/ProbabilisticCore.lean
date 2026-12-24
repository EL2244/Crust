import OracleChains
/-! Probabilistic core of Theorem 9, over an abstract system given by
two structural hypotheses and a reach bound. -/
open Finset BigOperators
namespace OracleChains
set_option linter.unusedSectionVars false

structure Sys (In Y R W Cl Lv : Type) [Fintype Y] where
  ty : In → Option Lv
  ok : List (In × Y) → Prop
  ok_tail : ∀ {e D}, ok (e :: D) → ok D
  bad : List (In × Y) → R → W → Prop
  bad_nil : ∀ ρ V, ¬ bad [] ρ V
  att : List (In × Y) → In × Y → R → Prop
  commits : List (In × Y) → Finset R
  commits_nil : commits [] = ∅
  commits_mono : ∀ e D, commits D ⊆ commits (e :: D)
  commits_cons : ∀ e D, ∃ ρ0, ∀ ρ ∈ commits (e :: D), ρ = ρ0 ∨ ρ ∈ commits D
  att_commit : ∀ {D e ρ}, att D e ρ → ρ ∈ commits D ∧ ty e.1 ≠ none
  cls : Cl → Finset W
  nxl : Lv → Cl → Cl
  ε : Cl → ℝ
  π : Lv → ℝ
  freshBad : ∀ {D z c V}, ok D → ty z = none → V ∈ cls c → ∃ B : Y → Prop, Pr B ≤ ε c ∧
    ∀ y, ok ((z, y) :: D) → ∃ ρ0, ∀ ρ, bad ((z, y) :: D) ρ V → bad D ρ V ∨ (B y ∧ ρ = ρ0)
  linkBad : ∀ {D z l c V}, ok D → ty z = some l → V ∈ cls c → ∃ V' ∈ cls (nxl l c),
    ∀ y ρ, bad ((z, y) :: D) ρ V → bad D ρ V ∨ (att D (z, y) ρ ∧ bad D ρ V')
  attProb : ∀ {D z l} ρ, ok D → ty z = some l → Pr (fun y => att D (z, y) ρ) ≤ π l

variable {In Y R W Cl Lv : Type} [Fintype Y] [Nonempty Y] [Finite R]
lemma step_cases (A : List (In × Y) → In) (D) :
    step A D = (fun _ => D) ∨ step A D = fun y => (A D, y) :: D := by
  unfold step; split_ifs <;> simp

namespace Sys
variable (S : Sys In Y R W Cl Lv)
open Classical in
noncomputable def natt (ρ : R) : List (In × Y) → ℕ
  | [] => 0
  | e :: D => natt ρ D + if S.att D e ρ then 1 else 0
/-- commitments that at some time were V-bad with fewer than j attachments (ν^j) -/
def Ev (j : ℕ) (V : W) : List (In × Y) → Set R
  | [] => ∅
  | e :: D => Ev j V D ∪ {ρ | S.bad (e :: D) ρ V ∧ S.natt ρ (e :: D) < j}
noncomputable def N (j : ℕ) (V : W) (D : List (In × Y)) : ℝ := (S.Ev j V D).ncard

variable {S}
lemma mem_Ev {j V D ρ} (h : S.bad D ρ V) (h' : S.natt ρ D < j) : ρ ∈ S.Ev j V D := by
  cases D with
  | nil => exact absurd h (S.bad_nil _ _)
  | cons e D => exact .inr ⟨h, h'⟩
lemma N_zero (V D) : S.N 0 V D = 0 := by
  have : S.Ev 0 V D = ∅ := by induction D <;> simp [Ev, *]
  simp [N, this]
lemma N_mono (j V e D) : S.N j V D ≤ S.N j V (e :: D) :=
  Nat.cast_le.2 (Set.ncard_le_ncard Set.subset_union_left)
lemma N_le {j V e D} (s : Set R) (h : ∀ ρ, S.bad (e :: D) ρ V → S.natt ρ (e :: D) < j → S.bad D ρ V ∨ ρ ∈ s) :
    S.N j V (e :: D) ≤ S.N j V D + s.ncard := by
  unfold N; norm_cast
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le _ _)
  rintro ρ (q | q)
  · exact .inl q
  · exact (h ρ q.1 q.2).imp_left fun b => mem_Ev b ((Nat.le_add_right _ _).trans_lt q.2)

lemma jump_long {D z c V} (j) (h : S.ok D) (hz : S.ty z = none) (hV : V ∈ S.cls c) :
    ∃ J : Y → ℝ, (∀ y, 0 ≤ J y ∧ J y ≤ 1) ∧ 𝔼 y, J y ≤ S.ε c * 1 ∧
      ∀ y, S.ok ((z, y) :: D) → S.N j V ((z, y) :: D) ≤ S.N j V D + J y := by
  obtain ⟨B, h1, h2⟩ := S.freshBad h hz hV
  refine ⟨fun y => χ (B y), fun _ => ⟨χ_nonneg _, χ_le_one _⟩, by rwa [mul_one], fun y q => ?_⟩
  obtain ⟨ρ0, h3⟩ := h2 y q
  refine (N_le {ρ | B y ∧ ρ = ρ0} fun ρ b _ => h3 ρ b).trans_eq ?_
  by_cases b : B y <;> simp [χ, b]

lemma jump_short {D z l c V} (j) {K : ℝ} (h : S.ok D) (hz : S.ty z = some l) (hV : V ∈ S.cls c)
    (hK : ∀ V' ∈ S.cls (S.nxl l c), S.N j V' D ≤ K) {p : ℝ} (hp : S.π l ≤ p) (p0 : 0 ≤ p) :
    ∃ J : Y → ℝ, (∀ y, 0 ≤ J y ∧ J y ≤ K) ∧ 𝔼 y, J y ≤ p * K ∧
      ∀ y, S.N (j + 1) V ((z, y) :: D) ≤ S.N (j + 1) V D + J y := by
  classical
  obtain ⟨V', h1, h2⟩ := S.linkBad h hz hV
  have k := hK V' h1
  rw [N, Set.ncard_eq_toFinset_card] at k
  set T := (Set.toFinite (S.Ev j V' D)).toFinset with hT
  refine ⟨fun y => ∑ ρ ∈ T, χ (S.att D (z, y) ρ), fun y => ⟨sum_nonneg fun _ _ => χ_nonneg _,
    (sum_le_card_nsmul _ _ 1 fun _ _ => χ_le_one _).trans (by simpa using k)⟩, ?_, fun y => ?_⟩
  · rw [expect_sum_comm]
    refine (sum_le_card_nsmul _ _ p fun ρ _ => (S.attProb ρ h hz).trans hp).trans ?_
    rw [nsmul_eq_mul, mul_comm]; gcongr
  · refine (N_le ↑(T.filter fun ρ => S.att D (z, y) ρ) fun ρ b n => (h2 y ρ b).imp_right fun q => ?_).trans_eq ?_
    · rw [natt, if_pos q.1] at n
      simpa [hT, q.1] using mem_Ev q.2 (by omega)
    · rw [Set.ncard_coe_finset]; simp [χ]

section
variable {G : Type} [Fintype G] (grp : Lv → G) (nxg : G → Cl → Cl) (s0 s1 : Cl → ℕ)
/-- K 0 = 0 and K (j+1) c = s0 c + s1 c * Σ_g K j (nxg g c) -/
def K : ℕ → Cl → ℕ
  | 0, _ => 0
  | j + 1, c => s0 c + s1 c * ∑ g, K j (nxg g c)
/-- number of tail events used -/
def φ (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 1 + g + g * φ g j
/-- s is a valid threshold for mean ≤ x and M wildcard sets -/
def Thr (δ : ℝ) (M : ℕ) (x : ℝ) (s : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ x ≤ r ∧ r ≤ s ∧ M * (Real.exp 1 * r / s) ^ s ≤ δ
variable (S) in
def Cert (δ p : ℝ) (Q : ℕ) : ℕ → Cl → Prop
  | 0, _ => True
  | j + 1, c => Thr δ (S.cls c).card (Q * S.ε c) (s0 c) ∧ Thr δ (S.cls c).card (Q * p) (s1 c) ∧
      ∀ g, Cert δ p Q j (nxg g c)
variable (S) in
def Good (j : ℕ) (c : Cl) (D : List (In × Y)) : Prop := ∀ V ∈ S.cls c, S.N j V D ≤ K nxg s0 s1 j c
open Classical in
variable (S) in
noncomputable def X (j : ℕ) (V : W) (o : Option G) : List (In × Y) → ℝ
  | [] => 0
  | e :: D => X j V o D + if (S.ty e.1).map grp = o then S.N j V (e :: D) - S.N j V D else 0
lemma X_sum (j V D) : ∑ o, S.X grp j V o D = S.N j V D := by
  induction D with
  | nil => simp [X, N, Ev]
  | cons e D ih => simp [X, sum_add_distrib, ih]

/-- N^j(V) ≤ K^j for all V of the class at once -/
theorem claim (A : List (In × Y) → In) {δ p : ℝ} {Q : ℕ} (p0 : 0 ≤ p) (hp : ∀ l, S.π l ≤ p)
    (ε0 : ∀ c, 0 ≤ S.ε c) (hg : ∀ l c, S.cls (S.nxl l c) ⊆ S.cls (nxg (grp l) c)) :
    ∀ j c, S.Cert nxg s0 s1 δ p Q j c →
      Ex (step A) Q (fun D => χ (S.ok D ∧ ¬ S.Good nxg s0 s1 j c D)) [] ≤ φ (Fintype.card G) j * δ := by
  intro j
  induction j with
  | zero =>
    intro c _
    refine (Ex_mono Q (g := fun _ => 0) (fun D => (χ_neg fun q => q.2 fun V _ => ?_).le) _).trans ?_
    · rw [Ex_const]; simp [φ]
    · rw [N_zero]; positivity
  | succ j ih =>
    rintro c ⟨t0, t1, hc⟩
    set Gd := fun D => S.ok D ∧ ∀ g, S.Good nxg s0 s1 j (nxg g c) D with hGd
    set a : Option G → ℕ := fun o => o.elim (s0 c) fun _ => s1 c
    set k : Option G → ℝ := fun o => o.elim 1 fun g => K nxg s0 s1 j (nxg g c)
    set q : Option G → ℝ := fun o => o.elim (S.ε c) fun _ => p
    have gt : ∀ e D, Gd (e :: D) → Gd D := fun e D h =>
      ⟨S.ok_tail h.1, fun g V hV => (N_mono ..).trans (h.2 g V hV)⟩
    have key : ∀ o, ∑ V ∈ S.cls c, Ex (step A) Q
        (fun D => χ (Gd D ∧ a o * k o < S.X grp (j + 1) V o D)) [] ≤ δ := fun o => by
      have k0 : 0 ≤ k o := by cases o <;> simp [k]
      have q0 : 0 ≤ q o := by cases o; exacts [ε0 c, p0]
      obtain ⟨r, r0, r1, r2, r3⟩ : Thr δ (S.cls c).card (Q * q o) (a o) := by cases o; exacts [t0, t1]
      refine le_trans (sum_le_card_nsmul _ _ _ fun V hV =>
        tail Gd _ k0 q0 r0 r1 r2 [] le_rfl fun D => ?_) (by rwa [nsmul_eq_mul])
      have triv : (∀ y, Gd (step A D y) → Gd D ∧ S.X grp (j + 1) V o (step A D y) ≤ S.X grp (j + 1) V o D + 0) →
          ∃ J : Y → ℝ, (∀ y, 0 ≤ J y ∧ J y ≤ k o) ∧ 𝔼 y, J y ≤ q o * k o ∧ ∀ y, Gd (step A D y) →
            Gd D ∧ S.X grp (j + 1) V o (step A D y) ≤ S.X grp (j + 1) V o D + J y :=
        fun h => ⟨fun _ => 0, fun _ => ⟨le_rfl, k0⟩, by simpa using mul_nonneg q0 k0, h⟩
      rcases step_cases A D with e | e
      · exact triv (by simp [e])
      rw [e] at triv ⊢
      by_cases gD : Gd D
      swap; · exact triv fun y h => absurd (gt _ _ h) gD
      by_cases ho : (S.ty (A D)).map grp = o
      swap; · exact triv fun y h => ⟨gD, by simp [X, ho]⟩
      cases hz : S.ty (A D) with
      | none =>
        obtain rfl : none = o := by simpa [hz] using ho
        obtain ⟨J, j1, j2, j3⟩ := jump_long (j + 1) gD.1 hz hV
        exact ⟨J, j1, j2, fun y h => ⟨gD, by simp only [X, if_pos ho]; linarith [j3 y h.1]⟩⟩
      | some l =>
        obtain rfl : some (grp l) = o := by simpa [hz] using ho
        obtain ⟨J, j1, j2, j3⟩ := jump_short j gD.1 hz hV (fun V' h => gD.2 (grp l) V' (hg l c h)) (hp l) p0
        exact ⟨J, j1, j2, fun y h => ⟨gD, by simp only [X, if_pos ho]; linarith [j3 y]⟩⟩
    refine (Ex_mono Q (g := fun D => ∑ g, χ (S.ok D ∧ ¬ S.Good nxg s0 s1 j (nxg g c) D) +
      ∑ o, ∑ V ∈ S.cls c, χ (Gd D ∧ a o * k o < S.X grp (j + 1) V o D)) (fun D => ?_) _).trans ?_
    · refine (χ_or (q := ∃ g ∈ univ, S.ok D ∧ ¬ S.Good nxg s0 s1 j (nxg g c) D)
        (r := ∃ o ∈ univ, ∃ V ∈ S.cls c, Gd D ∧ a o * k o < S.X grp (j + 1) V o D) fun h => ?_).trans
        (add_le_add (χ_ex _ _ id) ((χ_ex _ _ id).trans (sum_le_sum fun o _ => χ_ex _ _ id)))
      by_contra hn
      push Not at hn
      refine h.2 fun V hV => ?_
      rw [← X_sum grp]
      refine (sum_le_sum fun o ho => hn.2 o ho V hV ⟨h.1, fun g => hn.1 g (mem_univ _) h.1⟩).trans_eq ?_
      simp [K, a, k, mul_sum]
    · rw [Ex_add, Ex_sum, Ex_sum]
      simp only [Ex_sum]
      refine (add_le_add (sum_le_card_nsmul _ _ _ fun g _ => ih _ (hc g))
        (sum_le_card_nsmul _ _ _ fun o _ => key o)).trans_eq ?_
      simp [φ]; ring

lemma natt_commit {ρ D} (h : ρ ∉ S.commits D) : S.natt ρ D = 0 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    have : ρ ∉ S.commits D := fun q => h (S.commits_mono _ _ q)
    rw [natt, ih this, if_neg fun q => this (S.att_commit q).1]

/-- some commitment collects more than J attachments -/
theorem many (A : List (In × Y) → In) {p : ℝ} (p0 : 0 ≤ p) (hp : ∀ l, S.π l ≤ p) (Q J : ℕ) :
    Ex (step A) Q (fun D => χ (S.ok D ∧ ∃ ρ, J + 1 ≤ S.natt ρ D)) [] ≤ Q.choose (J + 2) * p ^ (J + 1) := by
  classical
  set Ψ : ℕ → List (In × Y) → ℝ := fun j D => χ (S.ok D) * ∑ ρ ∈ S.commits D, ((S.natt ρ D).choose j : ℝ)
  have Ψ0 : ∀ j D, 0 ≤ Ψ j D := fun j D => mul_nonneg (χ_nonneg _) (by positivity)
  have t := tower (nx := step A) (fun j => Nat.casesOn j 1 Ψ) (fun j => Nat.casesOn j 1 fun _ => p)
    (by rintro (_ | _) <;> simp [p0]) (J + 2) [] (by simp) (by simp [Ψ, S.commits_nil]) (fun j _ D => by
      rcases step_cases A D with e | e <;> rw [e]
      · cases j <;> simp [mul_nonneg p0 (Ψ0 _ _)]
      by_cases o : S.ok D
      swap
      · have : ∀ y, Ψ j ((A D, y) :: D) = 0 := fun y => by simp [Ψ, χ_neg fun q => o (S.ok_tail q)]
        have := Ψ0 j D
        cases j <;> simp [*, add_nonneg, mul_nonneg]
      have b : ∀ y, Ψ j ((A D, y) :: D) ≤ Nat.choose 0 j +
          ∑ ρ ∈ S.commits D, ((S.natt ρ ((A D, y) :: D)).choose j : ℝ) := fun y => by
        obtain ⟨ρ0, h⟩ := S.commits_cons (A D, y) D
        refine (mul_le_of_le_one_left (by positivity) (χ_le_one _)).trans
          ((sum_le_sum_of_subset_of_nonneg (t := insert ρ0 (S.commits D)) (fun ρ q => mem_insert.2 (h ρ q))
            fun _ _ _ => by positivity).trans ?_)
        by_cases q : ρ0 ∈ S.commits D
        · rw [insert_eq_of_mem q]; simp
        · rw [sum_insert q, natt, natt_commit q, if_neg fun a => q (S.att_commit a).1]
      refine (expect_le_expect fun y _ => b y).trans ?_
      cases j with
      | zero => simp [Ψ, χ_pos o, add_comm]
      | succ j =>
        have c : ∀ y ρ, ((S.natt ρ ((A D, y) :: D)).choose (j + 1) : ℝ) = (S.natt ρ D).choose (j + 1) +
            (S.natt ρ D).choose j * χ (S.att D (A D, y) ρ) := fun y ρ => by
          by_cases a : S.att D (A D, y) ρ <;> simp [natt, χ, a, Nat.choose_succ_succ']
          ring
        simp only [c, Ψ, χ_pos o, one_mul, Nat.choose_zero_succ, Nat.cast_zero, zero_add, expect_sum_comm,
          mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun ρ _ => ?_
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, mul_comm]
        gcongr
        cases hz : S.ty (A D) with
        | none => exact (Pr_false fun y a => (S.att_commit a).2 hz).trans_le p0
        | some l => exact (S.attProb ρ o hz).trans (hp l)) Q (J + 2) le_rfl
  refine (Ex_mono Q (fun D => χ_le (Ψ0 _ _) ?_) _).trans (t.trans_eq (by rw [prod_range_succ']; simp))
  rintro ⟨o, ρ, h⟩
  have m : ρ ∈ S.commits D := by by_contra q; rw [natt_commit q] at h; omega
  simp only [Ψ, χ_pos o, one_mul]
  exact le_trans (by exact_mod_cast Nat.choose_pos h)
    (single_le_sum (f := fun ρ => ((S.natt ρ D).choose (J + 1) : ℝ)) (fun _ _ => by positivity) m)

lemma len_step (A : List (In × Y) → In) (D y) : ((step A D y).length : ℝ) ≤ D.length + 1 := by
  rcases step_cases A D with e | e <;> simp [e]

/-- **Soundness bound, probabilistic core** -/
theorem core [Fintype Lv] (A : List (In × Y) → In) {δ p a : ℝ} {Q : ℕ} (J : ℕ) (π0 : ∀ l, 0 ≤ S.π l)
    (p0 : 0 ≤ p) (hp : ∀ l, S.π l ≤ p)
    (ε0 : ∀ c, 0 ≤ S.ε c) (hg : ∀ l c, S.cls (S.nxl l c) ⊆ S.cls (nxg (grp l) c)) {c V}
    (hV : V ∈ S.cls c) (hc : ∀ l, S.Cert nxg s0 s1 δ p Q J (S.nxl l c)) (a1 : S.ε c ≤ a)
    (a2 : ∀ l, S.π l * K nxg s0 s1 J (S.nxl l c) ≤ a) :
    Ex (step A) Q (fun D => χ (S.ok D ∧ ∃ ρ, S.bad D ρ V)) [] ≤
      Q * a + Q.choose (J + 2) * p ^ (J + 1) + Fintype.card Lv * (φ (Fintype.card G) J * δ) := by
  set Gd := fun D => S.ok D ∧ ∀ l, S.Good nxg s0 s1 J (S.nxl l c) D with hGd
  have a0 := (ε0 c).trans a1
  have N0 : ∀ D, 0 ≤ S.N (J + 1) V D := fun D => Nat.cast_nonneg _
  have t := enter (nx := step A) (Φ := fun D => χ (Gd D) * S.N (J + 1) V D) (X := fun D => D.length)
    (a := a) le_rfl [] (by simp [N, Ev]) (by simp) (len_step A) (fun D => by
      rcases step_cases A D with e | e <;> rw [e]
      · simpa
      by_cases gD : Gd D
      swap
      · have : ∀ y, ¬ Gd ((A D, y) :: D) := fun y h =>
          gD ⟨S.ok_tail h.1, fun g V hV => (N_mono ..).trans (h.2 g V hV)⟩
        simpa [χ_neg gD, χ_neg (this _)]
      obtain ⟨j, j1, j2, j3⟩ : ∃ j : Y → ℝ, (∀ y, 0 ≤ j y) ∧ 𝔼 y, j y ≤ a ∧ ∀ y, S.ok ((A D, y) :: D) →
          S.N (J + 1) V ((A D, y) :: D) ≤ S.N (J + 1) V D + j y := by
        cases hz : S.ty (A D) with
        | none =>
          obtain ⟨j, j1, j2, j3⟩ := jump_long (J + 1) gD.1 hz hV
          exact ⟨j, fun y => (j1 y).1, by linarith, j3⟩
        | some l =>
          obtain ⟨j, j1, j2, j3⟩ := jump_short J gD.1 hz hV (gD.2 l) le_rfl (π0 l)
          exact ⟨j, fun y => (j1 y).1, j2.trans (a2 l), fun y _ => j3 y⟩
      refine (expect_le_expect (g := fun y => S.N (J + 1) V D + j y) fun y _ => ?_).trans ?_
      · by_cases q : Gd ((A D, y) :: D)
        · rw [χ_pos q, one_mul]; exact j3 y q.1
        · rw [χ_neg q, zero_mul]; exact add_nonneg (N0 _) (j1 y)
      · rw [expect_add_distrib, Fintype.expect_const, χ_pos gD]; linarith) Q
  refine (Ex_mono Q (g := fun D => χ (Gd D) * S.N (J + 1) V D + χ (S.ok D ∧ ∃ ρ, J + 1 ≤ S.natt ρ D) +
    ∑ l, χ (S.ok D ∧ ¬ S.Good nxg s0 s1 J (S.nxl l c) D)) (fun D => ?_) _).trans ?_
  · refine (χ_or (q := (Gd D ∧ 1 ≤ S.N (J + 1) V D) ∨ (S.ok D ∧ ∃ ρ, J + 1 ≤ S.natt ρ D))
      (r := ∃ l ∈ univ, S.ok D ∧ ¬ S.Good nxg s0 s1 J (S.nxl l c) D) ?_).trans
      (add_le_add ((χ_or id).trans (add_le_add_left (χ_le (mul_nonneg (χ_nonneg _) (N0 _))
        fun q => by rw [χ_pos q.1, one_mul]; exact q.2) _)) (χ_ex _ _ id))
    rintro ⟨o, ρ, b⟩
    by_contra hn
    push Not at hn
    refine absurd (hn.1.1 ⟨o, fun l => hn.2 l (mem_univ _) o⟩) (not_lt.2 ?_)
    exact Nat.one_le_cast.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨ρ, mem_Ev b (hn.1.2 o ρ)⟩)
  · rw [Ex_add, Ex_add, Ex_sum]
    refine add_le_add (add_le_add (by simpa using t) (many A p0 hp Q J)) ((sum_le_card_nsmul _ _ _
      fun l _ => claim grp nxg s0 s1 A p0 hp ε0 hg J _ (hc l)).trans_eq (by simp))
end

#print axioms core
end Sys
end OracleChains
