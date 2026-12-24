-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.InvariantBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma ls_ofFn {Z C : Type} [Fintype Z] [Fintype C] (L : Law Z) (LC : Law C) (π : C → Z)
    (hπ : ∀ g : Z → ℝ, (LC.E fun c => g (π c)) = L.E g) {ι : Type} [Fintype ι] :
    ∀ (n : ℕ) (e : Fin n → ι), Function.Injective e → ∀ G : List Z → ℝ,
      ((Law.pi fun _ : ι => LC).E fun c => G (List.ofFn fun i => π (c (e i)))) = L.iid n [] G
  | 0, _, _, G => by simp [Law.iid]
  | n + 1, e, he, G => by
      rw [Law.iid_succ, ← ls_ofFn L LC π hπ n (fun i => e i.succ) (he.comp (Fin.succ_injective n)),
        pi_update _ (e 0), Law.E_comm]
      congr 1; funext c
      rw [← hπ]
      congr 1; funext y
      have : ∀ i : Fin n, e i.succ ≠ e 0 := fun i h => Fin.succ_ne_zero i (he h)
      simp only [List.ofFn_succ, Function.update_self, Function.update_of_ne (this _)]

lemma ls_rate {Q0 qS t R' : ℕ} (hQ : Q0 ≤ t) (hR : 0 < R') :
    ((Q0 + qS * t : ℕ) : ℝ) * (1 / ((t * R' : ℕ) + 1)) ≤ (qS + 1) / R' := by
  have h2 : (Q0 : ℝ) * R' ≤ t * R' := by gcongr
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) qS]

lemma three_cases {p a b c : Prop} (h : p → ¬ b → c → a) : ind p ≤ ind a + ind b + ind (¬ c) := by
  by_cases p <;> by_cases a <;> by_cases b <;> by_cases c <;> simp_all [ind] <;> norm_num

/-- schedule selection -/
lemma ls_select (S1 k : ℕ) (hS1 : 0 < S1) (S : ℕ) (hS : (k + 1) * S1 ≤ S) (err : Finset ℕ → Fin S → ℝ)
    (b : ℝ) (e0 : ∀ tok s, 0 ≤ err tok s)
    (hp : ∀ tok tok' (s : Fin S), (∀ x < (s : ℕ), x ∈ tok' ↔ x ∈ tok) → err tok' s = err tok s)
    (hB : ∀ tok, tok.card ≤ k → ∑ s, err tok s ≤ S1 * b) : ∀ e ≤ k,
    ∃ (tok : Finset ℕ) (s : Fin S), tok.card = e ∧ (∀ x ∈ tok, x < s) ∧ (s : ℕ) < (e + 1) * S1 ∧
      err tok s ≤ b ∧ ∀ x : Fin S, (x : ℕ) ∈ tok → err tok x ≤ b := by
  have win : ∀ tok e, tok.card ≤ k → e ≤ k →
      ∃ s : Fin S, e * S1 ≤ s ∧ (s : ℕ) < (e + 1) * S1 ∧ err tok s ≤ b := by
    intro tok e h1 h2
    have lt : ∀ i : Fin S1, e * S1 + i < S := fun i => by
      have := Nat.mul_le_mul_right S1 h2
      have := i.2
      rw [add_mul] at hS; omega
    let f : Fin S1 → Fin S := fun i => ⟨_, lt i⟩
    have fi : Function.Injective f := fun i j h => by
      simp only [f, Fin.mk.injEq] at h; exact Fin.ext (by omega)
    obtain ⟨i, -, hi⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin S1)))
      (f := fun i => err tok (f i)) (g := fun _ => b) ⟨⟨0, hS1⟩, mem_univ _⟩ (by
        rw [← sum_image (f := err tok) fun i _ j _ h => fi h]
        refine ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => e0 tok s).trans
          (hB tok h1)).trans_eq (by simp))
    exact ⟨f i, Nat.le_add_right _ _, by have := i.2; simp only [f, add_mul]; omega, hi⟩
  intro e
  induction e with
  | zero =>
    intro _
    obtain ⟨s, -, h2, h3⟩ := win ∅ 0 (by simp) (by omega)
    exact ⟨∅, s, rfl, by simp, h2, h3, by simp⟩
  | succ e ih =>
    intro he
    obtain ⟨tok, s, a1, a2, a3, a4, a5⟩ := ih (by omega)
    have c : (insert (s : ℕ) tok).card = e + 1 := by
      rw [card_insert_of_notMem fun h => lt_irrefl _ (a2 _ h), a1]
    obtain ⟨s', h1, h2, h3⟩ := win (insert (s : ℕ) tok) (e + 1) (by omega) he
    refine ⟨_, s', c, fun x hx => ?_, h2, h3, fun x hx => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · omega
      · have := a2 x hx; omega
    · have le : (x : ℕ) ≤ s := by
        rcases mem_insert.1 hx with h | h
        exacts [h.le, (a2 _ h).le]
      rw [hp tok _ x fun y hy => by rw [mem_insert]; exact or_iff_right (by omega)]
      rcases mem_insert.1 hx with h | h
      · rw [Fin.ext h]; exact a4
      · exact a5 x h

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma ls_seen (r : R0) (f : X → Y) (x : X) : ∀ l : List (M × R),
    x ∈ sc.Seen r f l ↔ ∃ ρ ∈ l, x ∈ sc.V r f ρ f
  | [] => by simp [Seen]
  | ρ :: l => by simp only [Seen, mem_union, ls_seen r f x l, List.mem_cons, exists_eq_or_imp]; exact or_comm
lemma ls_lst (r : R0) (f : X → Y) (x : X) : ∀ l : List (M × R),
    x ∈ sc.Lst r f l ↔ x ∈ (sc.Gen r).calls f ∨ ∃ ρ ∈ l, x ∈ (sc.Sign (sc.sk r f) ρ.1 ρ.2).calls f
  | [] => by simp [Lst]
  | ρ :: l => by
      simp only [Lst, List.mem_append, ls_lst r f x l, List.mem_cons, exists_eq_or_imp]
      rw [or_assoc]; exact or_congr_right or_comm

def lsGood (t u k0 : ℕ) (e : ℝ) (r : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : Prop :=
  sc.Acc r f ρ f ∧ ∀ xs ⊆ sc.V r f ρ f ∩ sc.U r f l, xs.card = k0 →
    ¬ sc.Light t u e (sc.pk r f, l.map (sc.TTw r f)) xs
/-- Pr[good | w] -/
def lsG (t u k0 : ℕ) (e : ℝ) (r : R0) (f : X → Y) : ℝ :=
  sc.rho.iid t [] fun l => sc.rho.E fun ρ => ind (sc.lsGood t u k0 e r f l ρ)

lemma ls_U0 (pa : Par) (r : R0) (f : X → Y) (c) :
    sc.U0 (pa := pa) (r, f, c) = sc.U r f (List.ofFn fun i => (c (.inl i)).1) := by
    ext x
    simp only [U0, U, D, dom, Seen0, mem_sdiff, mem_union, mem_biUnion, List.mem_toFinset, ls_seen,
      ls_lst, List.mem_ofFn, exists_exists_eq_and, mem_filter, mem_univ, true_and, Qr, Vr, Om.f, Om.cell]
    refine and_congr_left fun hn => ⟨?_, ?_⟩
    · rintro (h | ⟨a, ha, h | h⟩)
      · exact Or.inl (Or.inl h)
      · obtain ⟨i, rfl⟩ := early0 ha; exact Or.inl (Or.inr ⟨i, h⟩)
      · obtain ⟨i, rfl⟩ := early0 ha; exact Or.inr ⟨i, h⟩
    · rintro ((h | ⟨i, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨.inl i, trivial, Or.inl h⟩
      · exact absurd h hn

lemma ls_bridge (pa : Par) (had : ¬ pa.ad) (r : R0) (f : X → Y) :
    ((Law.pi fun _ => sc.cellLaw pa.k pa.v).E fun c => sc.rho.E fun ρ =>
      ind (sc.good (pa := pa) (r, f, c) ρ)) = sc.lsG pa.t pa.u pa.k0 pa.el r f := by
  rw [lsG, ← ls_ofFn sc.rho (sc.cellLaw pa.k pa.v) Prod.fst (fun g => by simp [cell_E])
    pa.t (fun i => (.inl i : pa.Idx)) Sum.inl_injective]
  congr 1; funext c; congr 1; funext ρ
  have e2 : sc.pub0 (pa := pa) (r, f, c)
      = (sc.pk r f, (List.ofFn fun i => (c (.inl i)).1).map (sc.TTw r f)) := by
    rw [List.map_ofFn]; rfl
  simp only [good, lsGood, W, ls_U0, e2, had, if_false]; rfl

lemma ls_light (t u : ℕ) (e : ℝ) (he : 0 ≤ e) (xs : Finset X)
    (φ : PK × List (M × S × (X → Option Y)) → ℝ) (φ0 : ∀ b, 0 ≤ φ b) :
    (sc.EW fun r f => sc.rho.iid t [] fun l => φ (sc.pk r f, l.map (sc.TTw r f)) *
      ind (sc.Light t u e (sc.pk r f, l.map (sc.TTw r f)) xs) *
        sc.rho.iid u l fun l' => ind (xs ⊆ sc.Seen r f l'))
    ≤ e * sc.EW fun r f => sc.rho.iid t [] fun l => φ (sc.pk r f, l.map (sc.TTw r f)) := by
  let Bs := univ.image fun z : R0 × (X → Y) × (Fin t → M × R) =>
    (sc.pk z.1 z.2.1, (List.ofFn z.2.2).map (sc.TTw z.1 z.2.1))
  have dec : ∀ (ψ : PK × List (M × S × (X → Option Y)) → ℝ) (G : R0 → (X → Y) → List (M × R) → ℝ),
      (sc.EW fun r f => sc.rho.iid t [] fun l => ψ (sc.pk r f, l.map (sc.TTw r f)) * G r f l)
      = ∑ b ∈ Bs, ψ b * sc.EW fun r f => sc.rho.iid t [] fun l =>
          ind ((sc.pk r f, l.map (sc.TTw r f)) = b) * G r f l := by
    intro ψ G
    simp only [EW, ← Law.E_mul, ← Law.iid_mul, ← Law.E_sum, ← Law.iid_sum]
    congr 1; funext r; congr 1; funext f
    have : ∀ l : List (M × R), l.length = t → ψ (sc.pk r f, l.map (sc.TTw r f)) * G r f l
        = ∑ b ∈ Bs, ψ b * (ind ((sc.pk r f, l.map (sc.TTw r f)) = b) * G r f l) := by
      intro l hl
      rw [sum_eq_single (sc.pk r f, l.map (sc.TTw r f))]
      · rw [ind_pos rfl, one_mul]
      · intro b _ hb; rw [ind_neg hb.symm]; ring
      · intro hn; subst hl
        exact absurd (mem_image.2 ⟨(r, f, l.get), mem_univ _, by simp⟩) hn
    exact le_antisymm (Law.iid_mono' _ _ _ fun l hl => (this _ (by simpa using hl)).le)
      (Law.iid_mono' _ _ _ fun l hl => (this _ (by simpa using hl)).ge)
  have d2 := dec φ fun _ _ _ => 1
  simp only [mul_one] at d2
  rw [dec (fun b => φ b * ind (sc.Light t u e b xs)), d2, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (φ0 b)
  by_cases h : sc.Light t u e b xs
  · rw [ind_pos h, one_mul]; exact h
  · rw [ind_neg h, zero_mul]
    refine mul_nonneg he (Law.E_nonneg _ fun r => Law.E_nonneg _ fun f => ?_)
    rw [← sc.rho.iid_const 0 t []]
    exact Law.iid_mono _ _ _ fun _ => ind_nonneg _

variable (t0 R' k0 : ℕ) (e : ℝ)
def lsCh (p : PK) (A : Finset X) : ℕ → List (M × S × (X → Option Y)) → Prop
  | 0, _ => True
  | j + 1, ts => (∃ xs ∈ small k0 A, sc.Light (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') e
        (p, ts.drop (t0 * (1 + R') ^ j * R')) xs ∧ ∀ x ∈ xs, ∃ T ∈ ts, T.2.2 x ≠ none) ∧
      lsCh p A j (ts.drop (t0 * (1 + R') ^ j * R'))

lemma lsCh_succ (r : R0) (f : X → Y) (A : Finset X) (j : ℕ) (l l' : List (M × R))
    (hl : l'.length = t0 * (1 + R') ^ j * R') :
    sc.lsCh t0 R' k0 e (sc.pk r f) A (j + 1) ((l' ++ l).map (sc.TTw r f)) ↔
      (∃ xs ∈ small k0 A, sc.Light (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') e
        (sc.pk r f, l.map (sc.TTw r f)) xs ∧ xs ⊆ sc.Seen r f (l' ++ l)) ∧
      sc.lsCh t0 R' k0 e (sc.pk r f) A j (l.map (sc.TTw r f)) := by
  have d : ((l' ++ l).map (sc.TTw r f)).drop (t0 * (1 + R') ^ j * R') = l.map (sc.TTw r f) := by
    rw [← List.map_drop, ← hl, List.drop_left]
  have s : ∀ x, (∃ T ∈ (l' ++ l).map (sc.TTw r f), T.2.2 x ≠ none) ↔ x ∈ sc.Seen r f (l' ++ l) := by
    intro x
    simp only [List.mem_map, exists_exists_and_eq_and, ls_seen, TTw]
    exact exists_congr fun ρ => and_congr_right fun _ => by simp
  simp only [lsCh, d, s, subset_iff]

lemma ls_chain (he : 0 ≤ e) (A : PK → Finset X) (v : ℕ) (hA : ∀ p, (A p).card ≤ v) : ∀ j : ℕ,
    (sc.EW fun r f => sc.rho.iid (t0 * (1 + R') ^ j) [] fun l =>
      ind (sc.lsCh t0 R' k0 e (sc.pk r f) (A (sc.pk r f)) j (l.map (sc.TTw r f))))
      ≤ ((v + 1) ^ k0 * e) ^ j
  | 0 => by simp [lsCh, ind, EW]
  | j + 1 => by
      set t := t0 * (1 + R') ^ j with ht
      calc _ ≤ ∑ xs : Finset X, sc.EW fun r f => sc.rho.iid t [] fun l =>
            (ind (xs ∈ small k0 (A (sc.pk r f))) *
              ind (sc.lsCh t0 R' k0 e (sc.pk r f) (A (sc.pk r f)) j (l.map (sc.TTw r f)))) *
            ind (sc.Light t (t * R') e (sc.pk r f, l.map (sc.TTw r f)) xs) *
            sc.rho.iid (t * R') l fun l' => ind (xs ⊆ sc.Seen r f l') := by
            simp only [EW, ← Law.iid_mul, ← Law.E_sum, ← Law.iid_sum]
            rw [show t0 * (1 + R') ^ (j + 1) = t + t * R' by rw [ht]; ring]
            refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
            rw [Law.iid_add_len]
            refine Law.iid_mono _ _ _ fun l => Law.iid_mono' _ _ _ fun l' hl => ?_
            simp only [← ind_and']
            refine le_trans (ind_mono fun H => ?_) (ind_exists_le _ _)
            obtain ⟨⟨xs, h1, h2, h3⟩, h4⟩ := (sc.lsCh_succ t0 R' k0 e r f _ j l l' hl).1 H
            exact ⟨xs, mem_univ _, ⟨⟨h1, h4⟩, h2⟩, h3⟩
        _ ≤ ∑ xs : Finset X, e * sc.EW fun r f => sc.rho.iid t [] fun l =>
            ind (xs ∈ small k0 (A (sc.pk r f))) *
              ind (sc.lsCh t0 R' k0 e (sc.pk r f) (A (sc.pk r f)) j (l.map (sc.TTw r f))) :=
            sum_le_sum fun xs _ => sc.ls_light t (t * R') e he xs
              (fun b => ind (xs ∈ small k0 (A b.1)) * ind (sc.lsCh t0 R' k0 e b.1 (A b.1) j b.2))
              fun b => mul_nonneg (ind_nonneg _) (ind_nonneg _)
        _ ≤ e * ((v + 1) ^ k0 * ((v + 1) ^ k0 * e) ^ j) := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
              (ls_chain he A v hA j) (by positivity))) he
            simp only [EW, ← Law.E_mul, ← Law.iid_mul, ← Law.E_sum, ← Law.iid_sum]
            refine Law.E_mono _ fun r => Law.E_mono _ fun f => Law.iid_mono _ _ _ fun l => ?_
            rw [← sum_mul, sum_ind_mem]
            refine mul_le_mul_of_nonneg_right ?_ (ind_nonneg _)
            exact_mod_cast (card_small _ k0).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (hA _)) _)
        _ = _ := by ring

lemma ls_unseen (r : R0) (f : X → Y) (x : X) (l : List (M × R)) : ∀ u : ℕ,
    (sc.rho.iid u l fun l' => ind (x ∉ sc.Seen r f l'))
      ≤ (1 - sc.rho.E fun ρ => ind (x ∈ sc.V r f ρ f)) ^ u
  | 0 => by simpa [Law.iid] using ind_le_one _
  | u + 1 => by
      rw [Law.iid_succ, pow_succ']
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ls_unseen r f x l u)
        (sub_nonneg.2 (Law.E_le _ fun _ => ind_le_one _)))
      rw [← Law.iid_mul]; congr 1; funext l'
      simp only [Seen, mem_union, not_or, ind_and', Law.E_mul]
      simp only [ind_not, Law.E_sub, Law.E_const]; ring

lemma ls_miss {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (r : R0) (f : X → Y) (l : List (M × R)) (u : ℕ) :
    (sc.rho.iid u l fun l' => sc.rho.E fun ρ => ind (¬ sc.V r f ρ f ∩ sc.U r f l ⊆ sc.Seen r f l'))
      ≤ (Q0 + qS * l.length : ℕ) * (1 / (u + 1)) := by
  calc _ ≤ ∑ x ∈ sc.U r f l, (sc.rho.E fun ρ => ind (x ∈ sc.V r f ρ f)) *
          sc.rho.iid u l fun l' => ind (x ∉ sc.Seen r f l') := by
        simp only [← Law.iid_mul, ← Law.iid_sum]
        refine Law.iid_mono _ _ _ fun l' => ?_
        simp only [← Law.E_mul', ← Law.E_sum, ← ind_and']
        refine Law.E_mono _ fun ρ => le_trans (ind_mono fun H => ?_) (ind_exists_le _ _)
        obtain ⟨x, h1, h2⟩ := not_subset.1 H
        exact ⟨x, (mem_inter.1 h1).2, (mem_inter.1 h1).1, h2⟩
    _ ≤ _ := by
        refine (sum_le_card_nsmul _ _ (1 / ((u : ℝ) + 1)) fun x _ => (mul_le_mul_of_nonneg_left
          (sc.ls_unseen r f x l u) (Law.E_nonneg _ fun _ => ind_nonneg _)).trans
          (a_pow_le (Law.E_nonneg _ fun _ => ind_nonneg _) (Law.E_le _ fun _ => ind_le_one _) u)).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
        exact (card_le_card fun x hx => List.mem_toFinset.2 (sc.mem_Lst_of_U hx)).trans
          ((List.toFinset_card_le _).trans (sc.Lst_len hb r f l))

def lsA (j : ℕ) (r : R0) (f : X → Y) : ℝ :=
  sc.rho.iid (t0 * (1 + R') ^ j) [] fun l => sc.rho.E fun ρ =>
    ind (sc.Acc r f ρ f ∧ sc.lsCh t0 R' k0 e (sc.pk r f) (sc.V r f ρ f) j (l.map (sc.TTw r f)))

/-- per world -/
lemma ls_world {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (hQ : Q0 ≤ t0) (hR : 0 < R') (r : R0) (f : X → Y) :
    ∀ J : ℕ, (sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) ≤ sc.lsA t0 R' k0 e J r f
      + ∑ j ∈ range J, sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k0 e r f
      + J * ((qS + 1) / R')
  | 0 => by simp [lsA, lsCh]
  | j + 1 => by
      have ih := ls_world hb hQ hR r f j
      have key : sc.lsA t0 R' k0 e j r f ≤ sc.lsA t0 R' k0 e (j + 1) r f
          + sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k0 e r f + (qS + 1) / R' := by
        unfold lsA lsG
        set t := t0 * (1 + R') ^ j with ht
        rw [show t0 * (1 + R') ^ (j + 1) = t + t * R' by rw [ht]; ring, Law.iid_add_len,
          ← sc.rho.iid_const (((qS : ℝ) + 1) / R') t [], ← Law.iid_add, ← Law.iid_add]
        refine Law.iid_mono' _ _ _ fun l hl => ?_
        rw [List.append_nil]
        refine le_trans ?_ (add_le_add le_rfl ((sc.ls_miss hb r f l (t * R')).trans
          (by rw [hl]; exact ls_rate (hQ.trans (Nat.le_mul_of_pos_right _ (by positivity))) hR)))
        rw [← sc.rho.iid_const (sc.rho.E fun ρ => ind (sc.lsGood t (t * R') k0 e r f l ρ)) (t * R') l,
          ← Law.iid_add, ← Law.iid_add, ← sc.rho.iid_const (sc.rho.E _) (t * R') l]
        refine Law.iid_mono' _ _ _ fun l' hl' => ?_
        rw [← Law.E_add, ← Law.E_add]
        refine Law.E_mono _ fun ρ => three_cases fun a b c => ⟨a.1, ?_⟩
        simp only [lsGood, a.1, true_and] at b
        push Not at b
        obtain ⟨xs, b1, b2, b3⟩ := b
        exact (sc.lsCh_succ t0 R' k0 e r f _ j l l' hl').2
          ⟨⟨xs, mem_small.2 ⟨b1.trans inter_subset_left, b2.le⟩, b3, b1.trans c⟩, a.2⟩
      rw [sum_range_succ]; push_cast; linarith

lemma lsA_nonneg (j r f) : 0 ≤ sc.lsA t0 R' k0 e j r f := by
  rw [← sc.rho.iid_const 0 (t0 * (1 + R') ^ j) []]
  exact Law.iid_mono _ _ _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _

lemma lsA_mean [Fintype S] {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (hd : sc.DetQuery) (he : 0 ≤ e) (J : ℕ) :
    sc.EW (sc.lsA t0 R' k0 e J) ≤ Fintype.card S * ((v + 1) ^ k0 * e) ^ J := by
  obtain ⟨f0⟩ : Nonempty (X → Y) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simpa using (Law.pi sc.μ).sum_one
  calc _ ≤ sc.rho.E fun ρ => ∑ s : S, sc.EW fun r f => sc.rho.iid (t0 * (1 + R') ^ J) [] fun l =>
        ind (sc.lsCh t0 R' k0 e (sc.pk r f) ((sc.Ver (sc.pk r f) ρ.1 s).calls f0).toFinset J
          (l.map (sc.TTw r f))) := by
        simp only [EW, ← Law.E_sum, ← Law.iid_sum]
        rw [Law.E_comm sc.rho]
        refine Law.E_mono _ fun r => ?_
        rw [Law.E_comm sc.rho]
        refine Law.E_mono _ fun f => ?_
        rw [← Law.iid_comm]
        refine Law.iid_mono _ _ _ fun l => Law.E_mono _ fun ρ => ?_
        refine le_trans (ind_mono fun H => ?_) (ind_exists_le _ _)
        exact ⟨_, mem_univ _, by rw [hd _ _ _ f0 f]; exact H.2⟩
    _ ≤ _ := Law.E_le _ fun ρ => (sum_le_card_nsmul _ _ _ fun s _ => sc.ls_chain t0 R' k0 e he
        (fun p => ((sc.Ver p ρ.1 s).calls f0).toFinset) v
        (fun p => (List.toFinset_card_le _).trans ((hb.ver _ _ _).len f0)) J).trans_eq (by simp)
end Scheme
end PlainSigFloors
