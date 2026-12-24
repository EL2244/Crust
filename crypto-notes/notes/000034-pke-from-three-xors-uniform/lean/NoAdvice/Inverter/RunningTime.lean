import NoAdvice.Inverter.Candidates

/-! # The inverter as an algorithm

Given a good predictor as advice, the inverter runs in polynomial time, reads O(n q^(k + 5)) outputs and fails with
probability 2^-q, up to a polynomial factor. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Finset NoisyPredicate Classical

variable {α : Type} {e : α → Unif.Tree}

theorem ptime_first {Y : α → Type} [∀ a, Coded (Y a)] {y₀ : ∀ a, Y a} {G : α → ℕ} {w : ∀ a, Fin (G a) → F2 × Y a}
    (h₀ : PTime e y₀) (hG : PTime e G) (hw : PTime e w) : PTime e fun a => pj_first (y₀ a) (G a) (w a) := by
  have search {Y : Type} (y₀ : Y) (G : ℕ) (w : Fin G → F2 × Y) :
      pj_first y₀ G w = ((List.ofFn w).find? fun p => decide (p.1 = 1)).elim y₀ fun p => p.2 := by
    induction G with
    | zero => rfl
    | succ G ih => by_cases h : (w 0).1 = 1 <;> simp only [pj_first, List.ofFn_succ, List.find?_cons, h, ih] <;> rfl
  simp only [search]
  ptime

theorem ptime_majority {n : α → ℕ} {y : ∀ a, V (n a)} (hn : PTime e n) (hy : PTime e y) :
    PTime e fun a => majority (y a) := by
  unfold majority
  ptime

theorem ptime_voted {R : Type} [Coded R] [Fintype R] {n m B : α → ℕ} [∀ a, NeZero (n a)] (D : Test) {s : α → Unif.Tree}
    {d : ∀ a, Fin (B a) → Disguise R (ZMod (n a))} {y : ∀ a, Fin (B a) × Fin (m a) → (R → ZMod (n a)) × F2}
    {S : ∀ a, R → ZMod (n a)} (hn : PTime e n) (hm : PTime e m) (hB : PTime e B) (hs : PTime e s) (hd : PTime e d)
    (hy : PTime e y) (hS : PTime e S) : PTime e fun a => voted (D.guess (s a)) (d a) (y a) (S a) := by
  unfold voted disguised
  ptime [ptime_majority, ptime_parity]

variable {k r : ℕ} {T T' N Block : Type} [Finite T] [Nonempty T] [Coded T] [Finite T'] [Nonempty T'] [Coded T']
  [Finite N] [Nonempty N] [Fintype Block] [Nonempty Block] [Coded Block] {P : V k → T → F2} {ν : N → F2}
  (A : Inverter P r T' ν Block) {n q W : α → ℕ} [∀ a, NeZero (n a)]

omit [Coded T] [Nonempty Block] in
theorem Inverter.ptime_candidate {m B G : α → ℕ} (D : Test) {s : α → Unif.Tree}
    {cut : ∀ a, ZMod (n a) → Fin (q a) × Fin (W a)} {d : ∀ a, Fin (B a) → Disguise (Fin (r + 1)) (ZMod (n a))}
    {y : ∀ a, Fin (B a) × Fin (m a) → Fin (G a) → ((Fin k → Block × ZMod (n a)) × F2) × T'}
    {l : ∀ a, Guess Block (q a) (W a)} {p : ∀ a, Block × ZMod (n a)} (hn : PTime e n) (hm : PTime e m) (hB : PTime e B)
    (hG : PTime e G) (hs : PTime e s) (hcut : PTime e cut) (hd : PTime e d) (hy : PTime e y) (hl : PTime e l)
    (hp : PTime e p) : PTime e fun a => A.candidate (D.guess (s a)) (cut a) (d a) (y a) (l a) (p a) := by
  unfold Inverter.candidate project Usable Guess.window baH
  generalize ⇑A.kept = kept
  generalize A.g = g
  generalize A.π = π
  ptime [ptime_voted, ptime_first]

include A in
/-- **A good predictor gives an inverter.** The predictor is the test D with the advice s. -/
theorem Inverter.exists_algorithm [∀ a, NeZero (q a)] [∀ a, NeZero (W a)] {size : α → ℕ} [∀ a, NeZero (size a)]
    (D : Test) (hq : PTime e q) (hW : PTime e W) (pieces : ∀ a, n a = q a * W a)
    (blocks : ∀ a, size a = Nat.card Block * n a) : ∃ (I Ξ : α → Type) (_ : ∀ a, Coded (I a)) (_ : ∀ a, Finite (I a))
      (_ : ∀ a, Coded (Ξ a)) (_ : ∀ a, Finite (Ξ a)) (_ : ∀ a, Nonempty (Ξ a))
      (invert : ∀ a, Unif.Tree × Ξ a × (I a → (Fin k → Fin (size a)) × F2) → V (size a)) (loss : α → ℕ), Listed e I ∧
      Coins e Ξ ∧
      PTime (ext e fun a => Unif.Tree × Ξ a × (I a → (Fin k → Fin (size a)) × F2)) (fun p => invert p.1 p.2) ∧
      PBound e loss ∧ (∀ a, Nat.card (I a) =
        (4 * Nat.card Block ^ k + 4 * Nat.card T ^ 4 * Nat.card Block * (8 * (k + 1)) ^ k) * (n a * q a ^ (k + 5))) ∧
      ∀ a s, 1 / 2 + 1 / (2 * q a : ℕ) ≤ ((unif (Practice (Fin (r + 1)) N (Fin (n a * q a)) (ZMod (n a)))).pr
        fun ω => D.guess s (question ν ω) = answer ω) → 4 * (k + 1) ≤ W a →
        ∀ {Edge : Type} [Finite Edge] [Nonempty Edge] {edge : Edge → Fin k → Fin (size a)}, IsEdges edge →
          ((unif (V (size a) × Ξ a × (I a → Edge × T))).pr fun ω =>
            ¬(Mixed (2 * q a) ω.1 ∧ Equivalent P (invert a (s, ω.2.1, fun i => output P edge ω.1 (ω.2.2 i))) ω.1)) ≤
          loss a * (1 / 2 ^ q a) := by
  have hn : PTime e n := (hq.mulNat hW).congr pieces
  have hsize : PTime e size := ((PTime.const _).mulNat hn).congr blocks
  obtain ⟨cut, hcut⟩ := Listed.exists_equiv (e := e) (ι := fun a => ZMod (n a)) (κ := fun a => Fin (q a) × Fin (W a))
    (by ptime) (by ptime) fun a => by simpa using pieces a
  obtain ⟨σ, hσ⟩ := Listed.exists_equiv (e := e) (ι := fun a => Fin (size a)) (κ := fun a => Block × ZMod (n a))
    (by ptime) (by ptime) fun a => by simpa using blocks a
  replace hσ := hσ.unlam
  obtain ⟨B, hB, eB⟩ : ∃ B : α → ℕ, PTime e B ∧ ∀ a, B a = (2 * q a) ^ (2 : ℕ) * q a :=
    ⟨fun a => (2 * q a) ^ (2 : ℕ) * q a, by ptime, fun _ => rfl⟩
  obtain ⟨G, hG, eG⟩ : ∃ G : α → ℕ, PTime e G ∧ ∀ a, G a = (Nat.card Block * q a) ^ k * q a :=
    ⟨fun a => (Nat.card Block * q a) ^ k * q a, by ptime, fun _ => rfl⟩
  obtain ⟨J, hJ, eJ⟩ :
      ∃ J : α → ℕ, PTime e J ∧
        ∀ a, J a = 4 * Nat.card T ^ (4 : ℕ) * (size a * (8 * (k + 1) * q a) ^ k) * q a ^ (5 : ℕ) :=
    ⟨fun a => 4 * Nat.card T ^ (4 : ℕ) * (size a * (8 * (k + 1) * q a) ^ k) * q a ^ (5 : ℕ), by ptime, fun _ => rfl⟩
  have guesses : Listed e fun a => Guess Block (q a) (W a) := .piConst Block (by ptime)
  -- The list of candidates, and the one that is charged least.
  obtain ⟨list, time, same⟩ : ∃ list : ∀ p : Σ a, Unif.Tree × ((Fin (B a) → Disguise (Fin (r + 1)) (ZMod (n a))) ×
      ((Fin (B a) × Fin (n a * q a)) × Fin (G a) → T') × (Fin (J a) → T × T)) × ((Fin (B a) × Fin (n a * q a)) ×
        Fin (G a) ⊕ Fin (J a) → (Fin k → Fin (size a)) × F2), Guess Block (q p.1) (W p.1) → Block × ZMod (n p.1) → F2,
      PTime (ext e _) list ∧ list = fun p l v => A.candidate (D.guess p.2.1) (fun v => cut p.1 v) p.2.2.1.1 (fun i a =>
        ((fun j => σ p.1 ((p.2.2.2 (.inl (i, a))).1 j), (p.2.2.2 (.inl (i, a))).2), p.2.2.1.2.1 (i, a))) l v := by
    refine ⟨_, ?_, rfl⟩
    ptime [Inverter.ptime_candidate]
  obtain ⟨charge, hcharge⟩ : ∃ f : V k → F2 → T × T → Bool, ∀ z y t, ptSc P (mean P z) y t ↔ f z y t = true :=
    ⟨fun z y t => decide (ptSc P (mean P z) y t), by simp⟩
  obtain ⟨best, hbest, least⟩ := exists_argmin (e := ext e _) (fun p l => ptNum fun a : Fin (J p.1) =>
    Charged P (list p l) (fun j => σ p.1 ((p.2.2.2 (.inr a)).1 j), (p.2.2.2 (.inr a)).2) (p.2.2.1.2.2 a)) time.listed
    (by simp only [Charged, hcharge, ptNum]; ptime)
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun a y v => list ⟨a, y⟩ (best ⟨a, y⟩) (σ a v),
    fun a => Fintype.card Block * 2 + (Fintype.card (Block × ZMod (n a)) *
      (Fintype.card (Fin (B a) × Fin (n a * q a)) + 1) + Fintype.card (Guess Block (q a) (W a))), by ptime, by ptime,
    show PTime _ fun p v => list p (best p) (σ p.1 v) by ptime, .add (.const _)
    (.add (by ptime) (PTime.fintypeCard guesses).pbound), fun a => ?_, fun a s good room Edge _ _ edge edges => ?_⟩
  · rw [Nat.card_eq_fintype_card (α := _ ⊕ _)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [eB, eG, eJ, blocks, mul_pow (Nat.card Block), mul_pow (8 * (k + 1))]
    generalize (8 * (k + 1)) ^ k = c
    ring
  have total : Fintype.card (Block × ZMod (n a)) = size a := (Fintype.card_congr (σ a)).symm.trans (Fintype.card_fin _)
  have edges' : IsEdges fun t j => σ a (edge t j) :=
    ⟨fun _ _ h => edges.injective (funext fun j => (σ a).injective (congrFun h j)),
      fun S inj => (edges.distinct _ ((σ a).symm.injective.comp inj)).imp fun _ h => by simp [h]⟩
  have bad : ((unif (Block × ZMod (n a) → F2)).pr fun x => ¬Inverter.HasWindows (cut a) x) ≤
      Fintype.card Block * (1 / 2 ^ q a + 1 / 2 ^ q a) :=
    (Law.pr_mono _ fun _ => not_forall.1).trans (Law.pr_exists_le_card_mul_const _ fun b => by
      have := pr_no_window (cut a)
      rwa [← law_restrict (Prod.mk_right_injective b)] at this)
  rw [pr_unif_prod, ← law_restrict (σ a).injective, Nat.cast_add, add_mul]
  refine le_trans ?_
    (add_le_add (bad.trans_eq (by push_cast; ring)) (Law.ex_const (unif (Block × ZMod (n a) → F2)) _).le)
  rw [Law.pr_eq (unif (Block × ZMod (n a) → F2)), ← Law.ex_add]
  refine Law.ex_mono (unif (Block × ZMod (n a) → F2)) fun x => ?_
  by_cases windows : Inverter.HasWindows (cut a) x
  swap
  · exact (Law.pr_le_one ..).trans ((ite_eq_left windows).ge.trans (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right (not_not.2 windows), zero_add, Nat.cast_add, add_mul]
  let τ : ((Fin (B a) → Disguise (Fin (r + 1)) (ZMod (n a))) ×
      (Fin (B a) × Fin (n a * q a) → Fin (G a) → (Edge × T) × T')) × (Fin (J a) → (Edge × T) × T × T) ≃
      ((Fin (B a) → Disguise (Fin (r + 1)) (ZMod (n a))) × ((Fin (B a) × Fin (n a * q a)) × Fin (G a) → T') ×
        (Fin (J a) → T × T)) × ((Fin (B a) × Fin (n a * q a)) × Fin (G a) ⊕ Fin (J a) → Edge × T) :=
    ⟨fun ω => ((ω.1.1, fun i => (ω.1.2 i.1 i.2).2, fun j => (ω.2 j).2),
      Sum.elim (fun i => (ω.1.2 i.1 i.2).1) fun j => (ω.2 j).1),
      fun ω => ((ω.1.1, fun i l => (ω.2 (.inl (i, l)), ω.1.2.1 (i, l))), fun j => (ω.2 (.inr j), ω.1.2.2 j)),
      fun _ => rfl, fun _ => Prod.ext rfl (funext fun i => by cases i <;> rfl)⟩
  have wrong := Inverter.pr_wrong_le (E := q a)
    (fun ω l => A.candidate (D.guess s) (cut a) (Prod.fst ω)
      (fun i l => (output P (fun t j => σ a (edge t j)) x (Prod.snd ω i l).1, (Prod.snd ω i l).2)) l)
    (fun ω => best ⟨a, s, (τ ω).1, fun i => output P edge (fun v => x (σ a v)) ((τ ω).2 i)⟩)
    A.reads edges' windows.mixed
    (by
      rw [total, blocks, pieces]
      exact le_trans (le_of_eq (by ring))
        ((Nat.mul_le_mul_left (q a) room).trans (Nat.le_mul_of_pos_left _ Nat.card_pos)))
    (by
      rw [total, eJ, show 2 * ((k + 1) * (2 * (2 * q a))) = 8 * (k + 1) * q a by ring]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    fun ω l => by
      have := least ⟨a, s, (τ ω).1, fun i => output P edge (fun v => x (σ a v)) ((τ ω).2 i)⟩ l
      rw [same] at this
      exact this
  refine le_trans ?_ (wrong.trans (add_le_add (A.pr_missed edges' windows (NeZero.pos _) good (eB a) (eG a)) le_rfl))
  show Law.pr _ _ ≤ _
  rw [← law_bijective τ.bijective, pr_law]
  refine Law.pr_mono _ fun ω fails right => fails ⟨fun c => ?_, ?_⟩
  · have := windows.mixed c
    rwa [← law_bijective (σ a).bijective] at this
  · subst same
    exact right.imp (fun h => funext fun v => congrFun h (σ a v))
      (And.imp_right fun h => funext fun v => congrFun h (σ a v))

end NoAdvice
