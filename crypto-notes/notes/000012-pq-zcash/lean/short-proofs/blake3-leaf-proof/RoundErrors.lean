import MainSoundness
import GameValue
/-! Theorem 1 for a certified shape: every round of the modelled verifier has error at most 2^-lam,
and an accepted transcript without a bad challenge has a valid witness. -/
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] {e : ℝ}

theorem plain_errs {L : ℕ} (h : ((2 : ℕ) : ℝ) * L / Fintype.card F ≤ e) (msg : ℕ → F → V) :
    ∀ k c (K : Pt F k → V → Game), (∀ r c', Errs e (K r c')) → Errs e (plain L msg k c K)
  | 0, _, _, hK => hK _ _
  | k + 1, _, _, hK => ⟨h, fun _ _ => plain_errs h msg k _ _ fun _ _ => hK _ _⟩

theorem eqr_errs {L : ℕ} (h : ((2 : ℕ) : ℝ) * L / Fintype.card F ≤ e) (msg : ℕ → F → V) :
    ∀ k r c (K : Pt F k → V → Game), (∀ r c', Errs e (K r c')) → Errs e (eqr L msg k r c K)
  | 0, _, _, _, hK => hK _ _
  | k + 1, _, _, _, hK => ⟨h, fun _ _ => eqr_errs h msg k _ _ _ fun _ _ => hK _ _⟩

/-- The error of a fold, and of a query round when the next list has size at most L'. -/
noncomputable def Code.foldErr {P : Type} (c : Code F P) : ℝ := (c.Bscaled + (2 : ℕ) * c.L) / Fintype.card F
noncomputable def Code.queryErr {P : Type} (c : Code F P) (L' : ℕ) : ℝ :=
  1 / 2 ^ c.g * ((((c.A : ℝ) - 1) / (c.t * c.s)) ^ c.t + (c.t + 1) * L' / Fintype.card F)

theorem folds_errs {P : Type} [Fintype P] {c : Code F P} (h : c.foldErr ≤ e) (msg : ℕ → F → V) :
    ∀ k v (K : Pt F k → V → Game), (∀ r c', Errs e (K r c')) → Errs e (folds c msg k v K)
  | 0, _, _, hK => hK _ _
  | k + 1, _, _, hK => ⟨h, fun _ _ => folds_errs h msg k _ _ fun _ _ => hK _ _⟩

theorem query_errs {P : Type} [Fintype P] {c : Code F P} {L' : ℕ} (h : c.queryErr L' ≤ e) {M : Type} (K)
    (hK : ∀ m x g, Errs e (K m x g)) : Errs e (query c L' M K) :=
  ⟨h, fun _ _ => by dsimp only; split_ifs; exacts [hK _ _ _, trivial]⟩

/-- The errors of all levels from the one with schedule ks on. -/
def Sched.Small {m} (s : Sched F m) (e : ℝ) : List ℕ → Prop
  | [] => (s.code []).foldErr ≤ e ∧ (s.code []).queryErr 1 ≤ e
  | k :: ks => (s.code (k :: ks)).foldErr ≤ e ∧ (s.code (k :: ks)).queryErr (s.code ks).L ≤ e ∧
      (s.dO (k :: ks) : ℝ) * (((s.code ks).L.choose 2 : ℕ) : ℝ) / Fintype.card F ≤ e ∧ s.Small e ks

theorem Sched.Small.head {m} {s : Sched F m} : ∀ {ks}, s.Small e ks → (s.code ks).foldErr ≤ e
  | [], h => h.1
  | _ :: _, h => h.1

theorem tail_errs {m} (s : Sched F m) (h2 : ((2 : ℕ) : ℝ) * (1 : ℕ) / Fintype.card F ≤ e) :
    ∀ ks, s.Small e ks → ∀ uf A v, Errs e (tail s ks uf A v)
  | [], h, _, _, _ => query_errs h.2 _ fun _ _ _ => plain_errs h2 _ _ _ _ fun _ _ => trivial
  | _ :: ks, h, _, _, _ => ⟨h.2.2.1, fun _ _ => query_errs h.2.1 _ fun _ _ _ =>
      folds_errs h.2.2.2.head _ _ _ _ fun _ _ => tail_errs s h2 ks h.2.2.2 _ _ _⟩

theorem piop_errs {Pos C : Type} [Fintype Pos] [AddCommGroup C] [Module F C] {k0} (R : Rel F Pos k0) (L : ℕ)
    (h : ∀ d ∈ [(R.Ln + 1) * 2 ^ (R.nb + R.h), 2 * (R.n + 1), 2, 3 * R.Ln + 3, 1, 2 ^ R.mm],
      ((d : ℕ) : ℝ) * L / Fintype.card F ≤ e)
    (one : C) (pad K zk) (hK : ∀ A c, Errs e (K A c)) : Errs e (R.piop L one pad K zk) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have fin : ∀ r v wt c, Errs e (R.finalStep L one K r v wt c) := fun _ _ _ _ =>
    ⟨by simpa using h6, fun _ _ => hK _ _⟩
  refine ⟨h1, fun _ _ => ⟨h2, fun _ _ => eqr_errs h3 _ _ _ _ _ fun _ _ => ?_⟩⟩
  cases zk
  · exact ⟨h4, fun _ _ => plain_errs h3 _ _ _ _ fun _ _ => fin _ _ _ _⟩
  · exact ⟨h3, fun _ _ => ⟨h4, fun _ _ => plain_errs h3 _ _ _ _ fun _ _ => ⟨h5, fun _ _ => fin _ _ _ _⟩⟩⟩

/-! The number of rounds. -/
theorem plain_rounds {L n : ℕ} (msg : ℕ → F → V) :
    ∀ k c (K : Pt F k → V → Game), (∀ r c', Rounds (K r c') n) → Rounds (plain L msg k c K) (n + k)
  | 0, _, _, hK => hK _ _
  | k + 1, _, _, hK => ⟨Nat.succ_pos _, fun _ _ => plain_rounds msg k _ _ fun _ _ => hK _ _⟩

theorem eqr_rounds {L n : ℕ} (msg : ℕ → F → V) :
    ∀ k r c (K : Pt F k → V → Game), (∀ r c', Rounds (K r c') n) → Rounds (eqr L msg k r c K) (n + k)
  | 0, _, _, _, hK => hK _ _
  | k + 1, _, _, _, hK => ⟨Nat.succ_pos _, fun _ _ => eqr_rounds msg k _ _ _ fun _ _ => hK _ _⟩

theorem folds_rounds {P : Type} [Fintype P] {c : Code F P} {n : ℕ} (msg : ℕ → F → V) :
    ∀ k v (K : Pt F k → V → Game), (∀ r c', Rounds (K r c') n) → Rounds (folds c msg k v K) (n + k)
  | 0, _, _, hK => hK _ _
  | k + 1, _, _, hK => ⟨Nat.succ_pos _, fun _ _ => folds_rounds msg k _ _ fun _ _ => hK _ _⟩

theorem query_rounds {P : Type} [Fintype P] {c : Code F P} {L' n : ℕ} {M : Type} (K)
    (hK : ∀ m x g, Rounds (K m x g) n) : Rounds (query c L' M K) (n + 1) :=
  ⟨Nat.succ_pos _, fun _ _ => by dsimp only; split_ifs; exacts [hK _ _ _, trivial]⟩

theorem tail_rounds {m} (s : Sched F m) : ∀ ks uf A v, Rounds (tail s ks uf A v) (m + 1 + (ks.map (· + 2)).sum)
  | [], _, _, _ => by
      rw [show m + 1 + _ = 0 + m + 1 by simp]
      exact query_rounds _ fun _ _ _ => plain_rounds _ m _ _ fun _ _ => trivial
  | k :: ks, _, _, _ => by
      rw [List.map_cons, List.sum_cons, show ∀ a b, a + (k + 2 + b) = a + b + k + 1 + 1 from fun _ _ => by omega]
      exact ⟨Nat.succ_pos _, fun _ _ => query_rounds _ fun _ _ _ =>
        folds_rounds _ _ _ _ fun _ _ => tail_rounds s ks _ _ _⟩

theorem piop_rounds {Pos C : Type} [Fintype Pos] [AddCommGroup C] [Module F C] {k0} (R : Rel F Pos k0) (L n : ℕ)
    (one : C) (pad K zk) (hK : ∀ A c, Rounds (K A c) n) :
    Rounds (R.piop L one pad K zk) (n + R.X + R.Y + (if zk then 6 else 4)) := by
  have fin : ∀ r v wt c, Rounds (R.finalStep L one K r v wt c) (n + 1) := fun _ _ _ _ =>
    ⟨Nat.succ_pos _, fun _ _ => hK _ _⟩
  cases zk
  · rw [show n + R.X + R.Y + (if false then 6 else 4) = n + 1 + R.Y + 1 + R.X + 1 + 1 by simp; omega]
    exact ⟨Nat.succ_pos _, fun _ _ => ⟨Nat.succ_pos _, fun _ _ => eqr_rounds _ _ _ _ _ fun _ _ =>
      ⟨Nat.succ_pos _, fun _ _ => plain_rounds _ _ _ _ fun _ _ => fin _ _ _ _⟩⟩⟩
  · rw [show n + R.X + R.Y + (if true then 6 else 4) = n + 1 + 1 + R.Y + 1 + 1 + R.X + 1 + 1 by simp; omega]
    exact ⟨Nat.succ_pos _, fun _ _ => ⟨Nat.succ_pos _, fun _ _ => eqr_rounds _ _ _ _ _ fun _ _ =>
      ⟨Nat.succ_pos _, fun _ _ => ⟨Nat.succ_pos _, fun _ _ => plain_rounds _ _ _ _ fun _ _ =>
        ⟨Nat.succ_pos _, fun _ _ => fin _ _ _ _⟩⟩⟩⟩⟩
end LeafProofGame

namespace CorrAgreeCount
open LeafProofGame
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- The parameters of the level that is followed by ks.length further levels; w gives its evaluation points. -/
def parOf (nf : ℕ) (w : ∀ v : Lv, Fin v.t × Fin (2 ^ v.d) → F) : List Lv → List ℕ → Par F
  | [], _ => ⟨0, 0, 0, 0, 0, fun _ => 0⟩
  | v :: r, ks => if r.length ≤ ks.length then v.par (degD nf r) (w v) else parOf nf w r ks

theorem le_pow {a b : ℝ} {lam : ℕ} (hb : 0 < b) (h : a * 2 ^ lam ≤ b) : a / b ≤ 1 / 2 ^ lam := by
  rw [div_le_div_iff₀ hb (by positivity)]; simpa using h

theorem q_pos : (1 : ℝ) < (q : ℕ) := by unfold q; norm_num

theorem level_good {lam nf m} (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F) (par : List ℕ → Par F)
    (r : List Lv) (v : Lv) (h : LevelsOK lam nf m (v :: r)) (hw : Function.Injective (w v))
    (hp : ∀ ks, ks.length ≤ r.length → par ks = parOf nf w (v :: r) ks) :
    Arith (par (r.map (·.k))) (nf * 2 ^ (r.map (·.k)).sum - 1) ∧
    ((rs m nf par).code (r.map (·.k))).foldErr ≤ 1 / 2 ^ lam ∧
    ((rs m nf par).code (r.map (·.k))).queryErr (listL nf r) ≤ 1 / 2 ^ lam ∧
    ((rs m nf par).code (r.map (·.k))).L = listL nf (v :: r) := by
  have e : par (r.map (·.k)) = v.par (degD nf r) (w v) := by rw [hp _ (by simp), parOf, if_pos (by simp)]
  have hL : ((rs m nf par).code (r.map (·.k))).L = listL nf (v :: r) := by simp only [rs, e]; rfl
  have q1 := q_pos
  obtain ⟨-, -, hA2, hAn, -, hf, hQ, -⟩ := h.1
  have n0 : (0 : ℝ) < v.n := by exact_mod_cast (by omega : 0 < v.n)
  have fold : ((rs m nf par).code (r.map (·.k))).foldErr ≤ 1 / 2 ^ lam := by
    rw [Code.foldErr, hL, Code.Bscaled, hq]
    simp only [rs, e, Lv.par]
    apply le_pow (by linarith)
    have := (Nat.cast_le (α := ℝ)).mpr hf
    push_cast [Nat.cast_sub (show 1 ≤ q by exact_mod_cast q1.le)] at this
    rw [div_add' _ _ _ (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have query : ((rs m nf par).code (r.map (·.k))).queryErr (listL nf r) ≤ 1 / 2 ^ lam := by
    rw [Code.queryErr, hq]
    simp only [rs, e, Lv.par]
    have := (Nat.cast_le (α := ℝ)).mpr hQ
    push_cast [Nat.cast_sub (show 1 ≤ v.A by omega)] at this
    have en : (v.t : ℝ) * ((2 ^ v.d : ℕ) : ℝ) = v.n := by simp [Lv.n]
    rw [en, div_pow, div_add_div _ _ (by positivity) (by linarith), div_mul_div_comm, one_mul]
    apply le_pow (by positivity)
    linarith
  exact ⟨e ▸ h.1.arith (w v) hw, fold, query, hL⟩

theorem levels_good {lam nf m} (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F) (par : List ℕ → Par F)
    (hn : nf ≤ 2 ^ m) : ∀ (r : List Lv) (v : Lv), LevelsOK lam nf m (v :: r) →
    (∀ u ∈ v :: r, Function.Injective (w u)) →
    (∀ ks, ks.length ≤ r.length → par ks = parOf nf w (v :: r) ks) →
    (∀ ks, ks <:+ r.map (·.k) → Arith (par ks) (nf * 2 ^ ks.sum - 1)) ∧
    (rs m nf par).Small (1 / 2 ^ lam) (r.map (·.k))
  | [], v, h, hw, hp => by
      obtain ⟨ar, fold, query, -⟩ := level_good hq w par [] v h (hw v (by simp)) hp
      exact ⟨fun ks hk => List.suffix_nil.mp hk ▸ ar, fold, query⟩
  | u :: r, v, h, hw, hp => by
      obtain ⟨ar, fold, query, -⟩ := level_good hq w par (u :: r) v h (hw v (by simp)) hp
      have hp' : ∀ ks, ks.length ≤ r.length → par ks = parOf nf w (u :: r) ks := fun ks hk => by
        rw [hp ks (by simp; omega), parOf, if_neg (by simp; omega)]
      obtain ⟨a, b⟩ := levels_good hq w par hn r u h.2 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hp'
      have c := (level_good hq w par r u h.2 (hw u (by simp)) hp').2.2.2
      refine ⟨fun ks hk => ?_, fold, by rw [c]; exact query, ?_, b⟩
      · rcases List.suffix_cons_iff.mp hk with rfl | hk
        exacts [ar, a ks hk]
      · rw [c, hq, Nat.choose_two_right]
        apply le_pow (by linarith [q_pos])
        have : nf * 2 ^ ksum (u :: r) - 1 ≤ 2 ^ (m + ksum (u :: r)) := by
          rw [pow_add]; exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ hn)
        have := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)) h.1.2.2.2.2.2.2.2
        rw [mul_comm (_ / 2)] at this
        exact_mod_cast this

variable {lam nb nf : ℕ} {v : Lv} {r : List Lv}

/-- The codes of a shape. -/
abbrev sched (nb nf : ℕ) (w : ∀ v : Lv, Fin v.t × Fin (2 ^ v.d) → F) (l : List Lv) :=
  rs (nb + 8 - ksum l) nf (parOf nf w l)

/-- The prototype's relation: 64 skipped rows, 2^nb blocks, four constraints per block in each of two lanes, 64-bit words. -/
structure Sized {Pos : Type} {k0} (R : Rel F Pos k0) (nb : ℕ) : Prop where
  n : R.n = 62
  nb : R.nb = nb
  h : R.h = 2
  Ln : R.Ln = 2
  mm : R.mm = 31

theorem shape_good (h : ShapeOK lam nb 1 nf (v :: r)) (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F)
    (hw : ∀ u ∈ v :: r, Function.Injective (w u)) {Pos k0} (R : Rel F Pos k0) (hS : Sized R nb) :
    (∀ ks, ks <:+ r.map (·.k) → Arith (parOf nf w (v :: r) ks) (nf * 2 ^ ks.sum - 1)) ∧
    (sched nb nf w (v :: r)).Small (1 / 2 ^ lam) (r.map (·.k)) ∧
    ((2 : ℕ) : ℝ) * (1 : ℕ) / Fintype.card F ≤ 1 / 2 ^ lam ∧
    ∀ d ∈ [(R.Ln + 1) * 2 ^ (R.nb + R.h), 2 * (R.n + 1), 2, 3 * R.Ln + 3, 1, 2 ^ R.mm],
      ((d : ℕ) : ℝ) * ((sched nb nf w (v :: r)).code (r.map (·.k))).L / Fintype.card F ≤ 1 / 2 ^ lam := by
  obtain ⟨-, -, hn, h1, h2, -, h4, h5, hl⟩ := h
  obtain ⟨a, b⟩ := levels_good hq w _ hn r v hl hw fun _ _ => rfl
  have c := (level_good hq w _ r v hl (hw v (by simp)) fun _ _ => rfl).2.2.2
  have q1 := q_pos
  refine ⟨a, b, ?_, fun d hd => ?_⟩ <;> rw [hq] <;> apply le_pow (by linarith)
  · exact_mod_cast h5
  · rw [c]
    have : listL nf (v :: r) * d * 2 ^ lam ≤ q := by
      simp only [hS.n, hS.nb, hS.h, hS.Ln, hS.mm, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hd
      · exact h1
      · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) h4
    rw [mul_comm _ d] at this
    exact_mod_cast this

/-- Theorem 1 for a hiding shape with a certificate. -/
theorem shape_sound_zk (h : ShapeOK lam nb 1 nf (v :: r)) (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F)
    (hw : ∀ u ∈ v :: r, Function.Injective (w u))
    (R : Rel F (Idx (nb + 8 - ksum (v :: r)) (r.map (·.k))) v.k) (hR : R.Good) (hS : Sized R nb)
    (K : Subfield F) (hK : ∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) (hwK : ∀ x, w v x ∈ K)
    (pad pad8 u uG) (hu : ∀ i x, u i x ∈ K) :
    let s := sched nb nf w (v :: r)
    let g := iopZK s (r.map (·.k)) R pad pad8 u uG
    Errs (1 / 2 ^ lam) g ∧ (AcceptNoBad g → ∃ W G,
      (s.code (r.map (·.k))).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) ∧ R.Valid W ∧
      (∀ i p, W i p ∈ K) ∧ ∀ i, u i = 0 → W i = 0) := by
  obtain ⟨a, b, c, d⟩ := shape_good h hq w hw R hS
  refine ⟨piop_errs R _ d _ _ _ _ fun _ _ => folds_errs b.head _ _ _ _ fun _ _ =>
    ⟨b.head, fun _ _ => tail_errs _ c _ b _ _ _⟩,
    mca_soundness_zk_cert _ R h.2.1 h.2.2.1 _ a hR K hK ?_ pad pad8 u uG hu⟩
  rw [parOf, if_pos (by simp)]; exact hwK

/-- Theorem 1 for a plain shape with a certificate. -/
theorem shape_sound_plain (h : ShapeOK lam nb 1 nf (v :: r)) (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F)
    (hw : ∀ u ∈ v :: r, Function.Injective (w u))
    (R : Rel F (Idx (nb + 8 - ksum (v :: r)) (r.map (·.k))) v.k) (hR : R.Good) (hS : Sized R nb)
    (K : Subfield F) (hK : ∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) (hwK : ∀ x, w v x ∈ K)
    (u) (hu : ∀ i x, u i x ∈ K) :
    let s := sched nb nf w (v :: r)
    let g := iop0 s (r.map (·.k)) R u
    Errs (1 / 2 ^ lam) g ∧ (AcceptNoBad g → ∃ W,
      (s.code (r.map (·.k))).In u W ∧ R.Valid W ∧ (∀ i p, W i p ∈ K) ∧ ∀ i, u i = 0 → W i = 0) := by
  obtain ⟨a, b, c, d⟩ := shape_good h hq w hw R hS
  refine ⟨piop_errs R _ d _ _ _ _ fun _ _ => folds_errs b.head _ _ _ _ fun _ _ => tail_errs _ c _ b _ _ _,
    mca_soundness_plain_cert _ R h.2.1 h.2.2.1 _ a hR K hK ?_ u hu⟩
  rw [parOf, if_pos (by simp)]; exact hwK

/-- The rounds of the commitment scheme of a plain shape; a hiding shape has one more. -/
def pcsRounds (nb : ℕ) (v : Lv) (r : List Lv) : ℕ := nb + 8 - ksum (v :: r) + 1 + ((r.map (·.k)).map (· + 2)).sum + v.k

/-- Soundness of the interactive hiding protocol: if the list of the first commitment, taken over the rows of the table
and the mask row together, holds no valid witness, then no prover is accepted with probability above
(number of rounds) / 2^lam. -/
theorem shape_value_zk (h : ShapeOK lam nb 1 nf (v :: r)) (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F)
    (hw : ∀ u ∈ v :: r, Function.Injective (w u))
    (R : Rel F (Idx (nb + 8 - ksum (v :: r)) (r.map (·.k))) v.k) (hR : R.Good) (hS : Sized R nb)
    (K : Subfield F) (hK : ∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) (hwK : ∀ x, w v x ∈ K)
    (pad pad8 u uG) (hu : ∀ i x, u i x ∈ K)
    (hno : ∀ W G, ((sched nb nf w (v :: r)).code (r.map (·.k))).In (Sum.elim u fun _ : Unit => uG)
      (Sum.elim W fun _ => G) → (∀ i, u i = 0 → W i = 0) → ¬ R.Valid W) :
    val (iopZK (sched nb nf w (v :: r)) (r.map (·.k)) R pad pad8 u uG)
      ≤ (pcsRounds nb v r + R.X + R.Y + 7 : ℕ) / 2 ^ lam := by
  obtain ⟨a, b⟩ := shape_sound_zk h hq w hw R hR hS K hK hwK pad pad8 u uG hu
  rw [div_eq_mul_one_div]
  refine val_le_rounds (by positivity) _ _ (fun c => ?_) a ?_
  · obtain ⟨W, G, h1, h3, -, h4⟩ := b c
    exact hno W G h1 h4 h3
  · rw [show pcsRounds nb v r + R.X + R.Y + 7 = nb + 8 - ksum (v :: r) + 1 + ((r.map (·.k)).map (· + 2)).sum + 1 + v.k
      + R.X + R.Y + 6 by rw [pcsRounds]; omega]
    exact piop_rounds R _ _ _ _ _ true fun _ _ => folds_rounds _ _ _ _ fun _ _ =>
      ⟨Nat.succ_pos _, fun _ _ => tail_rounds _ _ _ _ _⟩

/-- The same for a plain shape. -/
theorem shape_value_plain (h : ShapeOK lam nb 1 nf (v :: r)) (hq : Fintype.card F = q) (w : ∀ v : Lv, _ → F)
    (hw : ∀ u ∈ v :: r, Function.Injective (w u))
    (R : Rel F (Idx (nb + 8 - ksum (v :: r)) (r.map (·.k))) v.k) (hR : R.Good) (hS : Sized R nb)
    (K : Subfield F) (hK : ∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) (hwK : ∀ x, w v x ∈ K)
    (u) (hu : ∀ i x, u i x ∈ K)
    (hno : ∀ W, ((sched nb nf w (v :: r)).code (r.map (·.k))).In u W → (∀ i, u i = 0 → W i = 0) → ¬ R.Valid W) :
    val (iop0 (sched nb nf w (v :: r)) (r.map (·.k)) R u) ≤ (pcsRounds nb v r + R.X + R.Y + 4 : ℕ) / 2 ^ lam := by
  obtain ⟨a, b⟩ := shape_sound_plain h hq w hw R hR hS K hK hwK u hu
  rw [div_eq_mul_one_div]
  refine val_le_rounds (by positivity) _ _ (fun c => ?_) a
    (piop_rounds R _ _ _ _ _ false fun _ _ => folds_rounds _ _ _ _ fun _ _ => tail_rounds _ _ _ _ _)
  obtain ⟨W, h1, h3, -, h4⟩ := b c
  exact hno W h1 h4 h3

#print axioms shape_value_zk
#print axioms shape_value_plain
#print axioms shape_sound_zk
#print axioms shape_sound_plain
end CorrAgreeCount
