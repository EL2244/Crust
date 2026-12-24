import Vrf.Hash.Walk.Proof.Books
/-! An input passes all tables before it is proved with chance at most Pr[G_k(… G_1(q)) ≥ 1], for every host that reads the
indices no further than the exposed secrets allow. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Function Vrf.Tape
open scoped ENNReal
variable {k t q Q : ℕ} {Msg Y : Type} [Fintype Y] [Nonempty Y] [Fintype Msg] {ps : Y → Fin t} {B : Books k q Q Msg Y}
  {P : Fin k → Msg → Prop} {c : Fin k → ℕ} {n₀ : ℕ} {F : (Fin k × Msg → Y) → ℝ≥0∞}
/-- The mean of F over the undrawn indices is at most the chance of a positive chain over the undrawn streams. -/
def Books.Bound (ps : Y → Fin t) (F : (Fin k × Msg → Y) → ℝ≥0∞) (B : Books k q Q Msg Y) : Prop :=
  mean (unif _) (fun I => F (fill B.T I)) ≤ mean (unif _) fun A => ind (1 ≤ chain k (streams ps (fill B.U A)) q)
theorem Books.Bound.read {w z} (hT : B.T w = none) (hU : B.U z = none) (f : Y → Books k q Q Msg Y)
    (e : ∀ v, (f v).T = update B.T w (some v) ∧ (f v).U = update B.U z (some v)) (h : ∀ v, (f v).Bound ps F) : B.Bound ps F := by
  rw [Books.Bound, mean_fill hT, mean_fill hU fun A => ind (1 ≤ chain k (streams ps A) q)]
  exact mean_mono _ fun v _ => by simpa only [Books.Bound, e v] using h v
def Ext {W : Type} (T T' : W → Option Y) : Prop := ∀ w v, T w = some v → T' w = some v

theorem scan_look (hc : ∀ j, c j ≤ Q) (hn : n₀ ≤ q) (h₀ : 0 < n₀) (hF : ∀ J, F J ≤ 1) {m} (hm : ∀ j, ¬ P j m) (d j : ℕ) (hj : j + d = k)
    (h : B.Ok ps P c n₀) (ha : j = 0 → B.a 0 < n₀) (pre : ∀ i : Fin k, i < j → ∃ v, B.T (i, m) = some v ∧ B.Seen ps i v)
    (H : ∀ B' : Books k q Q Msg Y, B'.Ok ps P c n₀ → Ext B.T B'.T → (∃ d : Fin k, (∀ i < d, B'.T (i, m) ≠ none) ∧
      ∃ v, B'.T (d, m) = some v ∧ ¬ B'.Seen ps d v) → B'.Bound ps F) : B.Bound ps F := by
  induction d generalizing j B with
  | zero =>
    exact (mean_le_one _ fun _ => hF _).trans (le_mean _ fun A _ =>
      (ind_pos (h.wins hc hn (h₀.trans_le hn) hm (fun i => pre i (by omega)) A)).ge)
  | succ d ih =>
    let j' : Fin k := ⟨j, by omega⟩
    have known (B' : Books k q Q Msg Y) (h' : B'.Ok ps P c n₀) (e : Ext B.T B'.T) (v) (hv : B'.T (j', m) = some v)
        (pre : ∀ i : Fin k, i < j → ∃ v, B'.T (i, m) = some v ∧ B'.Seen ps i v) : B'.Bound ps F := by
      by_cases s : B'.Seen ps j' v
      · refine ih (j + 1) (by omega) h' nofun (fun i hi => ?_) fun B'' a b => H B'' a fun w v x => b w v (e w v x)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        exacts [pre i hi, (Fin.ext hi : i = j') ▸ ⟨v, hv, s⟩]
      · exact H B' h' e ⟨j', fun i hi => by obtain ⟨u, a, -⟩ := pre i hi; simp [a], v, hv, s⟩
    cases hT : B.T (j', m) with
    | some v => exact known B h (fun _ _ => id) v hT pre
    | none =>
      obtain ⟨R, hR, hR'⟩ : ∃ R : Fin k → Finset (Fin q), (∀ i, ∀ n' ∈ R i, n' ∈ B.R i ∨ j = i + 1 ∧ B.y i n' = m ∧ n' ∉ B.C i ∧
          ∃ v, B.U (i, .inl n') = some v ∧ B.Seen ps i v) ∧ ∀ i, #(B.R i) ≤ #(R i) ∧ (j = i + 1 → B.a j < #(R i)) := by
        cases j with
        | zero => exact ⟨B.R, fun _ _ => .inl, fun _ => ⟨le_rfl, nofun⟩⟩
        | succ j =>
          let i₀ : Fin k := ⟨j, by omega⟩
          obtain ⟨v, a, s⟩ := pre i₀ (Nat.lt_succ_self j)
          obtain ⟨n, e₁, e₂⟩ := h.slot i₀ m v (hm _) a
          have hn : n ∉ B.R i₀ := fun b => (h.passed i₀ n b).2.2 j' rfl (e₁ ▸ hT)
          refine ⟨update B.R i₀ (insert n (B.R i₀)), fun i n' b => ?_, fun i => ?_⟩ <;> by_cases e : i = i₀
          · subst e; rw [update_self, mem_insert] at b
            exact b.symm.imp_right fun (b : n' = n) => b ▸ ⟨rfl, e₁, fun b => hm _ (e₁ ▸ (h.chosen _ n b).1), v, e₂, s⟩
          · exact .inl (by rwa [update_of_ne e] at b)
          · subst e; rw [update_self, card_insert_of_notMem hn]
            exact ⟨Nat.le_succ _, fun _ => Nat.lt_succ_of_le (h.next i₀)⟩
          · rw [update_of_ne e]; exact ⟨le_rfl, fun b => (e (Fin.ext (Nat.succ.inj b).symm)).elim⟩
      have hq : B.a j < q := by
        cases j with
        | zero => exact (ha rfl).trans_le hn
        | succ j => exact ((hR' ⟨j, by omega⟩).2 rfl).trans_le ((card_le_univ _).trans_eq (Fintype.card_fin q))
      have hU := h.freshA j' ⟨_, hq⟩ le_rfl
      refine .read hT hU (B.look j' m ⟨_, hq⟩ R) (fun _ => ⟨rfl, rfl⟩) fun v => ?_
      refine known _ (h.look rfl hT (hm _) hR hR' (fun e => by cases (e : j = 0); exact ha rfl) v) (fun _ _ => keep hT) v
        (update_self ..) fun i hi => ?_
      obtain ⟨u, a, s⟩ := pre i hi
      exact ⟨u, keep hT a, s.imp (fun ⟨n, a, u, e, s⟩ => ⟨n, a, u, keep hU e, s⟩) fun ⟨n, a, u, e, s⟩ => ⟨n, a, u, keep hU e, s⟩⟩

theorem scan_tell {P : Msg → Prop} {c : ℕ} (hc : c < Q) (m) (d j : ℕ) (hj : j + d = k)
    (h : B.Ok ps (fun i m' => P m' ∨ (i : ℕ) < j ∧ m' = m) (fun i => if (i : ℕ) < j then c + 1 else c) n₀)
    (H : ∀ B' : Books k q Q Msg Y, B'.Ok ps (fun _ m' => P m' ∨ m' = m) (fun _ => c + 1) n₀ → Ext B.T B'.T → B'.Bound ps F) :
    B.Bound ps F := by
  induction d generalizing j B with
  | zero => exact H B (by convert h using 2 <;> simp [show j = k from hj]) fun _ _ => id
  | succ d ih =>
    let j' : Fin k := ⟨j, by omega⟩
    have e₁ : expose (fun i m' => P m' ∨ (i : ℕ) < j ∧ m' = m) j' m = fun (i : Fin k) m' => P m' ∨ (i : ℕ) < j + 1 ∧ m' = m := by
      funext i m'; simp only [expose, j', Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq, or_and_right, or_assoc]
    have e₂ : more (fun i : Fin k => if (i : ℕ) < j then c + 1 else c) j' = fun i : Fin k => if (i : ℕ) < j + 1 then c + 1 else c := by
      funext i; simp only [more, update_apply, j', Fin.ext_iff]; split_ifs <;> omega
    cases hT : B.T (j', m) with
    | some v => obtain ⟨C, h'⟩ := h.known hT; exact ih (B := { B with C := C }) (j + 1) (by omega) (e₁ ▸ e₂ ▸ h') H
    | none =>
      have hQ : B.b j' < Q := by have := h.count j'; simp only [j', lt_irrefl, if_false] at this ⊢; omega
      refine .read hT (h.freshB j' ⟨_, hQ⟩ le_rfl) (B.blind j' m ⟨_, hQ⟩) (fun _ => ⟨rfl, rfl⟩) fun v => ?_
      exact ih (j + 1) (by omega) (e₁ ▸ e₂ ▸ h.blind rfl hT v) fun B' a b => H B' a fun w u x => b w u (keep hT x)

variable {C α : Type} {R : C → Type} (ps) (look tell : C → Option Msg)
def Proved (l : Rec R) (m : Msg) : Prop := ∃ e ∈ l, tell e.1 = some m
/-- A proof has exposed the secret at index i of table j. -/
def Shown (I : Fin k × Msg → Y) (l : Rec R) (j : Fin k) (i : Fin t) : Prop := ∃ m, Proved tell l m ∧ ps (I (j, m)) = i
/-- The secrets of m in the tables before j are exposed. -/
def Clear (I : Fin k × Msg → Y) (l : Rec R) (m : Msg) (j : ℕ) : Prop := ∀ i : Fin k, i < j → Shown ps tell I l i (ps (I (i, m)))
def Through (I : Fin k × Msg → Y) (l : Rec R) (x : C) : Prop := ∃ m, look x = some m ∧ ¬ Proved tell l m ∧ Clear ps tell I l m k
/-- The host reads the indices of proved inputs, and those of the input that a call names as far as the way is clear. -/
def Local (h : (Fin k × Msg → Y) → Host R) : Prop := ∀ I I' l x, (∀ j m, Proved tell l m ∨ tell x = some m → I (j, m) = I' (j, m)) →
  (∀ (j : Fin k) m, look x = some m → Clear ps tell I l m j → I (j, m) = I' (j, m)) → h I l x = h I' l x

variable {ps look tell}
theorem survive_from {h : (Fin k × Msg → Y) → Host R} (loc : Local ps look tell h) (apart : ∀ x m, look x = some m → tell x = none)
    (p : Prog C R α) (l : Rec R) (B : Books k q Q Msg Y) (n₀ c n n' : ℕ) (hn : n₀ + n ≤ q) (hc : c + n' ≤ Q)
    (h₁ : Law.Calls (fun x => (look x).isSome) p n) (h₂ : Law.Calls (fun x => (tell x).isSome) p n')
    (ok : B.Ok ps (fun _ => Proved tell l) (fun _ => c) n₀) (calm : ∀ I, ¬ Ever (Through ps look tell (fill B.T I)) 0 l) :
    B.Bound ps fun J => mean (run (h J) p l) fun u => ind (Ever (Through ps look tell J) 0 u.2) := by
  induction p generalizing l B n₀ c n n' with
  | ret a => simp [Books.Bound, mean_run_ret, ind_neg (calm _)]
  | draw d f ih =>
    simp only [Books.Bound, mean_run_draw]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b l B n₀ c n n' hn hc (h₁ b hb) (h₂ b hb) ok calm
  | ask x f ih =>
    have step (B' : Books k q Q Msg Y) (n₀' c' : ℕ) (hn' : n₀' + (n - (look x).isSome.toNat) ≤ q) (hc' : c' + (n' - (tell x).isSome.toNat) ≤ Q)
        (ok' : B'.Ok ps (fun _ m => Proved tell l m ∨ tell x = some m) (fun _ => c') n₀') (e : Ext B.T B'.T)
        (read : ∀ I (j : Fin k) m, look x = some m → Clear ps tell (fill B'.T I) l m j → B'.T (j, m) ≠ none)
        (no : ∀ I, ¬ Through ps look tell (fill B'.T I) l x) :
        B'.Bound ps fun J => mean (run (h J) (.ask x f) l) fun u => ind (Ever (Through ps look tell J) 0 u.2) := by
      let r := h (fill B'.T fun _ => Classical.arbitrary Y) l x
      have hr (I) : h (fill B'.T I) l x = r := loc _ _ l x
        (fun j m a => by obtain ⟨v, a, -⟩ := ok'.shown j m a; rw [fill_some a, fill_some a]) fun j m a b => by
          obtain ⟨v, a⟩ := Option.ne_none_iff_exists'.1 (read I j m a b); rw [fill_some a, fill_some a]
      simp only [Books.Bound, run_ask, hr]
      refine ih r _ B' n₀' c' _ _ hn' hc' (h₁.2 r) (h₂.2 r) (by convert ok' using 3; simp [Proved, or_comm]) fun I E => ?_
      refine E.elim (fun E => no I E.2) ?_
      have : fill B'.T I = fill B.T (fill B'.T I) := funext fun w => by
        cases hw : B.T w with
        | none => simp [fill, hw]
        | some v => rw [fill_some hw, fill_some (e w v hw)]
      rw [this]; exact calm _
    have a₁ := h₁.1; have a₂ := h₂.1
    cases hl : look x with
    | none =>
      cases ht : tell x with
      | none => exact step B n₀ c (by omega) (by omega) (by simpa [ht] using ok) (fun _ _ => id) (by simp [hl]) (by simp [Through, hl])
      | some m =>
        simp only [ht, Option.isSome_some, Bool.toNat_true] at a₂ step
        exact scan_tell (P := Proved tell l) (c := c) (by omega) m k 0 (Nat.zero_add k) (by simpa using ok) fun B' a b =>
          step B' n₀ (c + 1) (by omega) (by omega) (by simpa [eq_comm] using a) b (by simp [hl]) (by simp [Through, hl])
    | some m =>
      simp only [hl, apart x m hl, Option.isSome_some, Bool.toNat_true, Option.some.injEq, reduceCtorEq, or_false, forall_eq'] at a₁ step
      by_cases hm : Proved tell l m
      · refine step B n₀ c (by omega) (by omega) ok (fun _ _ => id) (fun _ j _ => ?_) fun _ ⟨m', a, b, _⟩ => b ?_
        · obtain ⟨v, a, -⟩ := ok.shown j m hm; simp [a]
        · cases hl.symm.trans a; exact hm
      refine scan_look (n₀ := n₀ + 1) (c := fun _ => c) (fun _ => by omega) (by omega) (Nat.succ_pos _) (fun _ => mean_ind_le_one ..)
        (fun _ => hm) k 0 (Nat.zero_add k) { ok with start := ok.start.trans (Nat.le_succ _) } (fun _ => Nat.lt_succ_of_le ok.start)
        (fun _ => nofun) fun B' a b ⟨d, pre, v, hv, ns⟩ => ?_
      have stop (I) (j : ℕ) (cl : Clear ps tell (fill B'.T I) l m j) : j ≤ d := le_of_not_gt fun lt => by
        obtain ⟨m', a', e⟩ := cl d lt
        obtain ⟨u, hu, s⟩ := a.shown d m' a'
        rw [fill_some hu, fill_some hv] at e
        exact ns (by simpa only [Books.Seen, e] using s)
      refine step B' (n₀ + 1) c (by omega) (by omega) a b (fun I j cl => ?_) fun I ⟨m', a, _, cl⟩ => ?_
      · rcases (stop I j cl).eq_or_lt with e | e
        · simp [Fin.ext e, hv]
        · exact pre j e
      · cases hl.symm.trans a; exact absurd (stop I k cl) (not_le.2 d.2)

theorem survive [NeZero t] (hps : 0 < k → (unif Y).map ps = unif (Fin t)) {h : (Fin k × Msg → Y) → Host R} (loc : Local ps look tell h)
    (apart : ∀ x m, look x = some m → tell x = none) (p : Prog C R α) (h₁ : Law.Calls (fun x => (look x).isSome) p q)
    (h₂ : Law.Calls (fun x => (tell x).isSome) p Q) :
    mean (unif _) (fun J => mean (run (h J) p []) fun u => ind (Ever (Through ps look tell J) 0 u.2)) ≤
      mean (tables t Q k q) fun g => ind (1 ≤ g) := by
  rcases isEmpty_or_nonempty Msg with _ | ⟨⟨m⟩⟩
  · refine (mean_le _ fun _ _ => mean_le _ fun u _ => (ind_neg fun E => ?_).le).trans zero_le
    obtain ⟨_, _, -, m, -⟩ := ever_iff.1 E; exact isEmptyElim m
  have := survive_from (q := q) (Q := Q) loc apart p [] ⟨fun _ => none, fun _ => none, 0, 0, fun _ _ => m, fun _ => ∅, fun _ => ∅⟩ 0 0 q Q (by omega)
    (by omega) h₁ h₂ (by constructor <;> simp [Proved]) fun _ => id
  refine this.trans_eq ?_
  rcases k with _ | k
  · simp [chain, tables]
  let e : (Slot (k + 1) q Q → Fin t) ≃ (Fin (k + 1) → Streams t q Q) :=
    (Equiv.curry ..).trans (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow ..)
  rw [← mean_chain _ q le_rfl, ← mean_unif_congr e, ← mean_comp (hps k.succ_pos)]; rfl
end Vrf.Hash.Walk
