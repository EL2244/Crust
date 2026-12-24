import Common.Tools.Law
import Common.Tools.Product
/-! # Hosts on a hidden tape

A host whose answers are functions of a tape, drawn at the start, and of the record of earlier calls. A program sees the
tape only through the record, so bounds that hold for each fixed record hold for each program. -/
noncomputable section
namespace Vrf.Tape
open Classical Common Function Common.Subgaussian
open scoped ENNReal
variable {Q α σ Ω Ω' : Type} {R : Q → Type}

/-- The calls so far with their answers, the newest first. -/
abbrev Rec (R : Q → Type) := List ((x : Q) × R x)
/-- An answer for each record and call. -/
abbrev Host (R : Q → Type) := Rec R → (x : Q) → R x
/-- The run of a program against a host, with the whole record. -/
def run (h : Host R) (p : Prog Q R α) (l : Rec R) : PMF (α × Rec R) :=
  lawWith (fun x l => .pure (h l x, ⟨x, h l x⟩ :: l)) p l
/-- Each answer in the record is the host's. -/
def Fits (h : Host R) : Rec R → Prop
  | [] => True
  | e :: l => e.2 = h l e.1 ∧ Fits h l
/-- Some path of the program from the record l ends with the result a and the record l'. -/
def Leads : Prog Q R α → Rec R → α → Rec R → Prop
  | .ret b, l, a, l' => a = b ∧ l' = l
  | .draw _ k, l, a, l' => ∃ b, Leads (k b) l a l'
  | .ask x k, l, a, l' => ∃ r, Leads (k r) (⟨x, r⟩ :: l) a l'
/-- At some call of the record, made after the first n, the earlier record and the call meet B. -/
def Ever (B : Rec R → Q → Prop) (n : ℕ) : Rec R → Prop
  | [] => False
  | e :: l => n ≤ l.length ∧ B l e.1 ∨ Ever B n l

theorem mean_run_ret (h : Host R) (a : α) (l) (φ : α × Rec R → ℝ≥0∞) : mean (run h (.ret a) l) φ = φ (a, l) :=
  mean_pure _ _
theorem mean_run_draw (h : Host R) {β : Type} (d : PMF β) (k : β → Prog Q R α) (l) (φ : α × Rec R → ℝ≥0∞) :
    mean (run h (.draw d k) l) φ = mean d fun b => mean (run h (k b) l) φ := mean_bind _ _ _
theorem run_ask (h : Host R) (x : Q) (k : R x → Prog Q R α) (l) :
    run h (.ask x k) l = run h (k (h l x)) (⟨x, h l x⟩ :: l) := PMF.pure_bind _ _
theorem mean_tsum {ι : Type} (μ : PMF Ω) (g : ι → Ω → ℝ≥0∞) : mean μ (fun ω => ∑' i, g i ω) = ∑' i, mean μ (g i) := by
  unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem split (h : Host R) (l : Rec R) (x : Q) (F : R x → ℝ≥0∞) :
    ind (Fits h l) * F (h l x) = ∑' r, ind (Fits h (⟨x, r⟩ :: l)) * F r := by
  rw [tsum_eq_single (h l x) fun r hr => by rw [ind_neg (fun e => hr e.1), zero_mul]]
  exact congrArg (· * _) (ind_congr ⟨fun e => ⟨rfl, e⟩, fun e => e.2⟩)

theorem views_from (μ : PMF Ω) (μ' : PMF Ω') (h : Ω → Host R) (h' : Ω' → Host R) (φ : Ω → α × Rec R → ℝ≥0∞)
    (φ' : Ω' → α × Rec R → ℝ≥0∞) (p : Prog Q R α) (l : Rec R)
    (H : ∀ a l', Leads p l a l' → mean μ (fun ω => ind (Fits (h ω) l') * φ ω (a, l')) ≤
      mean μ' fun ω => ind (Fits (h' ω) l') * φ' ω (a, l')) :
    mean μ (fun ω => ind (Fits (h ω) l) * mean (run (h ω) p l) (φ ω)) ≤
      mean μ' fun ω => ind (Fits (h' ω) l) * mean (run (h' ω) p l) (φ' ω) := by
  induction p generalizing l with
  | ret a => simpa only [mean_run_ret] using H a l ⟨rfl, rfl⟩
  | draw d k ih =>
    simp only [mean_run_draw, ← mean_mul]
    rw [mean_comm μ, mean_comm μ']
    refine mean_mono _ fun b _ => ?_
    simpa only [mean_mul] using ih b l fun a l' e => H a l' ⟨b, e⟩
  | ask x k ih =>
    simp only [run_ask]
    rw [funext fun ω => split (h ω) l x fun r => mean (run (h ω) (k r) (⟨x, r⟩ :: l)) (φ ω),
      funext fun ω => split (h' ω) l x fun r => mean (run (h' ω) (k r) (⟨x, r⟩ :: l)) (φ' ω), mean_tsum, mean_tsum]
    exact ENNReal.tsum_le_tsum fun r => ih r _ fun a l' e => H a l' ⟨r, e⟩

/-- **Views.** An inequality between two systems that holds at each record which the program can reach holds for its runs. -/
theorem views (μ : PMF Ω) (μ' : PMF Ω') (h : Ω → Host R) (h' : Ω' → Host R) (φ : Ω → α × Rec R → ℝ≥0∞)
    (φ' : Ω' → α × Rec R → ℝ≥0∞) (p : Prog Q R α)
    (H : ∀ a l, Leads p [] a l → mean μ (fun ω => ind (Fits (h ω) l) * φ ω (a, l)) ≤
      mean μ' fun ω => ind (Fits (h' ω) l) * φ' ω (a, l)) :
    mean μ (fun ω => mean (run (h ω) p []) (φ ω)) ≤ mean μ' fun ω => mean (run (h' ω) p []) (φ' ω) := by
  simpa [Fits, ind] using views_from μ μ' h h' φ φ' p [] H

/-- A fact about the tape that has a share at most ε among the tapes that fit each record has chance at most ε. -/
theorem share (μ : PMF Ω) (h : Ω → Host R) (φ : Ω → α × Rec R → ℝ≥0∞) (p : Prog Q R α) (ε : ℝ≥0∞)
    (H : ∀ a l, Leads p [] a l → mean μ (fun ω => ind (Fits (h ω) l) * φ ω (a, l)) ≤ ε * mean μ fun ω => ind (Fits (h ω) l)) :
    mean μ (fun ω => mean (run (h ω) p []) (φ ω)) ≤ ε := by
  simpa using views μ μ h h φ (fun _ _ => ε) p fun a l e => by simpa only [mean_mul_const, mul_comm ε] using H a l e

theorem Leads.suffix {p : Prog Q R α} {l a l'} (e : Leads p l a l') : l <:+ l' := by
  induction p generalizing l with
  | ret b => exact e.2 ▸ List.suffix_refl _
  | draw d k ih => exact e.elim fun b => ih b
  | ask x k ih => exact e.elim fun r e => (List.suffix_cons _ _).trans (ih r e)
theorem Leads.count {c : Q → Bool} {p : Prog Q R α} {n l a l'} (hp : p.Calls c n) (e : Leads p l a l') :
    l'.countP (c ·.1) ≤ l.countP (c ·.1) + n := by
  induction p generalizing l n with
  | ret b => rw [e.2]; omega
  | draw d k ih => exact e.elim fun b e => ih b (hp b) e
  | ask x k ih =>
    obtain ⟨r, e⟩ := e
    have := ih r (hp.2 r) e
    have h1 := hp.1
    rw [List.countP_cons] at this
    cases hc : c x <;> simp [hc] at this h1 ⊢ <;> omega
theorem mem_run {h : Host R} {p : Prog Q R α} {l} {u} (e : u ∈ (run h p l).support) (f : Fits h l) :
    Leads p l u.1 u.2 ∧ Fits h u.2 := by
  induction p generalizing l with
  | ret b => obtain rfl : u = (b, l) := by simpa [run, lawWith] using e
             exact ⟨⟨rfl, rfl⟩, f⟩
  | draw d k ih =>
    obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
    exact (ih b e f).imp_left fun e => ⟨b, e⟩
  | ask x k ih => rw [run_ask] at e; exact (ih _ e ⟨rfl, f⟩).imp_left fun e => ⟨_, e⟩

theorem ever_cons {B : Rec R → Q → Prop} {l l' : Rec R} {e} (s : e :: l <:+ l') (E : Ever B l.length l') :
    B l e.1 ∨ Ever B (l.length + 1) l' := by
  induction l' with
  | nil => exact E.elim
  | cons e' l' ih =>
    rcases List.suffix_cons_iff.1 s with s | s
    · obtain ⟨rfl, rfl⟩ := List.cons.inj s
      rcases E with E | E
      · exact .inl E.2
      · exfalso; clear ih s
        have : ∀ (m : Rec R) n, m.length ≤ n → ¬ Ever B n m := fun m => by
          induction m with
          | nil => exact fun _ _ => id
          | cons a m ih => exact fun n hn E => E.elim (fun E => by have := E.1; simp at hn; omega) (ih n (by simp at hn; omega))
        exact this l _ le_rfl E
    · rcases E with E | E
      · exact .inr (.inl ⟨s.length_le, E.2⟩)
      · exact (ih s E).imp_right .inr
theorem not_ever_self (B : Rec R → Q → Prop) (m : Rec R) (n : ℕ) (hn : m.length ≤ n) : ¬ Ever B n m := by
  induction m with
  | nil => exact id
  | cons a m ih => exact fun E => E.elim (fun E => by have := E.1; simp at hn; omega) (ih (by simp at hn; omega))
theorem ever_iff {B : Rec R → Q → Prop} {l : Rec R} : Ever B 0 l ↔ ∃ e l', e :: l' <:+ l ∧ B l' e.1 := by
  induction l with
  | nil => simp [Ever]
  | cons a l ih =>
    simp only [Ever, zero_le, true_and, ih, List.suffix_cons_iff]
    refine ⟨fun E => E.elim (fun b => ⟨a, l, .inl rfl, b⟩) fun ⟨e, l', s, b⟩ => ⟨e, l', .inr s, b⟩, fun ⟨e, l', s, b⟩ => ?_⟩
    rcases s with s | s
    · obtain ⟨rfl, rfl⟩ := List.cons.inj s; exact .inl b
    · exact .inr ⟨e, l', s, b⟩

theorem guess_from (μ : PMF Ω) (h : Ω → Host R) (B : Ω → Rec R → Q → Prop) (c : Q → Bool) (ε : ℝ≥0∞)
    (hc : ∀ ω l x, B ω l x → c x)
    (H : ∀ l x, c x → mean μ (fun ω => ind (Fits (h ω) l) * ind (B ω l x)) ≤ ε * mean μ fun ω => ind (Fits (h ω) l))
    (p : Prog Q R α) (n : ℕ) (hp : Law.Calls c p n) (l : Rec R) :
    mean μ (fun ω => ind (Fits (h ω) l) * mean (run (h ω) p l) fun u => ind (Ever (B ω) l.length u.2)) ≤
      n * ε * mean μ fun ω => ind (Fits (h ω) l) := by
  induction p generalizing l n with
  | ret a => simp [mean_run_ret, ind_neg (not_ever_self _ l _ le_rfl)]
  | draw d k ih =>
    simp only [mean_run_draw, ← mean_mul]
    rw [mean_comm μ]
    refine mean_le _ fun b hb => ?_
    simpa only [mean_mul] using ih b n (hp b hb) l
  | ask x k ih =>
    have step : ∀ ω, ind (Fits (h ω) l) * mean (run (h ω) (.ask x k) l) (fun u => ind (Ever (B ω) l.length u.2)) ≤
        ind (Fits (h ω) l) * ind (B ω l x) + ∑' r, ind (Fits (h ω) (⟨x, r⟩ :: l)) *
          mean (run (h ω) (k r) (⟨x, r⟩ :: l)) fun u => ind (Ever (B ω) (l.length + 1) u.2) := fun ω => by
      rw [← split (h ω) l x (fun r => mean (run (h ω) (k r) (⟨x, r⟩ :: l)) _), ← mul_add, run_ask]
      by_cases f : Fits (h ω) l
      · refine mul_le_mul_right ?_ _
        rw [add_comm, ← mean_add_const]
        refine mean_mono _ fun u hu => ?_
        rw [add_comm]
        exact (ind_mono (ever_cons (mem_run hu ⟨rfl, f⟩).1.suffix)).trans (ind_or_le _ _)
      · simp [ind_neg f]
    refine (mean_mono μ fun ω _ => step ω).trans ?_
    rw [mean_add, mean_tsum]
    have tot : ∑' r, mean μ (fun ω => ind (Fits (h ω) (⟨x, r⟩ :: l))) = mean μ fun ω => ind (Fits (h ω) l) := by
      rw [← mean_tsum]; congr 1; funext ω; simpa using (split (h ω) l x fun _ => 1).symm
    have rest := ENNReal.tsum_le_tsum fun r => ih r _ (hp.2 r) (⟨x, r⟩ :: l)
    rw [ENNReal.tsum_mul_left, tot] at rest
    have h1 := hp.1
    cases hx : c x
    · have : ∀ ω, ind (B ω l x) = 0 := fun ω => ind_neg fun b => by simpa [hx] using hc ω l x b
      simp only [this, mul_zero, mean_const, zero_add]
      simpa [hx] using rest
    · simp only [hx, Bool.toNat_true] at h1 rest
      refine (add_le_add (H l x hx) rest).trans_eq ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- **Guessing.** If a marked call meets B on a share at most ε of the tapes that fit the record before it, then a program
with n marked calls makes such a call with chance at most n ε. -/
theorem guess (μ : PMF Ω) (h : Ω → Host R) (B : Ω → Rec R → Q → Prop) (c : Q → Bool) (ε : ℝ≥0∞)
    (hc : ∀ ω l x, B ω l x → c x)
    (H : ∀ l x, c x → mean μ (fun ω => ind (Fits (h ω) l) * ind (B ω l x)) ≤ ε * mean μ fun ω => ind (Fits (h ω) l))
    (p : Prog Q R α) (n : ℕ) (hp : Law.Calls c p n) :
    mean μ (fun ω => mean (run (h ω) p []) fun u => ind (Ever (B ω) 0 u.2)) ≤ n * ε := by
  simpa [Fits, ind] using guess_from μ h B c ε hc H p n hp []

theorem until_from (h h' : Host R) (B : Rec R → Q → Prop) (H : ∀ l x, Fits h' l → ¬ B l x → h l x = h' l x)
    (p : Prog Q R α) (l : Rec R) (f : Fits h' l) (φ : α × Rec R → ℝ≥0∞) :
    mean (run h p l) (fun u => ind (¬ Ever B l.length u.2) * φ u) =
      mean (run h' p l) fun u => ind (¬ Ever B l.length u.2) * φ u := by
  induction p generalizing l φ with
  | ret a => rfl
  | draw d k ih => simp only [mean_run_draw, fun b => ih b l f]
  | ask x k ih =>
    have grow : ∀ (g : Host R) (q : Prog Q R α) (m : Rec R) u, u ∈ (run g q m).support → m <:+ u.2 := fun g q m u hu => by
      induction q generalizing m with
      | ret b => obtain rfl : u = (b, m) := by simpa [run, lawWith] using hu
                 exact List.suffix_refl _
      | draw d k ih => obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu; exact ih b _ e
      | ask x k ih => rw [run_ask] at hu; exact (List.suffix_cons _ _).trans (ih _ _ hu)
    have up : ∀ (m : Rec R) r, ⟨x, r⟩ :: l <:+ m → (B l x ∨ Ever B (l.length + 1) m) → Ever B l.length m := fun m r s E => by
      induction m with
      | nil => simp at s
      | cons e m ih =>
        rcases List.suffix_cons_iff.1 s with s | s
        · obtain ⟨rfl, rfl⟩ := List.cons.inj s
          exact E.elim (fun b => .inl ⟨le_rfl, b⟩) fun E => (not_ever_self _ _ _ (by simp) E).elim
        · rcases E with b | E | E
          · exact .inr (ih s (.inl b))
          · exact .inl ⟨by omega, E.2⟩
          · exact .inr (ih s (.inr E))
    simp only [run_ask]
    by_cases b : B l x
    · rw [mean_congr _ (g' := fun _ => 0) fun u hu => by rw [ind_neg (not_not.2 (up _ _ (grow _ _ _ u hu) (.inl b))), zero_mul],
        mean_congr (run h' _ _) (g' := fun _ => 0) fun u hu => by
          rw [ind_neg (not_not.2 (up _ _ (grow _ _ _ u hu) (.inl b))), zero_mul]]
      simp
    · rw [H l x f b]
      have e : ∀ g : Host R, mean (run g (k (h' l x)) (⟨x, h' l x⟩ :: l)) (fun u => ind (¬ Ever B l.length u.2) * φ u) =
          mean (run g (k (h' l x)) (⟨x, h' l x⟩ :: l)) fun u => ind (¬ Ever B (l.length + 1) u.2) * φ u := fun g =>
        mean_congr _ fun u hu => congrArg (· * _) (ind_congr (not_congr
          ⟨fun E => (ever_cons (grow _ _ _ u hu) E).resolve_left b, fun E => up _ _ (grow _ _ _ u hu) (.inr E)⟩))
      rw [e, e]; exact ih _ (⟨x, h' l x⟩ :: l) ⟨rfl, f⟩ φ

/-- **Equal until bad.** Two hosts that answer alike except at calls that meet B give one law to the runs with no such call. -/
theorem until_bad (h h' : Host R) (B : Rec R → Q → Prop) (H : ∀ l x, Fits h' l → ¬ B l x → h l x = h' l x)
    (p : Prog Q R α) (φ : α × Rec R → ℝ≥0∞) :
    mean (run h p []) (fun u => ind (¬ Ever B 0 u.2) * φ u) = mean (run h' p []) fun u => ind (¬ Ever B 0 u.2) * φ u :=
  until_from h h' B H p [] trivial φ
theorem until_le (h h' : Host R) (B : Rec R → Q → Prop) (H : ∀ l x, Fits h' l → ¬ B l x → h l x = h' l x)
    (p : Prog Q R α) (φ : α × Rec R → ℝ≥0∞) (h1 : ∀ u, φ u ≤ 1) :
    mean (run h p []) φ ≤ mean (run h' p []) φ + mean (run h' p []) fun u => ind (Ever B 0 u.2) := by
  have bad : mean (run h p []) (fun u => ind (Ever B 0 u.2)) = mean (run h' p []) fun u => ind (Ever B 0 u.2) := by
    have e := until_bad h h' B H p fun _ => 1
    simp only [mul_one] at e
    have a := mean_ind_add_not (run h p []) fun u => Ever B 0 u.2
    have b := mean_ind_add_not (run h' p []) fun u => Ever B 0 u.2
    rw [e, ← b] at a
    exact (ENNReal.add_left_inj (mean_ind_ne_top _ _)).1 a
  calc mean (run h p []) φ ≤ mean (run h p []) fun u => ind (¬ Ever B 0 u.2) * φ u + ind (Ever B 0 u.2) :=
        mean_mono _ fun u _ => by
          by_cases E : Ever B 0 u.2
          · rw [ind_pos E]; exact (h1 u).trans le_add_self
          · simp [ind_pos E, ind_neg E]
    _ ≤ _ := by
        rw [mean_add, until_bad h h' B H, bad]
        exact add_le_add (mean_mono _ fun u _ => mul_le_of_le_one_left' (ind_le_one _)) le_rfl

/-! ## From hosts with a state and from random oracles -/
/-- The state of a host with no draws after a record of calls. -/
def state (g : (x : Q) → σ → R x × σ) (s : σ) : Rec R → σ
  | [] => s
  | e :: l => (g e.1 (state g s l)).2
theorem lawWith_state_from (g : (x : Q) → σ → R x × σ) (s : σ) (p : Prog Q R α) (l : Rec R) :
    lawWith (fun x t => .pure (g x t)) p (state g s l) =
      (run (fun l x => (g x (state g s l)).1) p l).map fun u => (u.1, state g s u.2) := by
  induction p generalizing l with
  | ret a => simp [run, lawWith, PMF.pure_map]
  | draw d k ih => simp only [run, lawWith, PMF.map_bind] at ih ⊢; exact congrArg _ (funext fun b => ih b l)
  | ask x k ih => rw [run_ask, ← ih]; exact PMF.pure_bind _ _
theorem lawWith_state (g : (x : Q) → σ → R x × σ) (s : σ) (p : Prog Q R α) :
    lawWith (fun x t => .pure (g x t)) p s = (run (fun l x => (g x (state g s l)).1) p []).map fun u => (u.1, state g s u.2) :=
  lawWith_state_from g s p []

variable {Z : Type} {V : Z → Type} [Fintype Z]
theorem pi_update (ν : (z : Z) → PMF (V z)) (z : Z) (F : ((z : Z) → V z) → ℝ≥0∞) :
    mean (pi ν) F = mean (ν z) fun v => mean (pi ν) fun g => F (update g z v) := by
  have one (v : V z) : (pi ν).map (update · z v) = pi (update ν z (.pure v)) := by
    have := pi_map ν (update (β := fun k => V k → V k) (fun _ => id) z fun _ => v)
    rw [show (fun (y : (z : Z) → V z) => update y z v) = fun y k => update (β := fun k => V k → V k) (fun _ => id) z (fun _ => v) k (y k) from
      funext fun y => funext fun k => by by_cases e : k = z <;> [(subst e; simp); simp [update_of_ne e]], ← this]
    congr 1; funext k
    by_cases e : k = z
    · subst e; simp only [update_self]; exact PMF.map_const _ _
    · simp [update_of_ne e, PMF.map_id]
  have : pi ν = (ν z).bind fun v => (pi ν).map (update · z v) := by
    ext g
    simp only [one, PMF.bind_apply, pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z), update_self]
    rw [tsum_eq_single (g z) fun v hv => by simp [PMF.pure_apply, Ne.symm hv]]
    simp only [PMF.pure_apply, if_true, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
  conv_lhs => rw [this]
  simp
theorem lazy_from (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lazy ν p T) φ = mean (pi ν) fun g => mean (fixed (fun z => (T z).getD (g z)) p) φ := by
  induction p generalizing T with
  | ret a => simp [lazy, fixed]
  | draw d k ih => simp only [lazy, fixed, mean_bind, ih]; exact mean_comm _ _ _
  | ask z k ih =>
    cases hT : T z with
    | some v => simp only [lazy, fixed, hT, Option.getD_some, ih]
    | none =>
      simp only [lazy, fixed, hT, Option.getD_none, mean_bind, ih]
      rw [pi_update ν z]
      refine congrArg _ (funext fun v => congrArg _ (funext fun g => ?_))
      rw [update_self]
      congr 2; funext y
      by_cases e : y = z
      · subst e; simp [hT]
      · simp [update_of_ne e]
/-- Random oracles on finitely many points are tables drawn whole. -/
theorem lazy_eq_pi (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) :
    lazy ν p (fun _ => none) = (pi ν).bind fun g => fixed g p :=
  ext_mean fun φ => by simpa using lazy_from ν p (fun _ => none) φ
end Vrf.Tape
