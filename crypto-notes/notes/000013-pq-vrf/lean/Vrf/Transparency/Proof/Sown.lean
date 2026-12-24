import Vrf.Transparency.Proof.Alternating
import Vrf.Transparency.Proof.Many
import Vrf.Transparency.Statement.Intruder
/-! # One generation with planted labels, from its start on -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Function Vrf.Transparency.Random
open scoped ENNReal

section Tools
variable {Q α β γ σ τ : Type} {R : Q → Type}
/-- As `kernel`, for a program that makes at most `n` calls marked `o` and none marked `bad`. -/
theorem kernel_on {h : Host R σ} {h' : Host R τ} {o bad : Q → Bool} (K : σ → ℕ → PMF τ) (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (step : ∀ x s n, bad x = false → Inv s → ∀ ψ : R x → τ → ℝ≥0∞,
      mean (K s (n + (o x).toNat)) (fun t => mean (h' x t) fun r => ψ r.1 r.2) = mean (h x s) fun r => mean (K r.2 n) (ψ r.1))
    (p : Prog Q R α) (φ : α → ℝ≥0∞) : ∀ s n, Inv s → Law.Calls o p n → Law.Calls bad p 0 →
      mean (K s n) (fun t => out h' p t φ) = out h p s φ := by
  induction p with
  | ret a => intros; simp
  | draw l k ih =>
    intro s n i c b; simp only [out_draw]; rw [mean_comm]; exact mean_congr _ fun x hx => ih x s n i (c x hx) (b x hx)
  | ask x k ih =>
    intro s n i c b; simp only [out_ask]
    rw [← Nat.sub_add_cancel c.1, step x s _ (by simpa using b.1) i fun a t => out h' (k a) t φ]
    exact mean_congr _ fun r hr => ih r.1 r.2 _ (keep x s i r hr) (c.2 _) (by simpa using b.2 r.1)
/-- A list of independent draws. -/
def iid (l : PMF β) : ℕ → PMF (List β) | 0 => .pure [] | n + 1 => l.bind fun w => (iid l n).map (w :: ·)
theorem mean_cons [Fintype γ] [Nonempty γ] {n : ℕ} (g : (Fin (n + 1) → γ) → ℝ≥0∞) :
    mean (unif (Fin (n + 1) → γ)) g = mean (unif γ) fun a => mean (unif (Fin n → γ)) fun x => g (Fin.cons a x) := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ => γ), mean_unif_prod]; rfl
theorem mean_iid [Fintype γ] [Nonempty γ] (g : γ → β) (n : ℕ) (ψ : List β → ℝ≥0∞) :
    mean (unif (Fin n → γ)) (fun x => ψ (List.ofFn fun i => g (x i))) = mean (iid ((unif γ).map g) n) ψ := by
  induction n generalizing ψ with
  | zero => simp [iid]
  | succ n ih => simp only [mean_cons, iid, mean_bind, mean_map, ← ih, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
/-- Labels of some inputs are read from a uniform table that is drawn at the start. -/
theorem ro_early {X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [Nonempty γ] (e : X → Option ι)
    (inj : ∀ x x' i, e x = some i → e x' = some i → x = x') (T : Tab fun _ : X => γ) (x : X)
    (ψ : γ → (Tab fun _ : X => γ) → ℝ≥0∞) :
    mean (unif (ι → γ)) (fun f => mean (ro (fun _ => unif γ) x fun y => (T y).or ((e y).map f)) fun r => ψ r.1 r.2) =
      mean (ro (fun _ => unif γ) x T) fun r => mean (unif (ι → γ)) fun f => ψ r.1 fun y => (r.2 y).or ((e y).map f) := by
  rcases hT : T x with _ | v
  swap; · simp only [ro_some _ hT, fun f : ι → γ => ro_some (fun _ => unif γ) (T := fun y => (T y).or ((e y).map f)) (z := x)
      (v := v) (by simp [hT]), mean_pure]
  rcases he : e x with _ | i
  · simp only [ro_none _ hT, fun f : ι → γ => ro_none (fun _ => unif γ) (T := fun y => (T y).or ((e y).map f)) (z := x)
      (by simp [hT, he]), mean_map]
    rw [mean_comm]; refine mean_congr _ fun v _ => mean_congr _ fun f _ => congrArg _ (funext fun y => ?_)
    by_cases h : y = x <;> simp [h]
  · simp only [ro_none _ hT, fun f : ι → γ => ro_some (fun _ => unif γ) (T := fun y => (T y).or ((e y).map f)) (z := x)
      (v := f i) (by simp [hT, he]), mean_map, mean_pure]
    rw [Vrf.Ideal.mean_table_update i]
    refine mean_congr _ fun v _ => mean_congr _ fun f _ => congrArg₂ _ (by simp) (funext fun y => ?_)
    by_cases h : y = x
    · subst h; simp [hT, he]
    · rcases he' : e y with _ | i' <;> simp [h]
      rw [update_of_ne fun n : i' = i => h (inj _ _ _ (n ▸ he') he)]
theorem wide_early {G X U Y Pub Z ι : Type} {R : G → Type} {V : Z → Type} (ρ : (g : G) → PMF (R g)) (νX : X → PMF U)
    (ν : (z : Z) → PMF (V z)) [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y] (e : X → Option ι)
    (inj : ∀ x x' i, e x = some i → e x' = some i → x = x') (p : Pub) (D : Teller R X U Y Pub V α) (φ t) :
    out (fun c => lawWith (wide ρ νX ν (unif Y)) (reads p c)) D (t, fun _ => none) φ = mean (unif (ι → Y)) fun f =>
      out (fun c => lawWith (wide ρ νX ν (unif Y)) (reads p c)) D (t, fun y => (e y).map f) φ := by
  rw [← kernel (h' := fun (_ : Unit) c => lawWith (wide ρ νX ν (unif Y)) (reads p c)) (fun u => (unif (ι → Y)).map fun f =>
    ((), u.1, fun y => (u.2 y).or ((e y).map f))) (fun _ => True) (by simp) ?_ D φ _ trivial, mean_map]
  · simp
  rintro (c | _ | y) ⟨t, T⟩ - ψ <;> simp only [reads, lawWith_call, wide, mean_map, mean_lawWith_pure]
  · exact mean_comm ..
  · exact ro_early e inj T y fun v T => ψ v ((), t, T)
end Tools

namespace Alternating
variable {X Z Key S F α σ : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)) (j m : ℕ)
/-- The hashes of inputs and of planted values. -/
abbrev own (X F : Type) [Fintype F] [Nonempty F] : X ⊕ F → PMF F := Sum.elim (fun _ => unif F) .pure
abbrev Sown (X Z S F : Type) := (((Bool × S) ⊕ (Bool × S) × F) ⊕ X ⊕ F) ⊕ Z
/-- Generations are drawn from `l`. -/
def plants (l : (c : Plant F m) → PMF (c.Reply (m + 1))) : (c : Sown X Z S F ⊕ Plant F m) →
    Prog (Sown X Z S F) (Hashes (KeyHash S F) (X ⊕ F) F V) (Two (Hashes (KeyHash S F) (X ⊕ F) F V) (Plant.Reply (m + 1)) c)
  | .inl c => call c | .inr c => sample (l c)
abbrev marked : Tell (Sown X Z S F) (X ⊕ F) → Bool := fun | .pass (.inl (.inr _)) | .label _ => true | _ => false
/-- The common form, with the two programmed points kept out of the table. -/
def aside (p : Pub S F) (l : X ⊕ F → PMF (F × F)) : Host (Tell.Reply (X := X ⊕ F) (Hashes (KeyHash S F) (X ⊕ F) F V) F (Pub S F))
    ((Tab fun _ : X ⊕ F => F × F) × Tab (KeyHash S F) × Tab V)
  | .pass (.inl (.inl (.inl g))), u => if g = (p.odd, p.seed) then .pure (p.h, u) else mid keyLaw ν p l (.pass (.inl (.inl (.inl g)))) u
  | .pass (.inl (.inl (.inr g))), u =>
      if g = ((p.odd, p.seed), p.c) then .pure ((p.α, p.β), u) else mid keyLaw ν p l (.pass (.inl (.inl (.inr g)))) u
  | c, u => mid keyLaw ν p l c u
variable (D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop) (φ : Prop → ℝ≥0∞)
theorem aside_mid (s a z l M K W) : out (aside ν ⟨j.bodd, s, z.2, z.1, a.1, a.2⟩ l) D (M, K, W) φ =
    out (mid keyLaw ν ⟨j.bodd, s, z.2, z.1, a.1, a.2⟩ l) D (M, plant j s a z K, W) φ := by
  refine (abs (fun u => (u.1, plant j s a z u.2.1, u.2.2)) (fun _ => True) (by simp) ?_ D φ (M, K, W) trivial).symm
  rintro c ⟨M, K, W⟩ - ψ
  rcases c with (((c | c) | x) | c) | _ | x <;> simp only [aside, mid, mean_map, mean_pure]
  · split_ifs with e
    · subst e; rw [ro_some _ (by simp [plant]; rfl)]; simp
    · rw [mean_map]; exact set_step _ K _ _ (c := .inl c) (by simpa using e) (by simp) fun v K => ψ v (M, K, W)
  · split_ifs with e
    · subst e; rw [ro_some _ (by simp [plant]; rfl)]; simp
    · rw [mean_map]; exact set_step _ K _ _ (c := .inr c) (by simp) (by simpa using e) fun v K => ψ v (M, K, W)
theorem answer_mid (g : (c : Plant F m) → PMF (c.Reply (m + 1))) {l : PMF (F × F)} {lx : X ⊕ F → PMF (F × F)} (s a z lab f)
    (h₁ : ∀ x, lx (.inl x) = l.map (split j a)) (h₂ : ∀ u, ∀ r ∈ (lx (.inr u)).support, r.1 = u) {B : F → Prop} (M K XT W)
    (hM : (∀ u r, M (.inr u) = some r → r.1 = u) ∧ ∀ u, B u → M (.inr u) = some (u, lab u)) {n : ℕ} (c : Law.Calls marked D n)
    (b : Law.Calls (fun c => decide (∃ u, c = .label (.inr u) ∧ ¬ B u)) D 0) :
    mean (iid l n) (fun rest => out (under (hashes keyLaw (own X F) ν) fun c t =>
      (Begun.answer ⟨⟨j.bodd, s, z.2, z.1, a.1, a.2⟩, lab, f⟩ c t).via (plants m g)) D ((M ∘ .inl, rest), (K, XT), W) φ) =
    out (mid keyLaw ν ⟨j.bodd, s, z.2, z.1, a.1, a.2⟩ lx) D (M, plant j s a z K, W) φ := by
  rw [← aside_mid, ← kernel_on (fun u n => (iid l n).map fun rest => ((u.1 ∘ .inl, rest), (u.2.1, XT), u.2.2))
    (fun u => (∀ u' r, u.1 (.inr u') = some r → r.1 = u') ∧ ∀ u', B u' → u.1 (.inr u') = some (u', lab u')) ?_ ?_ D φ _ n hM c b, mean_map]
  · have row x (T : Tab fun _ : X ⊕ F => F × F) (i : (∀ u r, T (.inr u) = some r → r.1 = u) ∧ ∀ u, B u → T (.inr u) = some (u, lab u)) :
        ∀ r ∈ (ro lx x T).support, (∀ u r', r.2 (.inr u) = some r' → r'.1 = u) ∧ ∀ u, B u → r.2 (.inr u) = some (u, lab u) := by
      intro r hr
      rcases e : T x with _ | v
      · simp only [ro_none _ e, PMF.mem_support_map_iff] at hr
        obtain ⟨v, hv, rfl⟩ := hr
        refine ⟨fun u r' => ?_, fun u hu => by
          simpa [show .inr u ≠ x by rintro rfl; cases e.symm.trans (i.2 u hu)] using i.2 u hu⟩
        by_cases h : Sum.inr u = x
        · subst h; simp only [update_self, Option.some.injEq]; rintro rfl; exact h₂ u _ hv
        · simpa [h] using i.1 u r'
      · simp only [ro_some _ e, PMF.mem_support_pure_iff] at hr; subst hr; exact i
    rintro ((((c | c) | x) | c) | _ | x) u i r hr <;> simp only [aside, mid] at hr <;> (try split_ifs at hr) <;>
      simp only [PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr <;>
      first | (subst hr; exact i) | (obtain ⟨r, hr, rfl⟩ := hr; first | exact row _ _ i r hr | exact i)
  · rintro c ⟨M, K, W⟩ n nb i ψ
    have up {_ : DecidableEq (X ⊕ F)} (x : X) (v) : update M (.inl x) v ∘ Sum.inl = update (M ∘ .inl) x v := by
      funext y; by_cases h : y = x <;> simp [h]
    have up' {_ : DecidableEq (X ⊕ F)} (u : F) (v) : update M (.inr u) v ∘ Sum.inl = M ∘ .inl := by funext y; simp
    have row (x : X ⊕ F) (ψ : F × F → Rows X F → ℝ≥0∞) (hψ : ∀ u, x = .inr u → B u ∨ ∀ y y' t, ψ (u, y) t = ψ (u, y') t) :
        mean (iid l (n + 1)) (fun rest => ψ (Begun.row ⟨⟨j.bodd, s, z.2, z.1, a.1, a.2⟩, lab, f⟩ x (M ∘ .inl, rest)).1
          (Begun.row ⟨⟨j.bodd, s, z.2, z.1, a.1, a.2⟩, lab, f⟩ x (M ∘ .inl, rest)).2) =
        mean (ro lx x M) fun r => mean (iid l n) fun rest => ψ r.1 (r.2 ∘ .inl, rest) := by
      rcases e : M x with _ | v <;> rcases x with x | u <;>
        simp only [iid, mean_bind, mean_map, Begun.row, List.tail_cons, List.headD_cons, mean_const, comp_apply, e, Option.getD]
      · simp only [ro_none _ e, h₁, mean_map, up]; rfl
      · simp only [ro_none _ e, mean_map, up']
        refine ((mean_congr _ fun r hr => ?_).trans (mean_const ..)).symm
        obtain ⟨v, y⟩ := r; obtain rfl : u = v := (h₂ u _ hr).symm
        exact mean_congr _ fun _ _ => ((hψ u rfl).resolve_left fun b => by cases e.symm.trans (i.2 u b)) _ _ _
      · simp only [ro_some _ e, mean_pure]; rw [show update (M ∘ .inl) x (some v) = M ∘ .inl from update_eq_self_iff.2 e.symm]
      · simp only [ro_some _ e, mean_pure]
        obtain ⟨v, y⟩ := v; obtain rfl : u = v := (i.1 u _ e).symm
        exact (hψ u rfl).elim (fun b => by cases e.symm.trans (i.2 u b); rfl) fun h => mean_congr _ fun _ _ => h ..
    simp only [mean_map, mean_under]
    rcases c with (((c | c) | x) | c) | _ | x <;> simp only [Begun.answer, aside, mid, marked, Bool.toNat_false, Bool.toNat_true, add_zero]
    iterate 2
      split_ifs
      · simp
      · simp only [via_map, via_call, plants, mean_lawWith_map, lawWith_call, hashes, mean_map]; exact mean_comm ..
    · simp only [via_pure, mean_lawWith_pure, mean_map]
      exact row x (fun r t => ψ r.1 (t, (K, XT), W)) fun _ _ => .inr fun _ _ _ => rfl
    · simp only [via_map, via_call, plants, mean_lawWith_map, lawWith_call, hashes, mean_map]; exact mean_comm ..
    · simp
    · simp only [via_pure, mean_lawWith_pure, mean_map]
      exact row x (fun r t => ψ r.2 (t, (K, XT), W)) fun u e => .inl (by simpa [e] using nb)

/-! ## The start -/
def plantOf (T : List ((X ⊕ F) × F)) : Plant F m :=
  (j.bodd, if h : (T.map (·.2)).toFinset.card ≤ m then ⟨_, h⟩ else ⟨∅, by simp⟩)
def labOf {U : Finset F} (f : U → F) (u : F) : F := if h : u ∈ U then f ⟨u, h⟩ else 0
def Clash (T : List ((X ⊕ F) × F)) : Prop := ∃ r ∈ T, ∃ r' ∈ T, r.1 ≠ r'.1 ∧ r.2 = r'.2
def begun (l : List S) (T : List ((X ⊕ F) × F)) (s : S) (w : (plantOf j m T).Reply (m + 1)) : Begun S F × Rows X F :=
  (⟨⟨j.bodd, s, (w.2.2 0).2, (w.2.2 0).1, w.1.1, w.1.2⟩, labOf w.2.1, s ∈ l ∨ Clash T⟩,
    fun x => (T.find? (·.1 = .inl x)).map fun r => (r.2, labOf w.2.1 r.2), List.ofFn fun i : Fin m => w.2.2 i.succ)
abbrev strange (T : List ((X ⊕ F) × F)) (c : Tell (Sown X Z S F) (X ⊕ F)) : Bool :=
  decide (∃ u, c = .label (.inr u) ∧ .inr u ∉ T.map (·.1))
theorem begin_eq (l : List S) (T : List ((X ⊕ F) × F)) : begin (V := V) j m l T =
    sample (unif S) >>= fun s => call (Sum.inr (plantOf j m T)) >>= fun w => pure (begun j m l T s w) := rfl
/-- The lists of the reduction agree with the tables. -/
structure Tidy (l : List S) (T : List ((X ⊕ F) × F)) (K : Tab (KeyHash S F)) : Prop where
  same : ∀ r ∈ T, column T r.1 = some r.2
  own : ∀ u v, (.inr u, v) ∈ T → v = u
  fresh : ∀ b s, s ∉ l → K (.inl (b, s)) = none ∧ ∀ c, K (.inr ((b, s), c)) = none
theorem mem_of_column {β : Type} {T : List (X × β)} {x u} (h : column T x = some u) : (x, u) ∈ T := by
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some e
  exact (by simpa using this : r.1 = x) ▸ List.mem_of_find?_eq_some e
theorem mem_plantOf {T : List ((X ⊕ F) × F)} (h : T.length ≤ m) {r} (hr : r ∈ T) : r.2 ∈ (plantOf j m T).2.1 := by
  rw [plantOf, dif_pos ((List.toFinset_card_le _).trans (by simpa using h))]; exact List.mem_toFinset.2 (List.mem_map_of_mem hr)
theorem part_fst (f : F → F) (T : Tab fun _ : X => F) : part Prod.fst (part (fun u => (u, f u)) T) = T := by
  funext x; simp [part, comp_def]
theorem out_le_one {Q : Type} {R : Q → Type} (h : Host R σ) (p : Prog Q R Prop) (s : σ) : out h p s ind ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _

variable (g : (c : Plant F m) → PMF (c.Reply (m + 1))) {l : List S} {T : List ((X ⊕ F) × F)} {K : Tab (KeyHash S F)} (W : Tab V)
/-- The chance that the distinguisher accepts, from the start on. -/
def after (l : List S) (T : List ((X ⊕ F) × F)) (K : Tab (KeyHash S F)) (s : S) (w : (plantOf j m T).Reply (m + 1)) : ℝ≥0∞ :=
  out (under (hashes keyLaw (own X F) ν) fun c t => ((begun j m l T s w).1.answer c t).via (plants m g)) D
    ((begun j m l T s w).2, (K, column T), W) ind
variable (tidy : Tidy l T K) (len : T.length ≤ m) (c : Law.Calls marked D m)
  (b : Law.Calls (strange T) D 0)
include tidy c b
theorem after_mid {γ : Type} [Fintype γ] [Nonempty γ] (e : γ → F × F) {lx : X ⊕ F → PMF (F × F)} (s a f)
    (h₁ : ∀ x, lx (.inl x) = ((unif γ).map e).map (split j a)) (h₂ : ∀ u, ∀ r ∈ (lx (.inr u)).support, r.1 = u) :
    mean (unif (Fin (m + 1) → γ)) (fun x => after ν j m D g W l T K s (a, f, fun i => e (x i))) = mean (unif γ) fun z =>
      out (mid keyLaw ν ⟨j.bodd, s, (e z).2, (e z).1, a.1, a.2⟩ lx) D
        (part (fun u => (u, labOf f u)) (column T), plant j s a (e z) K, W) ind := by
  rw [mean_cons]; refine mean_congr _ fun z _ => ?_
  rw [← answer_mid ν j m D ind g s a (e z) (labOf f) (s ∈ l ∨ Clash T) h₁ h₂ _ K (column T) W ⟨fun u r h => ?_, fun u h => ?_⟩ c b,
    ← mean_iid]
  · refine mean_congr _ fun x _ => ?_
    simp only [after, begun, Fin.cons_zero, Fin.cons_succ]
    congr 3; funext x; simp only [part, column, comp_apply, Option.map_map]; congr!
  · obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact tidy.own _ _ (mem_of_column e)
  · obtain ⟨⟨_, v⟩, hr, rfl⟩ := List.mem_map.1 h
    cases tidy.own _ _ hr; exact congrArg (Option.map _) (tidy.same _ hr)
/-- A world at the start: for each seed, a chance that the reduction meets unless it fails. -/
def Starts (G : ℝ≥0∞) (A : S → ℝ≥0∞) (l : List S) (T : List ((X ⊕ F) × F)) : Prop :=
  ∃ G' : S → ℝ≥0∞, (∀ s, G' s ≤ 1) ∧ G = mean (unif S) G' ∧ ∀ s, ¬ (s ∈ l ∨ Clash T) → A s = G' s
include len
theorem start_real : Starts (out (hashes keyLaw (own X F) ν) (Prod.fst <$> D.serve ((labelling E).realHost j) none) ((K, column T), W) ind)
    (fun s => mean ((plantOf j m T).real E (m + 1)) (after ν j m D g W l T K s)) l T := by
  rw [real_early, out_seq, mean_left]
  conv => enter [1, 1, 2]; simp only [labelling]
  simp only [out_serve, mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure]
  refine ⟨_, fun s => ?_, mean_comm .., fun s n => ?_⟩
  · iterate 3 refine mean_le_one _ fun _ => ?_
    exact out_le_one ..
  have ⟨f₁, f₂⟩ := tidy.fresh j.bodd s fun h => n (.inl h)
  simp only [Plant.real, Bind.bind, Pure.pure, mean_bind, mean_pure]
  refine mean_congr _ fun k _ => ?_
  have := fun (a : Fˣ × F) f => after_mid ν j m D g W tidy c b (fun x => (x, E k x)) s a f
    (lx := fun x => (own X F x).map fun u => (u, label E ⟨j.bodd, k, a.1, a.2⟩ u)) (fun _ => (split_real E j k a).symm) (by simp)
  simp only [this]
  rw [mean_comm, ro_none _ f₁, mean_map]
  refine mean_congr _ fun x _ => ?_
  rw [ro_none _ (by simpa using f₂ _), mean_map]
  refine mean_congr _ fun a _ => ?_
  refine (keyed_from keyLaw (own X F) ν (labelling E) D ind (k, ⟨j.bodd, s, E k x, x, a.1, a.2⟩) _ _ _ fun y r h => ?_).symm.trans ?_
  · obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact dif_pos (mem_plantOf j m len (mem_of_column e))
  · rw [part_fst]; rfl
theorem start_ideal : Starts (out (hashes keyLaw (own X F) ν) (Prod.fst <$> D.serve ((labelling E).idealHost j) (none, []))
    ((K, column T), W) ind) (fun s => mean (unif _) (after ν j m D g W l T K s)) l T := by
  rw [ideal_early, out_seq, mean_left]
  simp only [out_serve, drawn_wide keyLaw (own X F) ν (labelling E) D ind (μ := unif F) fun _ _ => rfl]
  simp only [labelling, mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure]
  refine ⟨_, fun s => ?_, rfl, fun s n => ?_⟩
  · iterate 3 refine mean_le_one _ fun _ => ?_
    exact out_le_one ..
  have ⟨f₁, f₂⟩ := tidy.fresh j.bodd s fun h => n (.inl h)
  simp only [mean_unif_prod (α := Fˣ × F), mean_unif_prod (β := Fin (m + 1) → F × F)]
  have := fun a f => after_mid ν j m D g W tidy c b id s a f (lx := fun x => (own X F x).bind fun u => (unif F).map (u, ·))
    (fun _ => by rw [PMF.map_id, split_ideal, unif_prod]; rfl) (by simp)
  simp only [id] at this
  simp only [this, mean_unif_prod (α := F)]
  rw [ro_none _ f₁, mean_map]
  simp only [mean_comm (unif ((plantOf j m T).2.1 → F))]
  rw [mean_comm]
  refine mean_congr _ fun x _ => (mean_comm ..).trans (mean_congr _ fun y _ => ?_)
  rw [ro_none _ (by simpa using f₂ _), mean_map]
  refine mean_congr _ fun a _ => ?_
  let e (x : X ⊕ F) : Option (plantOf j m T).2.1 := (column T x).bind fun u => if h : u ∈ (plantOf j m T).2.1 then some ⟨u, h⟩ else none
  have inj x x' i (h : e x = some i) (h' : e x' = some i) : x = x' := by
    have val x (h : e x = some i) : (x, i.1) ∈ T := by
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> cases h; exact mem_of_column hu
    exact by_contra fun ne => n (.inr ⟨_, val x h, _, val x' h', ne, rfl⟩)
  rw [wide_early _ _ _ e inj]
  refine mean_congr _ fun f _ => ?_
  rw [← wide_mid, part_fst]; congr 2; funext y
  rcases h : column T y with _ | u
  · simp [part, e, h]
  · simp [part, e, h, labOf, mem_plantOf j m len (mem_of_column h)]
end Alternating
end Vrf.Transparency
