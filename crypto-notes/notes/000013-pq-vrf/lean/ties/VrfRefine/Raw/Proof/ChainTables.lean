import VrfRefine.Raw.Statement.Chain
import Vrf.Math.Handles
import Vrf.Math.Early
/-! # Chains: tables of strings, heads drawn late, and the bad event -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function Vrf.Core Vrf.Handles Vrf.Early
open scoped ENNReal
variable {S U P D B α : Type} {m n : ℕ} (β : PMF B)

abbrev Strs (S B : Type) := Tab fun _ : S => B
/-- The random oracle on strings. -/
abbrev hash : Host (fun _ : S => B) (Strs S B) := ro fun _ => β

theorem row_new {f : Fin n → S} (inj : Injective f) {T : Strs S B} (new : ∀ i, T (f i) = none)
    {F : (Fin n → B) × Strs S B → ℝ≥0∞} {G : (Fin n → B) → ℝ≥0∞}
    (h : ∀ w T', (∀ i, T' (f i) = some (w i)) → (∀ s, (∀ i, f i ≠ s) → T' s = T s) → F (w, T') ≤ G w) :
    mean (lawWith (hash β) (each n fun i => call (f i)) T) F ≤ mean (each n fun _ => β) G := by
  induction n generalizing T with
  | zero => simpa [each_zero] using h _ T nofun fun _ _ => rfl
  | succ n ih =>
    simp only [each_succ, lawWith_call, mean_lawWith_seq, mean_lawWith_pure, mean_ro_none _ (new 0), mean_bind', mean_pure']
    have ne (i : Fin n) : f i.succ ≠ f 0 := fun e => (Fin.succ_ne_zero i) (inj e)
    refine mean_mono _ fun a _ => ih (f := fun i => f i.succ) (inj.comp (Fin.succ_injective n)) (fun i => (setAt_ne _ _ (ne i)).trans (new _))
      fun w T' h₁ h₂ => h (Fin.cons a w) _ (Fin.cases ((h₂ _ ne).trans (setAt_self ..)) h₁) fun s hs =>
        (h₂ s fun i => hs _).trans (setAt_ne _ _ (hs 0).symm)
theorem row_old {f : Fin n → S} {T : Strs S B} {w : Fin n → B} (old : ∀ i, T (f i) = some (w i)) (F) :
    mean (lawWith (hash β) (each n fun i => call (f i)) T) F = F (w, T) := by
  induction n with
  | zero => simp [each_zero, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    simp only [each_succ, lawWith_call, mean_lawWith_seq, mean_lawWith_pure, mean_ro_some _ (old 0)]
    rw [ih (w := Fin.tail w) fun i => old i.succ, Fin.cons_self_tail]
theorem mem_hash {s : S} {Z : Strs S B} {r} (hr : r ∈ (hash β s Z).support) :
    r.2 = Z ∧ Z s = some r.1 ∨ r.2 = setAt Z s r.1 ∧ Z s = none := by
  rcases h : Z s with _ | v
  · rw [hash, ro_none _ h, PMF.mem_support_map_iff] at hr; obtain ⟨v, -, rfl⟩ := hr; exact .inr ⟨rfl, rfl⟩
  · rw [hash, ro_some _ h, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
theorem setAt_keeps {Z : Strs S B} {s s' : S} {v w : B} (new : Z s = none) (h : Z s' = some w) : setAt Z s v s' = some w :=
  (setAt_ne _ _ fun e => by rw [e, new] at h; cases h).trans h
theorem setAt_some {Z : Strs S B} {s s' : S} {v w : B} (h : setAt Z s v s' = some w) : s' = s ∧ w = v ∨ s' ≠ s ∧ Z s' = some w := by
  by_cases e : s' = s
  · subst e; rw [setAt_self] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨e, (setAt_ne _ _ e).symm.trans h⟩

variable (c : Chain S U P D B m)
/-- The heads of the listed points are drawn. -/
def fill : List U → Strs S B → PMF (Strs S B)
  | [], Z => .pure Z
  | u :: l, Z => (fill l Z).bind fun Z' => (hash β (c.head u) Z').map Prod.snd
theorem mean_fill_cons (u l Z ψ) : mean (fill β c (u :: l) Z) ψ =
    mean (fill β c l Z) fun Z' => mean (hash β (c.head u) Z') fun r => ψ r.2 := by simp only [fill, mean_bind, mean_map]
theorem fill_swap (s : S) (l Z) (ψ : B → Strs S B → ℝ≥0∞) : mean (fill β c l Z) (fun Z' => mean (hash β s Z') fun r => ψ r.1 r.2) =
    mean (hash β s Z) fun r => mean (fill β c l r.2) (ψ r.1) := by
  induction l generalizing ψ with
  | nil => simp [fill]
  | cons u l ih =>
    simp only [mean_fill_cons]
    rw [← ih fun v Z' => mean (hash β (c.head u) Z') fun r => ψ v r.2]
    exact mean_congr _ fun Z' _ => commutes_ro _ (c.head u) s Z' fun _ => ψ
theorem fill_silent (p : Prog S (fun _ => B) α) (φ l Z) : mean (fill β c l Z) (fun Z' => out (hash β) p Z' φ) = out (hash β) p Z φ := by
  induction l with
  | nil => simp [fill]
  | cons u l ih =>
    rw [mean_fill_cons, ← ih]
    refine mean_congr _ fun Z' _ => ?_
    simpa only [lawWith_call] using (commutes_ro _).silent (call (c.head u)) p φ Z'
theorem fill_ind {I : List U → Strs S B → Prop} {Z} (h₀ : I [] Z)
    (h : ∀ u l Z', I l Z' → ∀ r ∈ (hash β (c.head u) Z').support, I (u :: l) r.2) (l) : ∀ Z' ∈ (fill β c l Z).support, I l Z' := by
  induction l with
  | nil => simpa [fill] using h₀
  | cons u l ih =>
    simp only [fill, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    rintro _ ⟨Z', h', r, hr, rfl⟩; exact h u l Z' (ih Z' h') r hr
theorem fill_has (l Z) : ∀ Z' ∈ (fill β c l Z).support, ∀ u ∈ l, ∃ v, Z' (c.head u) = some v := by
  refine fill_ind β c (I := fun l Z' => ∀ u ∈ l, ∃ v, Z' (c.head u) = some v) nofun (fun u l Z' h r hr u' hu => ?_) l
  rcases mem_hash β hr with ⟨e, o⟩ | ⟨e, o⟩ <;> rw [e] <;> rcases List.mem_cons.1 hu with rfl | hu
  exacts [⟨_, o⟩, h _ hu, ⟨_, setAt_self ..⟩, (h _ hu).imp fun _ => setAt_keeps o]

/-- The point u has a head with the seed d. -/
def Has (Z : Strs S B) (u : U) (d : D) : Prop := ∃ v, Z (c.head u) = some v ∧ c.seed v = d
def Laned (Z : Strs S B) (d : D) : Prop := ∃ i w, Z (c.lane (d, i)) = some w
/-- A seed repeats, or a lane of a seed was answered in private. -/
def Bad (Z : Strs S B) : Prop := ∃ u d, Has c Z u d ∧ ((∃ u', u' ≠ u ∧ Has c Z u' d) ∨ Laned c Z d)
def seeds (Z : Strs S B) : ℕ∞ := {d | (∃ u, Has c Z u d) ∨ Laned c Z d}.encard
/-- Every string has one role. -/
structure Roles : Prop where
  (head : Injective c.head) (lane : Injective c.lane) (plain : Injective c.plain)
  (hl : ∀ u y, c.head u ≠ c.lane y) (hp : ∀ u y, c.head u ≠ c.plain y) (lp : ∀ x y, c.lane x ≠ c.plain y)
variable {c β}
theorem roles {γ} (h : c.Sound β γ) : Roles c :=
  ⟨fun a b e => Sum.inl.inj (h.1 (a₁ := .inl a) (a₂ := .inl b) e),
   fun a b e => Sum.inl.inj (Sum.inr.inj (h.1 (a₁ := .inr (.inl a)) (a₂ := .inr (.inl b)) e)),
   fun a b e => Sum.inr.inj (Sum.inr.inj (h.1 (a₁ := .inr (.inr a)) (a₂ := .inr (.inr b)) e)),
   fun a b e => (nomatch h.1 (a₁ := .inl a) (a₂ := .inr (.inl b)) e),
   fun a b e => (nomatch h.1 (a₁ := .inl a) (a₂ := .inr (.inr b)) e),
   fun a b e => nomatch h.1 (a₁ := .inr (.inl a)) (a₂ := .inr (.inr b)) e⟩
variable {Z : Strs S B} {s : S} {v : B} {u : U} {d : D}
theorem Has.keeps (new : Z s = none) (h : Has c Z u d) : Has c (setAt Z s v) u d := h.imp fun _ e => ⟨setAt_keeps new e.1, e.2⟩
theorem Laned.keeps (new : Z s = none) (h : Laned c Z d) : Laned c (setAt Z s v) d := h.imp fun _ e => e.imp fun _ => setAt_keeps new
theorem Has.cases (h : Has c (setAt Z s v) u d) : c.head u = s ∧ c.seed v = d ∨ Has c Z u d := by
  obtain ⟨w, h, e⟩ := h
  rcases setAt_some h with ⟨a, rfl⟩ | ⟨-, a⟩; exacts [.inl ⟨a, e⟩, .inr ⟨w, a, e⟩]
theorem Laned.cases (h : Laned c (setAt Z s v) d) : (∃ i, c.lane (d, i) = s) ∨ Laned c Z d := by
  obtain ⟨i, w, h⟩ := h
  rcases setAt_some h with ⟨a, rfl⟩ | ⟨-, a⟩; exacts [.inl ⟨i, a⟩, .inr ⟨i, w, a⟩]
theorem Bad.keeps (h : Bad c Z) {r} (hr : r ∈ (hash β s Z).support) : Bad c r.2 := by
  rcases mem_hash β hr with ⟨e, -⟩ | ⟨e, o⟩ <;> rw [e]; · exact h
  obtain ⟨u, d, h, k⟩ := h
  exact ⟨u, d, h.keeps o, k.imp (.imp fun _ e => ⟨e.1, e.2.keeps o⟩) (.keeps o)⟩
theorem seeds_step (R : Roles c) {r} (hr : r ∈ (hash β s Z).support) : seeds c r.2 ≤ seeds c Z + 1 := by
  rcases mem_hash β hr with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]; · exact le_self_add
  let N := {d | (∃ u, c.head u = s ∧ c.seed r.1 = d) ∨ ∃ i, c.lane (d, i) = s}
  have one : N.encard ≤ 1 := Set.encard_le_one_iff.2 (by
    rintro a b (⟨u, h, e⟩ | ⟨i, h⟩) (⟨u', h', e'⟩ | ⟨i', h'⟩)
    exacts [e.symm.trans e', (R.hl _ _ (h.trans h'.symm)).elim, (R.hl _ _ (h'.trans h.symm)).elim,
      congrArg Prod.fst (R.lane (h.trans h'.symm))])
  refine (Set.encard_le_encard ?_).trans ((Set.encard_union_le _ N).trans (add_le_add_right one _))
  rintro d (⟨u, h⟩ | h)
  exacts [h.cases.elim (fun e => .inr (.inl ⟨u, e⟩)) fun e => .inl (.inl ⟨u, e⟩), h.cases.elim (fun e => .inr (.inr e)) fun e => .inl (.inr e)]
theorem seeds_fill (R : Roles c) (l Z) : ∀ Z' ∈ (fill β c l Z).support, seeds c Z' ≤ seeds c Z + l.length :=
  fill_ind β c (I := fun l Z' => seeds c Z' ≤ seeds c Z + l.length) le_self_add
    (fun _ _ _ h _ hr => (seeds_step R hr).trans (by rw [List.length_cons, Nat.cast_succ, ← add_assoc]; gcongr)) l

variable {g : ℝ≥0∞} (R : Roles c) (sp : ∀ d, β.map c.seed d ≤ g)
include R sp
/-- A new head is bad only if its seed is among those in the table. -/
theorem head_bad {N : ℕ} (h : seeds c Z ≤ N) : mean (hash β (c.head u) Z) (fun r => ind (Bad c r.2)) ≤ ind (Bad c Z) + N * g := by
  rcases o : Z (c.head u) with _ | v
  swap; · rw [mean_ro_some _ o]; exact le_self_add
  have := mean_ind_mem_le _ sp _ N h
  rw [mean_map] at this
  rw [mean_ro_none _ o, add_comm]
  refine le_trans ?_ (add_le_add_left this _)
  rw [← mean_add_const]
  refine mean_mono _ fun v _ => (ind_mono ?_).trans (ind_or_le ..)
  rintro ⟨a, d, h, ⟨b, n, h'⟩ | h'⟩
  · rcases h.cases with ⟨e, rfl⟩ | h <;> rcases h'.cases with ⟨e', e''⟩ | h'
    exacts [(n (R.head (e'.trans e.symm))).elim, .inl (.inl ⟨b, h'⟩), .inl (.inl ⟨a, e'' ▸ h⟩), .inr ⟨a, d, h, .inl ⟨b, n, h'⟩⟩]
  · rcases h'.cases with ⟨i, e⟩ | h'; · exact (R.hl _ _ e.symm).elim
    rcases h.cases with ⟨-, rfl⟩ | h; exacts [.inl (.inr h'), .inr ⟨a, d, h, .inr h'⟩]
theorem fill_head {N : ℕ} {l : List U} (h : seeds c Z + l.length ≤ N) :
    mean (fill β c (u :: l) Z) (fun Z' => ind (Bad c Z')) ≤ mean (fill β c l Z) (fun Z' => ind (Bad c Z')) + N * g := by
  rw [mean_fill_cons, ← mean_add_const]
  exact mean_mono _ fun Z' h' => head_bad R sp ((seeds_fill R l Z Z' h').trans h)
theorem fill_bad {N : ℕ} {l : List U} (h : seeds c Z + l.length ≤ N) :
    mean (fill β c l Z) (fun Z' => ind (Bad c Z')) ≤ ind (Bad c Z) + l.length * (N * g) := by
  induction l with
  | nil => simp [fill]
  | cons u l ih =>
    have h' : seeds c Z + l.length ≤ N := le_trans (by gcongr; simp) h
    refine (fill_head R sp h').trans ((add_le_add_left (ih h') _).trans_eq ?_)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_assoc]
omit R in
/-- Heads that are drawn late are not guessed. -/
theorem fill_hit (l : List U) (h : ∀ u, ¬ Has c Z u d) : mean (fill β c l Z) (fun Z' => ind (∃ u, Has c Z' u d)) ≤ l.length * g := by
  induction l with
  | nil => simp [fill, h]
  | cons u l ih =>
    rw [mean_fill_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add_left ih _)
    rw [← mean_add_const]
    refine mean_mono _ fun Z' _ => ?_
    rcases o : Z' (c.head u) with _ | v
    swap; · rw [mean_ro_some _ o]; exact le_self_add
    have := sp d
    rw [← mean_ind_eq, mean_map] at this
    rw [mean_ro_none _ o, add_comm]
    refine le_trans ?_ (add_le_add_left this _)
    rw [← mean_add_const]
    exact mean_mono _ fun v _ => (ind_mono fun ⟨a, h⟩ => h.cases.imp And.right fun h => ⟨a, h⟩).trans (ind_or_le ..)
/-- A string that is no head, and no lane of a seed in the table. -/
theorem fill_other {l : List U} (nh : ∀ u, c.head u ≠ s) (nl : ∀ d i u, c.lane (d, i) = s → ¬ Has c Z u d) :
    mean (hash β s Z) (fun r => mean (fill β c l r.2) fun Z' => ind (Bad c Z')) ≤
      mean (fill β c l Z) (fun Z' => ind (Bad c Z')) + l.length * g := by
  rw [← fill_swap β c s l Z fun _ Z' => ind (Bad c Z')]
  have hit : mean (fill β c l Z) (fun Z' => ind (∃ d i u, c.lane (d, i) = s ∧ Has c Z' u d)) ≤ l.length * g := by
    by_cases e : ∃ d i, c.lane (d, i) = s
    · obtain ⟨d, i, rfl⟩ := e
      refine (mean_ind_mono _ fun Z' _ ⟨d', i', u, e, h⟩ => ?_).trans (fill_hit sp l fun u => nl d i u rfl)
      cases R.lane e; exact ⟨u, h⟩
    · exact mean_le _ fun _ _ => (ind_neg fun ⟨d, i, _, h, _⟩ => e ⟨d, i, h⟩).trans_le zero_le
  refine le_trans ?_ (add_le_add_right hit _)
  rw [← mean_add]
  refine mean_mono _ fun Z' _ => mean_le _ fun r hr => (ind_mono ?_).trans (ind_or_le ..)
  rcases mem_hash β hr with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]; · exact .inl
  have old {u d} (h : Has c (setAt Z' s r.1) u d) : Has c Z' u d := h.cases.resolve_left fun e => nh u e.1
  rintro ⟨a, d, h, ⟨b, n, h'⟩ | h'⟩
  · exact .inl ⟨a, d, old h, .inl ⟨b, n, old h'⟩⟩
  · rcases h'.cases with ⟨i, e⟩ | h'; exacts [.inr ⟨d, i, a, e, old h⟩, .inl ⟨a, d, old h, .inr h'⟩]
end VrfRefine.Raw.Proof
