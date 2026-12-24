import Vrf.Ring.Quantum.Proof.HonestTools
import Vrf.Ring.Quantum.Statement.Honest
/-! # One host on tables for all games of parts 3 and 4 -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y α β τ ρ Q : Type} {R : Q → Type} {S : Scheme W K X M V} {U : ℕ}

/-- Answers of the proof system's oracles and proofs, from a state. -/
structure Fake (S : Scheme W K X M V) (U : ℕ) (τ : Type) where
  ask : τ → (z : S.Z) → S.RZ z
  sim : Fin U → S.St → S.T.Path → τ → PMF (Option S.Pf × τ)
/-- The entries whose outputs were asked for, those whose values were shown, and that state. -/
abbrev Mid (U : ℕ) (X τ : Type) := List (Fin U × X) × List (Fin U × X) × τ
variable (L : S.Listed) [Fintype K] [Nonempty K] (P : Fake S U τ) (ω : W.Ω)
def model (pk : Fin U → V) (val : Fin U × X → V) (y : Fin U × X → Y) (hash : List (Fin U × X) → X × V → Y) :
    (c : L.Call' Y U) → Mid U X τ → PMF (L.Reply c × Mid U X τ)
  | .inl (.inl (.inl z)), s => .pure (W.g ω z, s)
  | .inl (.inl (.inr z)), s => .pure (P.ask s.2.2 z, s)
  | .inl (.inr a), s => .pure (hash s.2.1 a, s)
  | .inr (.output e), s => .pure (some (y e), e :: s.1, s.2)
  | .inr (.act (.prove i l x m _)), s => if pk i ∈ l then (L.ring l).elim (.pure (some (some none, ()), s)) fun g =>
      (P.sim i ⟨(S.T.root g).val ω, x, m, val (i, x)⟩ ((L.path l (pk i)).val ω) s.2.2).map fun r =>
        (some (some (r.1.map (val (i, x), ·)), ()), s.1, (i, x) :: s.2.1, r.2)
    else .pure (none, s)
  | .inr (.act (.corrupt _)), s => .pure (none, s)
  | .inr (.peek p), _ => p.elim
/-- Values from `f`, and the outer hash `H`. -/
abbrev plain (f : Fin U × Option X → V) (H : X × V → Y) :=
  model L P ω (fun i => f (i, none)) (fun e => f (e.1, some e.2)) (fun e => H (e.2, f (e.1, some e.2))) fun _ => H
abbrev tab (g : (z : S.Z) → S.RZ z) (H : X × V → Y) : (c : (W.Z ⊕ S.Z) ⊕ X × V) → S.Hashes Y c := Math.join (Math.join (W.g ω) g) H

omit [Fintype K] [Nonempty K] in
theorem calc_at {h : (x : Q) → ρ → PMF (R x × ρ)} {k : (z : W.Z) → Prog Q R (W.R z)} {s : ρ}
    (e : ∀ z, lawWith h (k z) s = .pure (W.g ω z, s)) (c : Calc W α) : lawWith h (c.prog.via k) s = .pure (c.val ω, s) := by
  rw [lawWith_via, Core.Proof.lawWith_fixedAt e, c.runs, PMF.pure_map]
theorem each_at {h : (x : Q) → ρ → PMF (R x × ρ)} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : ρ}
    (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    simp only [each_succ, lawWith_seq, e, PMF.pure_bind, ih fun i => e _, lawWith_pure]
    exact congrArg (fun x => PMF.pure (x, s)) (Fin.cons_self_tail v)

variable (B : S.Back U Y R) (h : (x : Q) → ρ → PMF (R x × ρ)) (abs : τ → B.σ × ρ) (f : Fin U × Option X → V) (H : X × V → Y)
/-- The parts of a reduction, under the host `h`, act as the tables and `P` say. -/
structure Backs : Prop where
  oracle : ∀ t c, lawWith h (B.oracle (abs t).1 c) (abs t).2 = .pure (tab ω (P.ask t) H c, (abs t).2)
  value : ∀ t e, lawWith h (B.value (abs t).1 e) (abs t).2 = .pure (f e, (abs t).2)
  prove : ∀ i l g x m t, f (i, none) ∈ l → L.ring l = some g →
    let s : S.St := ⟨(S.T.root g).val ω, x, m, f (i, some x)⟩; let p := (L.path l (f (i, none))).val ω
    lawWith h (B.prove i s p (abs t).1) (abs t).2 = (P.sim i s p t).map fun r => ((r.1, (abs r.2).1), (abs r.2).2)
variable {L P ω B h abs f H}
theorem Backs.step (b : Backs L P ω B h abs f H) (c : L.Call' Y U) (s : Mid U X τ) :
    (plain L P ω f H c s).map (fun r => (r.1, (fun i => f (i, none), (abs r.2.2.2).1), (abs r.2.2.2).2)) =
      under h (L.members B) c ((fun i => f (i, none), (abs s.2.2).1), (abs s.2.2).2) := by
  have pub {γ : Type} (c : Calc W γ) : lawWith h (B.pub (abs s.2.2).1 c) (abs s.2.2).2 = .pure (c.val ω, (abs s.2.2).2) :=
    calc_at ω (fun z => b.oracle _ (.inl (.inl z))) c
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · simp only [plain, model, Listed.members, under, lawWith_map, b.oracle, PMF.pure_map]; rfl
  · simp only [plain, model, Listed.members, under, lawWith_map, b.oracle, PMF.pure_map]; rfl
  · simp only [plain, model, Listed.members, under, lawWith_map, b.oracle, PMF.pure_map]; rfl
  · simp only [plain, model, Listed.members, under, lawWith_seq, lawWith_map, b.oracle, b.value, PMF.pure_map, PMF.pure_bind]; rfl
  · simp only [plain, model, Listed.members, under]
    split <;> rename_i e
    · rcases e' : L.ring l with _ | g
      · simp only [Option.elim, lawWith_pure, PMF.pure_map]
      · simp only [Option.elim, lawWith_seq, lawWith_map, pub, b.value, PMF.pure_bind, b.prove i l g x m _ e e', PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
  · simp only [plain, model, Listed.members, under, lawWith_pure, PMF.pure_map]
variable (L B) in
def rest (A : L.Player Y U α) (u : B.σ) : Prog Q R α := do
  let pk ← each U fun i => B.value u (i, none)
  Prod.fst <$> (A pk).serve (L.members B) (pk, u)
variable (L B) in
theorem plays_eq (A : L.Player Y U α) : L.plays B A = B.start >>= rest L B A := rfl
theorem Backs.law (b : Backs L P ω B h abs f H) (A : L.Player Y U α) (t : τ) (φ) :
    mean (lawWith h (rest L B A (abs t).1) (abs t).2) φ =
      mean (lawWith (plain L P ω f H) (A fun i => f (i, none)) ([], [], t)) fun r => φ (r.1, (abs r.2.2.2).2) := by
  rw [rest, mean_lawWith_seq, each_at fun i => b.value t (i, none), mean_pure, mean_lawWith_map, mean_lawWith_serve]
  exact (congrArg (mean · _) (lawWith_abs (fun s : Mid U X τ => ((fun i => f (i, none), (abs s.2.2).1), (abs s.2.2).2)) b.step _ ([], [], t)).symm).trans (mean_map ..)

/-! ## What the host reads -/
variable (L) (pk : Fin U → V)
def asked : L.Call' Y U → Mid U X τ → List (Fin U × X) | .inr (.output e), s => e :: s.1 | _, s => s.1
def shown : L.Call' Y U → Mid U X τ → List (Fin U × X)
  | .inr (.act (.prove i l x ..)), s => if pk i ∈ l ∧ (L.ring l).isSome then (i, x) :: s.2.1 else s.2.1
  | _, s => s.2.1
variable {L} {val val' : Fin U × X → V} {y y' : Fin U × X → Y} {hash hash' : List (Fin U × X) → X × V → Y}
theorem model_next (c : L.Call' Y U) (s : Mid U X τ) : ∀ r ∈ (model L P ω pk val y hash c s).support,
    r.2.1 = asked L c s ∧ r.2.2.1 = shown L pk c s := by
  intro r hr
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p <;> simp only [model] at hr
  case inr.act.prove =>
    simp only [asked, shown]
    split at hr <;> rename_i h
    · rcases e : L.ring l with _ | g <;> rw [e] at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simp [h]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp [h]
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
theorem model_congr (c : L.Call' Y U) (s : Mid U X τ) (h : ∀ a, c = .inl (.inr a) → hash s.2.1 a = hash' s.2.1 a)
    (h' : ∀ e ∈ asked L c s, y e = y' e) (h'' : ∀ e ∈ shown L pk c s, val e = val' e) :
    model L P ω pk val y hash c s = model L P ω pk val' y' hash' c s := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p <;> simp only [model]
  · rw [h a rfl]
  · rw [h' e List.mem_cons_self]
  · split <;> rename_i e
    · rcases e' : L.ring l with _ | g
      · rfl
      · rw [h'' (i, x) (by simp [shown, e, e'])]
    · rfl
theorem model_still : Quantum.Still Sum.isLeft (model L P ω pk val y hash) := by
  rintro (((z | z) | a) | c) s h
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, nomatch h]
theorem mem_next {c : L.Call' Y U} {s : Mid U X τ} {e} (h : e ∈ asked L c s ∨ e ∈ shown L pk c s) :
    (e ∈ s.1 ∨ e ∈ s.2.1) ∨ L.entry c = some e := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p <;> simp only [asked, shown, Listed.entry] at h ⊢ <;> try exact .inl h
  · rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h <;> simp [*]
    · simp [h]
  · split at h
    · rcases h with h | h
      · simp [h]
      · rcases List.mem_cons.1 h with rfl | h <;> simp [*]
    · exact .inl h
theorem sub_asked (c : L.Call' Y U) (s : Mid U X τ) : s.1 ⊆ asked L c s := by
  unfold asked; split <;> simp
theorem sub_shown (c : L.Call' Y U) (s : Mid U X τ) : s.2.1 ⊆ shown L pk c s := by
  unfold shown; split
  · split <;> simp
  · simp

/-! ## Requests that meet a rare entry -/
variable {B' : Type} (L)
/-- The request names a new entry, which lies in its set. -/
def Meets (T : Fin U × X → (Fin U × X → B') → Set B') (g : Fin U × X → B') (c : L.Call' Y U) (s : Mid U X τ) : Prop :=
  ∃ e, L.entry c = some e ∧ ¬ (e ∈ s.1 ∨ e ∈ s.2.1) ∧ g e ∈ T e g
def Clear (T : Fin U × X → (Fin U × X → B') → Set B') (g : Fin U × X → B') (s : Mid U X τ) : Prop :=
  ∀ e, e ∈ s.1 ∨ e ∈ s.2.1 → g e ∉ T e g
variable {L} {T : Fin U × X → (Fin U × X → B') → Set B'}
theorem clear_at {g : Fin U × X → B'} {c : L.Call' Y U} {s : Mid U X τ} (i : Clear T g s) (n : ¬ Meets L T g c s) {e}
    (h : e ∈ asked L c s ∨ e ∈ shown L pk c s) : g e ∉ T e g := by
  by_cases o : e ∈ s.1 ∨ e ∈ s.2.1
  · exact i e o
  · exact fun t => n ⟨e, (mem_next pk h).resolve_left o, o, t⟩
theorem clear_next {g : Fin U × X → B'} (c : L.Call' Y U) (s : Mid U X τ) (i : Clear T g s) (n : ¬ Meets L T g c s) :
    ∀ r ∈ (model L P ω pk val y hash c s).support, Clear T g r.2 := fun r hr e he => by
  obtain ⟨h1, h2⟩ := model_next pk c s r hr
  exact clear_at pk i n (h1 ▸ h2 ▸ he)
theorem meets_right {g : Fin U × X → B'} {c : L.Call' Y U} {s : Mid U X τ} (m : Meets L T g c s) : c.isLeft = false := by
  obtain ⟨e, h, -⟩ := m
  rcases c with c | c
  exacts [(nomatch h), rfl]
theorem meets_rare [Fintype X] [Fintype B'] [Nonempty B'] {k : ℕ} (hk : ∀ e g, (T e g).encard ≤ k) (hT : ∀ e g g', (∀ j, j ≠ e → g j = g' j) → T e g = T e g')
    (D : Set (Fin U × X)) (t : Fin U × X → B') (c : L.Call' Y U) (s : Mid U X τ) (h : ∀ e ∈ D, e ∈ s.1 ∨ e ∈ s.2.1) :
    mean (unif (Fin U × X → B')) (fun g => ind (Meets L T (merge D t g) c s)) ≤ (!c.isLeft).toNat * (k / Fintype.card B') := by
  by_cases n : ∃ e, L.entry c = some e ∧ ¬ (e ∈ s.1 ∨ e ∈ s.2.1)
  · obtain ⟨e, h1, h2⟩ := n
    have : c.isLeft = false := by
      rcases c with c | c
      exacts [(nomatch h1), rfl]
    rw [this, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
    refine le_trans (mean_ind_mono _ fun g _ h => ?_) (fresh_hit (fun he => h2 (h e he)) t (T e) k (hk e) fun g v => hT e _ _ fun j n => by simp [n])
    obtain ⟨e', h1', -, tw⟩ := h; cases h1.symm.trans h1'; exact tw
  · exact (mean_le _ fun g _ => (ind_neg fun ⟨e, h1, h2, _⟩ => n ⟨e, h1, h2⟩).le).trans zero_le
/-- The entries of the other members on the same input. -/
def others (e : Fin U × X) (g : Fin U × X → B') : Set B' := {v | ∃ j, j ≠ e.1 ∧ g (j, e.2) = v}
omit [Fintype K] [Nonempty K] in
theorem others_card (e : Fin U × X) (g : Fin U × X → B') : (others e g).encard ≤ U :=
  le_trans (Set.encard_le_encard fun v ⟨j, _, e'⟩ => (⟨j, trivial, e'⟩ : v ∈ (fun j => g (j, e.2)) '' Set.univ))
    ((Set.encard_image_le ..).trans (by simp))
omit [Fintype K] [Nonempty K] in
theorem others_congr (e : Fin U × X) (g g' : Fin U × X → B') (h : ∀ j, j ≠ e → g j = g' j) : others e g = others e g' := by
  ext w; refine exists_congr fun j => and_congr_right fun n => ?_
  rw [h _ fun h => n (congrArg Prod.fst h)]
end Vrf.Ring.QHonest
