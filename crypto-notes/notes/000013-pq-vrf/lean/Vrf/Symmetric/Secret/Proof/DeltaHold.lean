import Vrf.Symmetric.Proof.OuterStep
import Vrf.Symmetric.Statement.Delta
/-! # The holder plays the real game until H′ is asked at a value that was not proved -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own)
open scoped ENNReal
/-- The first run is worth at most the second, which is worth 1 once it is sure. -/
theorem run_sure {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Sure : τ → Prop) (sure : ∀ x s, Sure s → ∀ r ∈ (h' x s).support, Sure r.2)
    (step : ∀ x s t, Rel s t → ∀ F F' : _ → ℝ≥0∞, (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      (∀ r t', Sure t' → 1 ≤ F' (r, t')) → (∀ y, F y ≤ 1) → mean (h x s) F ≤ mean (h' x t) F')
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (le : ∀ y, φ y ≤ 1) (one : ∀ a t, Sure t → 1 ≤ φ' (a, t))
    (last : ∀ a s t, Rel s t → φ (a, s) ≤ φ' (a, t)) (p : Prog Q R α) {s t} (i : Rel s t) :
    mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using last a s t i
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s t i _ _ (fun r s' t' j => ih r j) (fun r u' d => one_le_mean fun y hy => one y.1 y.2 (lawWith_inv sure _ d y hy))
      fun _ => mean_le_one le
namespace Frame
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (pk : F.PK) (k : F.Key)
abbrev Plays (Y : Type) := Two (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) (F.user Γ Y).Reply
abbrev Bare := ((F.user Γ Y).Pub × (F.user Γ Y).σ) × F.Tab Y
def bare : (c : _) → F.Bare Γ (Y := Y) → PMF (F.Plays Γ Y c × F.Bare Γ (Y := Y)) := under (lazily g μ) (F.user Γ Y).bare.host
abbrev on' (T : F.Tab Y) : F.Bare Γ (Y := Y) := ((fun _ => pk, fun _ => (k, k)), T)
abbrev Tab₂ (Y : Type) := (F.PK × F.In) × F.Val ⊕ F.In → Option Y
abbrev Held := ((F.PK × List F.In × (F.In → Option F.Val)) × (F.proving Γ).guessing.State) × F.Tab₂ Y
def held : (c : _) → F.Held Γ (Y := Y) → PMF (F.Plays Γ Y c × F.Held Γ (Y := Y)) :=
  under (lazily g μ) (Law.nest (F.holder Γ μ).host (Quantum.Borrow.past (F.proving Γ).guessing.host))
abbrev in' (c : List F.In) (m : F.In → Option F.Val) (l : (F.proving Γ).guessing.Log) (T : F.Tab₂ Y) : F.Held Γ (Y := Y) :=
  (((pk, c, m), pk, k, l), T)
abbrev peek (T : F.Tab₂ Y) (z) (f : Y → F.Tab₂ Y → ℝ≥0∞) := mean ((T z).elim μ .pure) fun y => f y (update T z (some y))
theorem lazily_peek (z) (T : F.Tab₂ Y) (φ) :
    mean (lawWith (lazily g μ) (right (call z)) T) φ = F.peek μ T z fun y T => φ (y, T) := lazily_call g μ z T _
section
variable (T : F.Tab Y)
theorem bare_oracle (c φ) : mean (F.bare Γ g μ (.inl (.inl c)) (F.on' Γ pk k T)) φ = φ (g c, F.on' Γ pk k T) :=
  (mean_map ..).trans ((mean_lawWith_map ..).trans ((congrArg (mean · _) (lawWith_call ..)).trans (mean_pure ..)))
theorem bare_hash (z φ) : mean (F.bare Γ g μ (.inl (.inr z)) (F.on' Γ pk k T)) φ = F.look μ T z fun y T => φ (y, F.on' Γ pk k T) :=
  (mean_map ..).trans ((mean_lawWith_map ..).trans (lazily_call g μ z T _))
theorem bare_output (x φ) : mean (F.bare Γ g μ (.inr (.output (0, x))) (F.on' Γ pk k T)) φ =
    F.look μ T (F.pt g pk k x) fun y T => φ (some y, F.on' Γ pk k T) :=
  (mean_map ..).trans ((mean_lawWith_map ..).trans (F.mean_output Γ g μ pk k T x _))
theorem bare_prove (x φ) : mean (F.bare Γ g μ (.inr (.act (.prove 0 x ()))) (F.on' Γ pk k T)) φ =
    mean (F.proofs Γ g pk k x) fun π => φ ((π.map (F.v g pk k x, ·), ()), F.on' Γ pk k T) := by
  simp only [bare, under, mean_map, System.bare, mean_lawWith_map, lazily_left]
  refine (congrArg (mean · _) (F.fixed_prove Γ g pk k x)).trans ((mean_map ..).trans (congrArg _ (funext fun π => ?_)))
  dsimp only
  rw [show update (fun _ : Fin 1 => (k, k)) 0 (k, k) = fun _ => (k, k) from update_eq_self 0 _]
theorem bare_corrupt (φ) : mean (F.bare Γ g μ (.inr (.act (.corrupt 0))) (F.on' Γ pk k T)) φ = φ (none, F.on' Γ pk k T) :=
  (mean_map ..).trans (mean_pure ..)
end
section
variable (c m l) (T : F.Tab₂ Y)
theorem held_oracle (z φ) : mean (F.held Γ g μ (.inl (.inl z)) (F.in' Γ pk k c m l T)) φ = φ (g z, F.in' Γ pk k c m l T) :=
  (mean_map ..).trans ((mean_lawWith_map _ _ (fun y => (y, (pk, c, m), pk, k, l)) (call (Sum.inl z)) T).trans
    ((congrArg (mean · _) (lawWith_call ..)).trans (mean_pure ..)))
theorem held_known (z φ) (h : z.1.1 = pk ∧ m z.1.2 = some z.2) : mean (F.held Γ g μ (.inl (.inr z)) (F.in' Γ pk k c m l T)) φ =
    F.peek μ T (.inr z.1.2) fun y T => φ (y, F.in' Γ pk k c m l T) := by
  simp only [held, under, mean_map, Law.nest, holder, mean_lawWith_map, if_pos h]
  exact (mean_lawWith_map _ _ (fun y => ((y, pk, c, m), pk, k, l)) (right (call (Sum.inr z.1.2))) T).trans (lazily_peek ..)
theorem held_hash (z φ) (h : ¬ (z.1.1 = pk ∧ m z.1.2 = some z.2)) : mean (F.held Γ g μ (.inl (.inr z)) (F.in' Γ pk k c m l T)) φ =
    F.peek μ T (.inl z) fun y T => φ (y, F.in' Γ pk k c m (if z.1.1 = pk then ⟨.act (.inr (z.1.2, z.2)), ()⟩ :: l else l) T) := by
  simp only [held, under, mean_map, Law.nest, holder, mean_lawWith_map, if_neg h]
  split_ifs
  · exact (mean_lawWith_map _ _ (fun y => ((y, pk, c, m), pk, k, _)) (right (call (Sum.inl z))) T).trans (lazily_peek ..)
  · exact (mean_lawWith_map _ _ (fun y => ((y, pk, c, m), pk, k, _)) (right (call (Sum.inl z))) T).trans (lazily_peek ..)
theorem held_output (x φ) : mean (F.held Γ g μ (.inr (.output (0, x))) (F.in' Γ pk k c m l T)) φ =
    F.peek μ T (.inr x) fun y T => φ (some y, F.in' Γ pk k (x :: c) m l T) :=
  (mean_map ..).trans ((mean_lawWith_map _ _ (fun y => (some y, (pk, x :: c, m), pk, k, l)) (right (call (Sum.inr x))) T).trans (lazily_peek ..))
theorem held_prove (x φ) : mean (F.held Γ g μ (.inr (.act (.prove 0 x ()))) (F.in' Γ pk k c m l T)) φ =
    mean (F.proofs Γ g pk k x) fun π => φ ((π.map (F.v g pk k x, ·), ()),
      F.in' Γ pk k c (update m x (some (F.v g pk k x))) (⟨.act (.inl x), (F.v g pk k x, π)⟩ :: l) T) := by
  simp only [held, under, mean_map, Law.nest, holder, mean_lawWith_map, left, right, via_call, serve_map, serve_call, Quantum.Borrow.past, System.host]
  refine (lazily_left ..).trans ((congrArg (mean · _) ((fixed_map ..).trans (congrArg _ (F.fixed_act Γ g pk k x)))).trans ?_)
  rw [mean_map, mean_map]
theorem held_corrupt (φ) : mean (F.held Γ g μ (.inr (.act (.corrupt 0))) (F.in' Γ pk k c m l T)) φ = φ (none, F.in' Γ pk k c m l T) :=
  (mean_map ..).trans (mean_pure ..)
end
theorem calls₂ {A : _ → Prop} (h₁ : ∀ c, A (.inl (.inl c))) (h₂ : ∀ z, A (.inl (.inr z))) (h₃ : ∀ x, A (.inr (.output (0, x))))
    (h₄ : ∀ x, A (.inr (.act (.prove 0 x ())))) (h₅ : A (.inr (.act (.corrupt 0))))
    (c : ((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ (F.user Γ Y).Ask) : A c := by
  rcases c with (c | z) | (⟨i, x⟩ | (⟨i, x, _⟩ | i) | p)
  exacts [h₁ c, h₂ z, Subsingleton.elim 0 i ▸ h₃ x, Subsingleton.elim 0 i ▸ h₄ x, Subsingleton.elim 0 i ▸ h₅, p.elim]
def Caught (s : F.Held Γ (Y := Y)) : Prop := ∃ c m l T, s = F.in' Γ pk k c m l T ∧
  ∃ x, F.Hit Γ g pk k l x ∧ (x ∈ c ∨ ∃ π, ⟨.act (.inl x), (F.v g pk k x, π)⟩ ∈ l)
theorem caught_stays (c s) (h : F.Caught Γ g pk k s) : ∀ r ∈ (F.held Γ g μ c s).support, F.Caught Γ g pk k r.2 := by
  obtain ⟨d, m, l, T, rfl, x, n, hx⟩ := h
  have z {A : Prop} (a : A) : ind (¬ A) ≤ 0 := (ind_neg (not_not.2 a)).le
  have more (e) : F.Hit Γ g pk k (e :: l) x ∧ (x ∈ d ∨ ∃ π, ⟨.act (.inl x), (F.v g pk k x, π)⟩ ∈ e :: l) :=
    ⟨n.cons _, hx.imp_right fun ⟨π, h⟩ => ⟨π, .tail _ h⟩⟩
  refine stays (F.calls₂ Γ (A := fun c => mean (F.held Γ g μ c _) (fun r => ind (¬ F.Caught Γ g pk k r.2)) ≤ 0) ?_ ?_ ?_ ?_ ?_ c)
  · intro c; rw [held_oracle]; exact z ⟨_, _, _, _, rfl, x, n, hx⟩
  · intro c
    by_cases h : c.1.1 = pk ∧ m c.1.2 = some c.2
    · rw [held_known (h := h)]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, n, hx⟩
    · rw [held_hash (h := h)]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, by split_ifs; exacts [more _, ⟨n, hx⟩]⟩
  · intro c; rw [held_output]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, n, hx.imp_left (.tail _)⟩
  · intro c; rw [held_prove]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, more _⟩
  · rw [held_corrupt]; exact z ⟨_, _, _, _, rfl, x, n, hx⟩
/-- Where the table of the real game is found. -/
def At (T₁ : F.Tab Y) (c : List F.In) (m : F.In → Option F.Val) (l : (F.proving Γ).guessing.Log) (T : F.Tab₂ Y) (x : F.In) : Prop :=
  F.Hit Γ g pk k l x ∧ x ∉ c ∧ m x = none ∧ T₁ (F.pt g pk k x) = T (.inl (F.pt g pk k x)) ∨
    T₁ (F.pt g pk k x) = T (.inr x) ∧ (m x = none → T (.inl (F.pt g pk k x)) = none ∧ (x ∉ c → T (.inr x) = none))
structure Kept (T₁ : F.Tab Y) (c : List F.In) (m : F.In → Option F.Val) (l : (F.proving Γ).guessing.Log) (T : F.Tab₂ Y) : Prop where
  (known : ∀ x y, m x = some y → y = F.v g pk k x) (fresh : ∀ x, m x = none → ∀ r, ⟨.act (.inl x), r⟩ ∉ l)
  (other : ∀ z, (∀ x, z ≠ F.pt g pk k x) → T₁ z = T (.inl z)) (at' : ∀ x, F.At Γ g pk k T₁ c m l T x)
def Paired (s : F.Bare Γ (Y := Y)) (t : F.Held Γ (Y := Y)) : Prop :=
  ∃ T₁ c m l T, s = F.on' Γ pk k T₁ ∧ t = F.in' Γ pk k c m l T ∧ F.Kept Γ g pk k T₁ c m l T
variable {F Γ g pk k} in
/-- A change at x alone. -/
theorem At.keep {T₁ T₁' : F.Tab Y} {c c' m m' l l'} {T T' : F.Tab₂ Y} {x} (h : F.At Γ g pk k T₁ c m l T x) (a : T₁' (F.pt g pk k x) = T₁ (F.pt g pk k x))
    (b : T' (.inl (F.pt g pk k x)) = T (.inl (F.pt g pk k x))) (d : T' (.inr x) = T (.inr x)) (e : x ∈ c' ↔ x ∈ c) (f : m' x = m x)
    (i : F.Hit Γ g pk k l x → F.Hit Γ g pk k l' x) : F.At Γ g pk k T₁' c' m' l' T' x := by
  unfold At at *; rw [a, b, d, e, f]; exact h.imp_left (And.imp_left i)
theorem held_step (c s t) (h : F.Paired Γ g pk k s t) (φ φ' : _ → ℝ≥0∞) (H : ∀ r s' t', F.Paired Γ g pk k s' t' → φ (r, s') ≤ φ' (r, t'))
    (sure : ∀ r t', F.Caught Γ g pk k t' → 1 ≤ φ' (r, t')) (le : ∀ y, φ y ≤ 1) :
    mean (F.bare Γ g μ c s) φ ≤ mean (F.held Γ g μ c t) φ' := by
  obtain ⟨T₁, d, m, l, T, rfl, rfl, i⟩ := h
  have ne {x x'} (h : x' ≠ x) : F.pt g pk k x' ≠ F.pt g pk k x := mt (F.pt_inj g pk k) h
  revert c
  refine F.calls₂ Γ ?_ ?_ ?_ ?_ ?_
  · intro c φ φ' H _ _; rw [bare_oracle, held_oracle]; exact H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i⟩
  · intro z φ φ' H sure le; rw [bare_hash]
    by_cases h : z.1.1 = pk ∧ m z.1.2 = some z.2
    · obtain ⟨x, rfl, hm⟩ : ∃ x, z = F.pt g pk k x ∧ m x = some (F.v g pk k x) :=
        ⟨z.1.2, Prod.ext (Prod.ext h.1 rfl) (i.known _ _ h.2), h.2.trans (congrArg _ (i.known _ _ h.2))⟩
      have e : T₁ (F.pt g pk k x) = T (.inr x) := (i.at' x).elim (fun h => by simp [hm] at h) And.left
      rw [held_known (h := h), look, peek, e]
      refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, i.fresh, fun z n => ?_, fun x' => ?_⟩
      · rw [update_of_ne (n x), update_of_ne (by simp)]; exact i.other z n
      by_cases q : x' = x
      · subst q; exact .inr ⟨(update_self ..).trans (update_self _ _ T).symm, fun h => by simp [hm] at h⟩
      · exact (i.at' x').keep (update_of_ne (ne q) ..) (update_of_ne (by simp) ..) (update_of_ne (by simpa) ..) .rfl rfl id
    rw [held_hash (h := h)]
    have grow (x) : F.Hit Γ g pk k l x → F.Hit Γ g pk k (if z.1.1 = pk then ⟨.act (.inr (z.1.2, z.2)), ()⟩ :: l else l) x := fun h => by
      split_ifs; exacts [h.cons _, h]
    have fr (x) (h : m x = none) (r) : ⟨.act (.inl x), r⟩ ∉ (if z.1.1 = pk then ⟨.act (.inr (z.1.2, z.2)), ()⟩ :: l else l) := by
      split_ifs; exacts [by simpa using i.fresh x h r, i.fresh x h r]
    by_cases n : ∀ x, z ≠ F.pt g pk k x
    · rw [look, peek, i.other z n]
      refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, fr, fun z' n' => ?_, fun x' => (i.at' x').keep
        (update_of_ne (n x').symm ..) (update_of_ne (by simpa using (n x').symm) ..) (update_of_ne (by simp) ..) .rfl rfl (grow x')⟩
      by_cases e : z' = z <;> simp [e, update_apply, i.other z' n']
    push Not at n; obtain ⟨x, rfl⟩ := n
    have hm : m x = none := by
      cases q : m x with
      | none => rfl
      | some y => exact absurd ⟨rfl, q.trans (congrArg _ (i.known x y q))⟩ h
    have hit : F.Hit Γ g pk k (if (F.pt g pk k x).1.1 = pk then ⟨.act (.inr (x, F.v g pk k x)), ()⟩ :: l else l) x := by
      rw [if_pos (show (F.pt g pk k x).1.1 = pk from rfl)]; exact ⟨l, List.suffix_rfl, i.fresh x hm⟩
    by_cases hx : x ∈ d
    · exact (mean_le_one fun _ => le _).trans (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, x, hit, .inl hx⟩)
    have e : T₁ (F.pt g pk k x) = T (.inl (F.pt g pk k x)) :=
      (i.at' x).elim (·.2.2.2) fun h => h.1.trans (((h.2 hm).2 hx).trans (h.2 hm).1.symm)
    rw [look, peek, e]
    refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, fr, fun z n => ?_, fun x' => ?_⟩
    · rw [update_of_ne (n x), update_of_ne (by simpa using n x)]; exact i.other z n
    by_cases q : x' = x
    · subst q; exact .inl ⟨hit, hx, hm, (update_self ..).trans (update_self _ _ T).symm⟩
    · exact (i.at' x').keep (update_of_ne (ne q) ..) (update_of_ne (by simpa using ne q) ..) (update_of_ne (by simp) ..) .rfl rfl (grow x')
  · intro x φ φ' H sure le; rw [bare_output, held_output]
    rcases i.at' x with h | h
    · exact (mean_le_one fun _ => le _).trans (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, x, h.1, .inl (.head _)⟩)
    rw [look, peek, h.1]
    refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, i.fresh, fun z n => ?_, fun x' => ?_⟩
    · rw [update_of_ne (n x), update_of_ne (by simp)]; exact i.other z n
    by_cases q : x' = x
    · subst q
      exact .inr ⟨(update_self ..).trans (update_self _ _ T).symm, fun e => ⟨(update_of_ne (by simp) ..).trans (h.2 e).1, (absurd (.head _) ·)⟩⟩
    · exact (i.at' x').keep (update_of_ne (ne q) ..) (update_of_ne (by simp) ..) (update_of_ne (by simpa) ..) (by simp [q]) rfl id
  · intro x φ φ' H sure le; rw [bare_prove, held_prove]
    rcases i.at' x with h | h
    · exact (mean_le_one fun _ => le _).trans (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, x, h.1.cons _, .inr ⟨_, .head _⟩⟩)
    refine mean_mono _ fun π _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, fun x' y e => ?_, fun x' e r c => ?_, i.other, fun x' => ?_⟩
    · by_cases q : x' = x
      · subst q; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne q] at e; exact i.known x' y e
    · by_cases q : x' = x
      · subst q; simp at e
      · rw [update_of_ne q] at e; exact i.fresh x' e r ((List.mem_cons.1 c).resolve_left fun c => q (by cases c; rfl))
    by_cases q : x' = x
    · subst q; exact .inr ⟨h.1, fun e => by simp at e⟩
    · exact (i.at' x').keep rfl rfl rfl .rfl (update_of_ne q ..) (·.cons _)
  · intro φ φ' H _ _; rw [bare_corrupt, held_corrupt]; exact H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i⟩
/-- The verdict meets φ, or an early guess was right. -/
def verdict (φ : Prop → Prop) : (F.proving Γ).guessing.Goal (Prop × List F.In) := fun w s => (φ w.1 ∨ ·) <$> F.shown Γ w.2 s
theorem held_le (φ : Prop → Prop) (A : (F.user Γ Y).Player Prop) :
    fixed g (aside (fun _ => μ) (φ <$> (F.user Γ Y).bare.run A ())) True ≤
      fixed g (((F.proving Γ).guessing.game (F.verdict Γ φ)).run ((F.holder Γ μ).run A) ()) True := by
  refine le_of_eq_of_le (fixed_aside_true ..) (le_of_le_of_eq ?_ ((congrArg (fixed g · True) (Qrom.Normal.run_aside ..)).trans
    (fixed_aside_true g μ _)).symm)
  refine .trans ?_ ((mean_lawWith_seq ..).trans ((lazily_left ..).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)))).ge
  refine le_of_eq_of_le (b := mean (fixed g F.keygen) fun y => mean (lawWith (F.bare Γ g μ) (A fun _ => y.1) (F.on' Γ y.1 y.2 fun _ => none))
    fun r => ind (φ r.1)) ?_ (mean_mono _ fun y _ => ?_)
  · simp only [Quantum.Code.run, System.bare, mean_lawWith_seq, mean_lawWith_map, each_succ, lazily_left, mean_lawWith_pure, mean_lawWith_serve]
    refine congrArg _ (funext fun y => ?_)
    rw [show (each 0 fun _ => left F.keygen : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = pure Fin.elim0 from rfl,
      mean_lawWith_pure]
    have e : (Fin.cons y Fin.elim0 : Fin 1 → F.PK × F.Key) = fun _ => y := funext fun i => by fin_cases i; rfl
    simp only [e]; rfl
  refine .trans ?_ ((congrArg (mean · _) (congrArg (lawWith _ · _) (Qrom.Normal.serve_nest (A fun _ => y.1) (F.holder Γ μ).host
    (fun r => (F.holder Γ μ).last r.1 r.2) _ _ (y.1, [], fun _ => none) _))).trans ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))).ge
  have last (a c l) (T : F.Tab₂ Y) : (mean (lawWith (lazily g μ) (left (F.verdict Γ φ (a, c) (y.1, y.2, l))) T) fun r => ind r.1) =
      ind (φ a ∨ F.Early Γ (c.map fun x => (x, F.v g y.1 y.2 x)) l) := by
    rw [lazily_left, verdict, fixed_map, fixed_shown, PMF.pure_map, mean_pure]
  refine run_sure (h := F.bare Γ g μ) (h' := F.held Γ g μ) (F.Paired Γ g y.1 y.2) (F.Caught Γ g y.1 y.2) (F.caught_stays Γ g μ _ _)
    (F.held_step Γ g μ _ _) (fun _ => ind_le_one _) ?_ ?_ _
    ⟨_, _, _, _, _, rfl, rfl, by simp, by simp, fun _ _ => rfl, fun _ => .inr ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
  · rintro a _ ⟨c, m, l, T, rfl, x, ⟨l', s, n⟩, hx⟩
    exact ((last ..).trans (ind_pos (.inr ⟨x, _, l', s, n, hx.imp_left fun h => List.mem_map.2 ⟨x, h, rfl⟩⟩))).ge
  · rintro a _ _ ⟨T₁, c, m, l, T, rfl, rfl, -⟩
    exact (ind_mono .inl).trans (last ..).ge
end Frame
end Vrf.Symmetric
