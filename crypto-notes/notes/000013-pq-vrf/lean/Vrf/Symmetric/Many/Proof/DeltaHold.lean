import Vrf.Symmetric.Many.Proof.Outer
import Vrf.Symmetric.Many.Statement.Delta
import Vrf.Symmetric.Secret.Proof.DeltaHold
/-! # The keeper plays the real game until H′ is asked at a value that was not proved -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (pk : Fin N → F.PK) (k : Fin N → F.Key)

theorem known_some {pk : Fin N → F.PK} {d z x} (h : known F pk d z = some x) : z.1.1 = pk x.1 ∧ z.1.2 = x.2 ∧ d x = some z.2 := by
  obtain ⟨i, a, b⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at b with c; cases b; exact ⟨(holder_some a).symm, rfl, c⟩
abbrev Bare (N : ℕ) := ((users F N Γ Y).Pub × (users F N Γ Y).σ) × F.Tab Y
def bare : (c : _) → Bare F Γ N (Y := Y) → PMF (Plays F N Γ Y c × Bare F Γ N (Y := Y)) := under (lazily g μ) (users F N Γ Y).bare.host
abbrev on' (T : F.Tab Y) : Bare F Γ N (Y := Y) := ((pk, fun i => (k i, k i)), T)
abbrev Tab₂ (N : ℕ) (Y : Type) := (F.PK × F.In) × F.Val ⊕ Seat F N → Option Y
abbrev Keeps (N : ℕ) := (((Fin N → F.PK) × List (Seat F N) × (Seat F N → Option F.Val)) × (proving F N Γ).guessing.State) × Tab₂ F N Y
def held : (c : _) → Keeps F Γ N (Y := Y) → PMF (Plays F N Γ Y c × Keeps F Γ N (Y := Y)) :=
  under (lazily g μ) (Law.nest (keeper F N Γ μ).host (Quantum.Borrow.past (proving F N Γ).guessing.host))
abbrev in' (c : List (Seat F N)) (m : Seat F N → Option F.Val) (l : (proving F N Γ).guessing.Log) (T : Tab₂ F N Y) : Keeps F Γ N (Y := Y) :=
  (((pk, c, m), pk, k, l), T)
abbrev peek (T : Tab₂ F N Y) (z) (f : Y → Tab₂ F N Y → ℝ≥0∞) := mean ((T z).elim μ .pure) fun y => f y (update T z (some y))
theorem lazily_peek (z) (T : Tab₂ F N Y) (φ) :
    mean (lawWith (lazily g μ) (right (call z)) T) φ = peek F μ T z fun y T => φ (y, T) := lazily_call g μ z T _
section
variable (T : F.Tab Y)
theorem bare_oracle (c φ) : mean (bare F Γ g μ (.inl (.inl c)) (on' F Γ pk k T)) φ = φ (g c, on' F Γ pk k T) :=
  (mean_map ..).trans ((mean_lawWith_map ..).trans ((congrArg (mean · _) (lawWith_call ..)).trans (mean_pure ..)))
theorem bare_hash (z φ) : mean (bare F Γ g μ (.inl (.inr z)) (on' F Γ pk k T)) φ = F.look μ T z fun y T => φ (y, on' F Γ pk k T) :=
  (mean_map ..).trans ((mean_lawWith_map ..).trans (lazily_call g μ z T _))
theorem bare_output (x φ) : mean (bare F Γ g μ (.inr (.output x)) (on' F Γ pk k T)) φ =
    F.look μ T (pt F g pk k x) fun y T => φ (some y, on' F Γ pk k T) :=
  (mean_map ..).trans ((mean_lawWith_map ..).trans (mean_output F Γ g μ pk k T x _))
theorem bare_prove (x : Seat F N) (φ) : mean (bare F Γ g μ (.inr (.act (.prove x.1 x.2 ()))) (on' F Γ pk k T)) φ =
    mean (proofs F Γ g pk k x) fun π => φ ((π.map (v F g pk k x, ·), ()), on' F Γ pk k T) := by
  simp only [bare, under, mean_map, System.bare, mean_lawWith_map, lazily_left]
  refine (congrArg (mean · _) (F.fixed_prove Γ g _ _ x.2)).trans ((mean_map ..).trans (congrArg _ (funext fun π => ?_)))
  dsimp only
  rw [show update (fun i => (k i, k i)) x.1 (k x.1, k x.1) = fun i => (k i, k i) from update_eq_self x.1 _]
theorem bare_corrupt (i φ) : mean (bare F Γ g μ (.inr (.act (.corrupt i))) (on' F Γ pk k T)) φ = φ (none, on' F Γ pk k T) :=
  (mean_map ..).trans (mean_pure ..)
end
section
variable (c m l) (T : Tab₂ F N Y)
theorem held_oracle (z φ) : mean (held F Γ g μ (.inl (.inl z)) (in' F Γ pk k c m l T)) φ = φ (g z, in' F Γ pk k c m l T) :=
  (mean_map ..).trans ((mean_lawWith_map _ _ (fun y => (y, (pk, c, m), pk, k, l)) (call (Sum.inl z)) T).trans
    ((congrArg (mean · _) (lawWith_call ..)).trans (mean_pure ..)))
theorem held_known (z φ) {x} (h : known F pk m z = some x) : mean (held F Γ g μ (.inl (.inr z)) (in' F Γ pk k c m l T)) φ =
    peek F μ T (.inr x) fun y T => φ (y, in' F Γ pk k c m l T) := by
  simp only [held, under, mean_map, Law.nest, keeper, mean_lawWith_map, h]
  exact (mean_lawWith_map _ _ (fun y => ((y, pk, c, m), pk, k, l)) (right (call (Sum.inr x))) T).trans (lazily_peek ..)
theorem held_hash (z φ) (h : known F pk m z = none) : mean (held F Γ g μ (.inl (.inr z)) (in' F Γ pk k c m l T)) φ =
    peek F μ T (.inl z) fun y T => φ (y, in' F Γ pk k c m (tipped F Γ pk z l) T) := by
  simp only [held, under, mean_map, Law.nest, keeper, mean_lawWith_map, h, tip, tipped, tips]
  cases holder pk z.1.1 <;>
    exact (mean_lawWith_map _ _ (fun y => ((y, pk, c, m), pk, k, _)) (right (call (Sum.inl z))) T).trans (lazily_peek ..)
theorem held_output (x φ) : mean (held F Γ g μ (.inr (.output x)) (in' F Γ pk k c m l T)) φ =
    peek F μ T (.inr x) fun y T => φ (some y, in' F Γ pk k (x :: c) m l T) :=
  (mean_map ..).trans ((mean_lawWith_map _ _ (fun y => (some y, (pk, x :: c, m), pk, k, l)) (right (call (Sum.inr x))) T).trans (lazily_peek ..))
theorem held_prove (x : Seat F N) (φ) : mean (held F Γ g μ (.inr (.act (.prove x.1 x.2 ()))) (in' F Γ pk k c m l T)) φ =
    mean (proofs F Γ g pk k x) fun π => φ ((π.map (v F g pk k x, ·), ()),
      in' F Γ pk k c (update m x (some (v F g pk k x))) (⟨.act (.inl x), (v F g pk k x, π)⟩ :: l) T) := by
  simp only [held, under, mean_map, Law.nest, keeper, mean_lawWith_map, left, right, via_call, serve_map, serve_call, Quantum.Borrow.past, System.host]
  refine (lazily_left ..).trans ((congrArg (mean · _) ((fixed_map ..).trans (congrArg _ (fixed_act F Γ g pk k x)))).trans ?_)
  rw [mean_map, mean_map]
theorem held_corrupt (i φ) : mean (held F Γ g μ (.inr (.act (.corrupt i))) (in' F Γ pk k c m l T)) φ = φ (none, in' F Γ pk k c m l T) :=
  (mean_map ..).trans (mean_pure ..)
end
theorem calls₂ {A : _ → Prop} (h₁ : ∀ c, A (.inl (.inl c))) (h₂ : ∀ z, A (.inl (.inr z))) (h₃ : ∀ x, A (.inr (.output x)))
    (h₄ : ∀ x : Seat F N, A (.inr (.act (.prove x.1 x.2 ())))) (h₅ : ∀ i, A (.inr (.act (.corrupt i))))
    (c : ((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ (users F N Γ Y).Ask) : A c := by
  rcases c with (c | z) | (x | (⟨i, x, _⟩ | i) | p)
  exacts [h₁ c, h₂ z, h₃ x, h₄ (i, x), h₅ i, p.elim]
def Caught (s : Keeps F Γ N (Y := Y)) : Prop := ∃ c m l T, s = in' F Γ pk k c m l T ∧
  (¬ Injective pk ∨ ∃ x, Hit F Γ g pk k l x ∧ (x ∈ c ∨ ∃ π, ⟨.act (.inl x), (v F g pk k x, π)⟩ ∈ l))
theorem caught_stays (c s) (h : Caught F Γ g pk k s) : ∀ r ∈ (held F Γ g μ c s).support, Caught F Γ g pk k r.2 := by
  obtain ⟨d, m, l, T, rfl, n⟩ := h
  have z {A : Prop} (a : A) : ind (¬ A) ≤ 0 := (ind_neg (not_not.2 a)).le
  have more {l'} {d' : List (Seat F N)} (s : l <:+ l') (s' : ∀ x ∈ d, x ∈ d') : ¬ Injective pk ∨
      ∃ x, Hit F Γ g pk k l' x ∧ (x ∈ d' ∨ ∃ π, ⟨.act (.inl x), (v F g pk k x, π)⟩ ∈ l') :=
    n.imp_right fun ⟨x, n, hx⟩ => ⟨x, n.mono s, hx.imp (s' x) fun ⟨π, h⟩ => ⟨π, s.subset h⟩⟩
  refine Frame.stays (calls₂ F Γ (A := fun c => mean (held F Γ g μ c _) (fun r => ind (¬ Caught F Γ g pk k r.2)) ≤ 0) ?_ ?_ ?_ ?_ ?_ c)
  · intro c; rw [held_oracle]; exact z ⟨_, _, _, _, rfl, n⟩
  · intro c
    cases h : known F pk m c
    · rw [held_hash (h := h)]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, more (tips_suffix ..) fun _ => id⟩
    · rw [held_known (h := h)]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, n⟩
  · intro c; rw [held_output]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, more List.suffix_rfl fun _ => .tail _⟩
  · intro c; rw [held_prove]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, more (List.suffix_cons ..) fun _ => id⟩
  · intro c; rw [held_corrupt]; exact z ⟨_, _, _, _, rfl, n⟩
/-- Where the table of the real game is found. -/
def At (T₁ : F.Tab Y) (c : List (Seat F N)) (m : Seat F N → Option F.Val) (l : (proving F N Γ).guessing.Log) (T : Tab₂ F N Y) (x : Seat F N) : Prop :=
  Hit F Γ g pk k l x ∧ x ∉ c ∧ m x = none ∧ T₁ (pt F g pk k x) = T (.inl (pt F g pk k x)) ∨
    T₁ (pt F g pk k x) = T (.inr x) ∧ (m x = none → T (.inl (pt F g pk k x)) = none ∧ (x ∉ c → T (.inr x) = none))
structure Kept (T₁ : F.Tab Y) (c : List (Seat F N)) (m : Seat F N → Option F.Val) (l : (proving F N Γ).guessing.Log) (T : Tab₂ F N Y) : Prop where
  (known : ∀ x y, m x = some y → y = v F g pk k x) (fresh : ∀ x, m x = none → ∀ r, ⟨.act (.inl x), r⟩ ∉ l)
  (other : ∀ z, (∀ x, z ≠ pt F g pk k x) → T₁ z = T (.inl z)) (at' : ∀ x, At F Γ g pk k T₁ c m l T x)
def Paired (s : Bare F Γ N (Y := Y)) (t : Keeps F Γ N (Y := Y)) : Prop :=
  ∃ T₁ c m l T, s = on' F Γ pk k T₁ ∧ t = in' F Γ pk k c m l T ∧ Kept F Γ g pk k T₁ c m l T
variable {F Γ g pk k} in
/-- A change at x alone. -/
theorem At.keep {T₁ T₁' : F.Tab Y} {c c' m m' l l'} {T T' : Tab₂ F N Y} {x} (h : At F Γ g pk k T₁ c m l T x) (a : T₁' (pt F g pk k x) = T₁ (pt F g pk k x))
    (b : T' (.inl (pt F g pk k x)) = T (.inl (pt F g pk k x))) (d : T' (.inr x) = T (.inr x)) (e : x ∈ c' ↔ x ∈ c) (f : m' x = m x)
    (i : Hit F Γ g pk k l x → Hit F Γ g pk k l' x) : At F Γ g pk k T₁' c' m' l' T' x := by
  unfold At at *; rw [a, b, d, e, f]; exact h.imp_left (And.imp_left i)
theorem held_step (j : Injective pk) (c s t) (h : Paired F Γ g pk k s t) (φ φ' : _ → ℝ≥0∞) (H : ∀ r s' t', Paired F Γ g pk k s' t' → φ (r, s') ≤ φ' (r, t'))
    (sure : ∀ r t', Caught F Γ g pk k t' → 1 ≤ φ' (r, t')) (le : ∀ y, φ y ≤ 1) :
    mean (bare F Γ g μ c s) φ ≤ mean (held F Γ g μ c t) φ' := by
  obtain ⟨T₁, d, m, l, T, rfl, rfl, i⟩ := h
  have ne {x x'} (h : x' ≠ x) : pt F g pk k x' ≠ pt F g pk k x := mt (pt_inj F g pk k j) h
  revert c
  refine calls₂ F Γ ?_ ?_ ?_ ?_ ?_
  · intro c φ φ' H _ _; rw [bare_oracle, held_oracle]; exact H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i⟩
  · intro z φ φ' H sure le; rw [bare_hash]
    rcases (known F pk m z).eq_none_or_eq_some.symm with ⟨x, h⟩ | h
    · obtain ⟨rfl, hm⟩ : z = pt F g pk k x ∧ m x = some (v F g pk k x) := by
        obtain ⟨a, b, c⟩ := known_some F h
        exact ⟨Prod.ext (Prod.ext a b) (i.known _ _ c), c.trans (congrArg _ (i.known _ _ c))⟩
      have e : T₁ (pt F g pk k x) = T (.inr x) := (i.at' x).elim (fun h => by simp [hm] at h) And.left
      rw [held_known (h := h), Frame.look, peek, e]
      refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, i.fresh, fun z n => ?_, fun x' => ?_⟩
      · rw [update_of_ne (n x), update_of_ne (by simp)]; exact i.other z n
      by_cases q : x' = x
      · subst q; exact .inr ⟨(update_self ..).trans (update_self _ _ T).symm, fun h => by simp [hm] at h⟩
      · exact (i.at' x').keep (update_of_ne (ne q) ..) (update_of_ne (by simp) ..) (update_of_ne (by simpa) ..) .rfl rfl id
    rw [held_hash (h := h)]
    have grow (x) : Hit F Γ g pk k l x → Hit F Γ g pk k (tipped F Γ pk z l) x := fun h => h.mono (tips_suffix ..)
    have fr (x) (h : m x = none) (r) : ⟨.act (.inl x), r⟩ ∉ tipped F Γ pk z l := fun c =>
      i.fresh x h r (mem_tips c (by simp))
    by_cases n : ∀ x, z ≠ pt F g pk k x
    · rw [Frame.look, peek, i.other z n]
      refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, fr, fun z' n' => ?_, fun x' => (i.at' x').keep
        (update_of_ne (n x').symm ..) (update_of_ne (by simpa using (n x').symm) ..) (update_of_ne (by simp) ..) .rfl rfl (grow x')⟩
      by_cases e : z' = z <;> simp [e, i.other z' n']
    push Not at n; obtain ⟨x, rfl⟩ := n
    have hm : m x = none := by
      cases q : m x with
      | none => rfl
      | some y =>
        rw [known, show holder pk (pt F g pk k x).1.1 = _ from holder_self j x.1] at h
        exact nomatch (if_pos (q.trans (congrArg _ (i.known x y q)))).symm.trans h
    have hit : Hit F Γ g pk k (tipped F Γ pk (pt F g pk k x) l) x := by
      rw [tipped, tips, show holder pk (pt F g pk k x).1.1 = _ from holder_self j x.1]; exact ⟨l, List.suffix_rfl, i.fresh x hm⟩
    by_cases hx : x ∈ d
    · exact (mean_le_one fun _ => le _).trans (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, .inr ⟨x, hit, .inl hx⟩⟩)
    have e : T₁ (pt F g pk k x) = T (.inl (pt F g pk k x)) :=
      (i.at' x).elim (·.2.2.2) fun h => h.1.trans (((h.2 hm).2 hx).trans (h.2 hm).1.symm)
    rw [Frame.look, peek, e]
    refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, fr, fun z n => ?_, fun x' => ?_⟩
    · rw [update_of_ne (n x), update_of_ne (by simpa using n x)]; exact i.other z n
    by_cases q : x' = x
    · subst q; exact .inl ⟨hit, hx, hm, (update_self ..).trans (update_self _ _ T).symm⟩
    · exact (i.at' x').keep (update_of_ne (ne q) ..) (update_of_ne (by simpa using ne q) ..) (update_of_ne (by simp) ..) .rfl rfl (grow x')
  · intro x φ φ' H sure le; rw [bare_output, held_output]
    rcases i.at' x with h | h
    · exact (mean_le_one fun _ => le _).trans (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, .inr ⟨x, h.1, .inl (.head _)⟩⟩)
    rw [Frame.look, peek, h.1]
    refine mean_mono _ fun y _ => H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i.known, i.fresh, fun z n => ?_, fun x' => ?_⟩
    · rw [update_of_ne (n x), update_of_ne (by simp)]; exact i.other z n
    by_cases q : x' = x
    · subst q
      exact .inr ⟨(update_self ..).trans (update_self _ _ T).symm, fun e => ⟨(update_of_ne (by simp) ..).trans (h.2 e).1, (absurd (.head _) ·)⟩⟩
    · exact (i.at' x').keep (update_of_ne (ne q) ..) (update_of_ne (by simp) ..) (update_of_ne (by simpa) ..) (by simp [q]) rfl id
  · intro x φ φ' H sure le; rw [bare_prove, held_prove]
    rcases i.at' x with h | h
    · exact (mean_le_one fun _ => le _).trans (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, .inr ⟨x, h.1.cons _, .inr ⟨_, .head _⟩⟩⟩)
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
  · intro c φ φ' H _ _; rw [bare_corrupt, held_corrupt]; exact H _ _ _ ⟨_, _, _, _, _, rfl, rfl, i⟩
/-- The verdict meets φ, or an early guess was right. -/
def verdict (φ : Prop → Prop) : (proving F N Γ).guessing.Goal (Prop × List (Seat F N)) := fun w s => (φ w.1 ∨ ·) <$> shown F N Γ w.2 s
theorem held_le (φ : Prop → Prop) (A : (users F N Γ Y).Player Prop) :
    fixed g (aside (fun _ => μ) (φ <$> (users F N Γ Y).bare.run A ())) True ≤
      fixed g (((proving F N Γ).guessing.game (verdict F Γ φ)).run ((keeper F N Γ μ).run A) ()) True := by
  refine le_of_eq_of_le (fixed_aside_true ..) (le_of_le_of_eq ?_ ((congrArg (fixed g · True) (Qrom.Normal.run_aside ..)).trans
    (fixed_aside_true g μ _)).symm)
  refine .trans ?_ ((mean_lawWith_seq ..).trans ((lazily_left ..).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)))).ge
  refine le_of_eq_of_le (b := mean (fixed g (keys F N).keygen) fun y => mean (lawWith (bare F Γ g μ) (A y.1) (on' F Γ y.1 y.2 fun _ => none))
    fun r => ind (φ r.1)) ?_ (mean_mono _ fun y _ => ?_)
  · have e : (each N fun _ => left F.keygen : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = left (each N fun _ => F.keygen) :=
      (via_each ..).symm
    simp only [Quantum.Code.run, System.bare, mean_lawWith_seq, mean_lawWith_map, e, lazily_left, mean_lawWith_pure, mean_lawWith_serve,
      fixed_map, mean_map]
    rfl
  refine .trans ?_ ((congrArg (mean · _) (congrArg (lawWith _ · _) (Qrom.Normal.serve_nest (A y.1) (keeper F N Γ μ).host
    (fun r => (keeper F N Γ μ).last r.1 r.2) _ _ (y.1, [], fun _ => none) _))).trans ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))).ge
  have last (a c l) (T : Tab₂ F N Y) : (mean (lawWith (lazily g μ) (left (verdict F Γ φ (a, c) (y.1, y.2, l))) T) fun r => ind r.1) =
      ind (φ a ∨ Early F N Γ (c.map fun x => (x, v F g y.1 y.2 x)) l ∨ ¬ Injective y.1) := by
    rw [lazily_left, verdict, fixed_map, fixed_shown, PMF.pure_map, mean_pure]
  have one (a t) (h : Caught F Γ g y.1 y.2 t) : 1 ≤ mean (lawWith (lazily g μ) (left (verdict F Γ φ (a, t.1.1.2.1) t.1.2)) t.2) fun r => ind r.1 := by
    obtain ⟨c, m, l, T, rfl, n | ⟨x, ⟨l', s, n⟩, hx⟩⟩ := h
    exacts [((last ..).trans (ind_pos (.inr (.inr n)))).ge,
      ((last ..).trans (ind_pos (.inr (.inl ⟨x, _, l', s, n, hx.imp_left fun h => List.mem_map.2 ⟨x, h, rfl⟩⟩)))).ge]
  by_cases j : Injective y.1
  swap
  · exact (mean_le_one fun _ => ind_le_one _).trans (one_le_mean fun r hr =>
      one _ _ (lawWith_inv (caught_stays F Γ g μ y.1 y.2) _ ⟨_, _, _, _, rfl, .inl j⟩ r hr))
  refine run_sure (h := bare F Γ g μ) (h' := held F Γ g μ) (Paired F Γ g y.1 y.2) (Caught F Γ g y.1 y.2) (caught_stays F Γ g μ _ _)
    (held_step F Γ g μ _ _ j) (fun _ => ind_le_one _) one ?_ _
    ⟨_, _, _, _, _, rfl, rfl, by simp, by simp, fun _ _ => rfl, fun _ => .inr ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
  rintro a _ _ ⟨T₁, c, m, l, T, rfl, rfl, -⟩
  exact (ind_mono .inl).trans (last ..).ge
end Vrf.Symmetric.Many
