import Vrf.Transparency.Proof.Fresh
/-! # One generation when all hashes are random oracles

Both worlds have one form: a public key made at the start, and one table with the hash and the label of each input. -/
noncomputable section
namespace Vrf.Transparency.Random
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Function
open scoped ENNReal
variable {G X U Y Key Pub Z α : Type} {R : G → Type} {V : Z → Type}
  (ρ : (g : G) → PMF (R g)) (νX : X → PMF U) (ν : (z : Z) → PMF (V z))
local notation "Hs" => Hashes R X U V
local notation "Pts" => (G ⊕ X) ⊕ Z
local notation "St" => (Tab R × Tab fun _ : X => U) × Tab V

/-- The world's oracles. -/
def hashes : Host Hs St
  | .inl (.inl c), u => (ro ρ c u.1.1).map fun r => (r.1, (r.2, u.1.2), u.2)
  | .inl (.inr x), u => (ro νX x u.1.2).map fun r => (r.1, (u.1.1, r.2), u.2)
  | .inr z, u => (ro ν z u.2).map fun r => (r.1, u.1, r.2)
theorem answer_eq : (world (.random ρ) νX ν).answer = hashes ρ νX ν := by
  funext c u; rcases c with (c | c) | c <;> simp only [world, rom, beside, hashes, PMF.map_comp] <;> rfl
theorem pr_world (q : Prog Pts Hs Prop) : (world (.random ρ) νX ν).Pr q =
    (out (hashes ρ νX ν) q ((fun _ => none, fun _ => none), fun _ => none) ind).toReal := by
  rw [pr_eq_out, answer_eq]
  simp only [world, rom, beside, Env.random, mean_map, mean_bind, mean_pure]
theorem commutes : Commutes (hashes ρ νX ν) :=
  commutes_pair (h := (beside (.random ρ) (.random νX)).answer)
    (commutes_pair (commutes_ro _) (commutes_ro _) (fun _ _ => rfl) fun _ _ => rfl) (commutes_ro ν)
    (fun c u => by rw [← answer_eq]; rfl) fun _ _ => rfl

theorem mean_left (p : Prog G R α) (T : Tab fun _ : X => U) (W : Tab V) (ψ : α × St → ℝ≥0∞) : ∀ K,
    mean (lawWith (hashes ρ νX ν) (left (left p)) ((K, T), W)) ψ = mean (lawWith (ro ρ) p K) fun r => ψ (r.1, (r.2, T), W) := by
  induction p using Prog.induction_do with
  | hp a => simp
  | hs β l k ih => simp [mean_lawWith_sample_seq, ih]
  | _ x k ih => simp [mean_lawWith_call_seq, ih, hashes]
/-- A list as a table. -/
def column {β : Type} (T : List (X × β)) : Tab fun _ : X => β := fun x => (T.find? (·.1 = x)).map (·.2)
theorem column_cons {β : Type} (T : List (X × β)) (x : X) (r : β) :
    column ((x, r) :: T) = update (column T) x (some r) := by
  funext y; by_cases e : y = x
  · subst e; simp [column]
  · simp [column, e, Ne.symm e]
/-- A part of each entry of a table. -/
def part {β γ : Type} (f : β → γ) (T : Tab fun _ : X => β) : Tab fun _ : X => γ := fun x => (T x).map f
theorem part_update {β γ : Type} (f : β → γ) (T : Tab fun _ : X => β) (x : X) (r : β) :
    part f (update T x (some r)) = update (part f T) x (some (f r)) := by
  funext y; by_cases e : y = x
  · subst e; simp [part]
  · simp [part, e]
abbrev set (T : Tab R) (z : G) (v : R z) : Tab R := update T z (some v)
theorem set_ne (T : Tab R) {z y : G} (v : R z) (h : y ≠ z) : set T z v y = T y := update_of_ne h ..
theorem set_self (T : Tab R) (z : G) (v : R z) : set T z v z = some v := update_self ..
/-- A call at another point than two that are set. -/
theorem set_step (T : Tab R) {x y c : G} (v : R x) (w : R y) (h₁ : c ≠ x) (h₂ : c ≠ y) (ψ : R c → Tab R → ℝ≥0∞) :
    mean (ro ρ c (set (set T x v) y w)) (fun r => ψ r.1 r.2) = mean (ro ρ c T) fun r => ψ r.1 (set (set r.2 x v) y w) := by
  have e : set (set T x v) y w c = T c := by rw [set_ne _ _ h₂, set_ne _ _ h₁]
  rcases hc : T c with _ | v
  · rw [ro_none _ hc, ro_none _ (e.trans hc)]; simp only [mean_map, set, update_comm h₁, update_comm h₂]
  · simp only [ro_some _ hc, ro_some _ (e.trans hc), mean_pure]

/-- The common form. -/
def mid (p : Pub) (l : X → PMF (U × Y)) : Host (Tell.Reply (X := X) Hs Y Pub) ((Tab fun _ : X => U × Y) × Tab R × Tab V)
  | .pass (.inl (.inl c)), u => (ro ρ c u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .pass (.inl (.inr x)), u => (ro l x u.1).map fun r => (r.1.1, r.2, u.2)
  | .pass (.inr z), u => (ro ν z u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
  | .pub, u => .pure (p, u)
  | .label x, u => (ro l x u.1).map fun r => (r.1.2, r.2, u.2)

variable (L : Labelling R U Y Key Pub) (j : ℕ) (D : Teller R X U Y Pub V Prop) (φ : Prop → ℝ≥0∞)
/-- The real host once the key is made. -/
def keyed (k : Key × Pub) : (c : Tell Pts X) → Unit → Prog Pts Hs (c.Reply Hs Y Pub × Unit)
  | .pass c, s => (·, s) <$> call c
  | .pub, s => pure (k.2, s)
  | .label x, s => do let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, s)
theorem real_early (t : St) : out (hashes ρ νX ν) (Prod.fst <$> D.serve (L.realHost j) none) t φ =
    out (hashes ρ νX ν) (left (left (L.keygen j)) >>= fun k => Prod.fst <$> D.serve (keyed L k) ()) t φ := by
  rw [← (commutes ρ νX ν).early _ (fun c => !(c matches .pass _)) (fun | .pass c, _ => c)
    (k := fun c u => (fun r => (r.1, r.2, ())) <$> L.realHost j c u.1)]
  · simp only [out_serve]
    refine abs (fun u : (Option _ × Unit) × St => (u.1.1, u.2)) (fun _ => True) (by simp) (fun c ⟨u, t⟩ _ ψ => ?_) D φ
      ((none, ()), t) trivial
    simp only [mean_under, mean_lawWith_map]
  · rintro (c | _ | _) e <;> try cases e
    exact ⟨id, fun u => by simp [Labelling.realHost], fun _ _ => rfl⟩
  · rintro (c | _ | _) ⟨_ | k, _⟩ e <;> try cases e
    all_goals simp [Labelling.realHost, Labelling.key, keyed]
theorem keyed_from (k : Key × Pub) (M K W) (hM : ∀ x r, M x = some r → r.2 = L.label k.1 k.2 r.1) :
    out (under (hashes ρ νX ν) (keyed L k)) D ((), (K, part Prod.fst M), W) φ =
    out (mid ρ ν k.2 fun x => (νX x).map fun u => (u, L.label k.1 k.2 u)) D (M, K, W) φ := by
  refine abs (fun u : (Tab fun _ : X => U × Y) × Tab R × Tab V => ((), (u.2.1, part Prod.fst u.1), u.2.2))
    (fun u => ∀ x r, u.1 x = some r → r.2 = L.label k.1 k.2 r.1) ?_ ?_ D φ (M, K, W) hM
  · have : ∀ x (T : Tab fun _ : X => U × Y), (∀ x r, T x = some r → r.2 = L.label k.1 k.2 r.1) →
        ∀ r ∈ (ro (fun x => (νX x).map fun u => (u, L.label k.1 k.2 u)) x T).support,
          ∀ x r', r.2 x = some r' → r'.2 = L.label k.1 k.2 r'.1 := fun x T i r hr => by
      rcases e : T x with _ | v
      · simp only [ro_none _ e, PMF.mem_support_map_iff] at hr
        obtain ⟨_, ⟨u, -, rfl⟩, rfl⟩ := hr
        intro y r'; dsimp only; by_cases h : y = x
        · subst h; simp only [update_self, Option.some.injEq]; rintro rfl; rfl
        · rw [update_of_ne h]; exact i y r'
      · simp only [ro_some _ e, PMF.mem_support_pure_iff] at hr; subst hr; exact i
    rintro (((c | x) | c) | _ | x) u i r hr <;> simp only [mid, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
    · obtain ⟨_, -, rfl⟩ := hr; exact i
    · obtain ⟨r, hr, rfl⟩ := hr; exact this x _ i r hr
    · obtain ⟨_, -, rfl⟩ := hr; exact i
    · subst hr; exact i
    · obtain ⟨r, hr, rfl⟩ := hr; exact this x _ i r hr
  · rintro c ⟨T, K, W⟩ i ψ
    simp only [mean_under]
    rcases c with ((c | x) | c) | _ | x <;>
      simp only [keyed, mid, mean_map, mean_lawWith_map, mean_lawWith_seq, lawWith_call, hashes, mean_lawWith_pure, mean_pure]
    all_goals rcases e : T x with _ | v
    · rw [ro_none _ e, ro_none _ (by simp [part, e])]; simp [part_update]
    · rw [ro_some _ e, ro_some _ (v := v.1) (by simp [part, e])]; simp
    · rw [ro_none _ e, ro_none _ (by simp [part, e])]; simp [part_update]
    · rw [ro_some _ e, ro_some _ (v := v.1) (by simp [part, e])]; simp [i x v e]
theorem keyed_mid (k : Key × Pub) (K) :
    out (under (hashes ρ νX ν) (keyed L k)) D ((), (K, fun _ => none), fun _ => none) φ =
    out (mid ρ ν k.2 fun x => (νX x).map fun u => (u, L.label k.1 k.2 u)) D (fun _ => none, K, fun _ => none) φ :=
  keyed_from ρ νX ν L D φ k (fun _ => none) K _ (by simp)
/-- The real world in the common form. -/
theorem real_mid : out (hashes ρ νX ν) (Prod.fst <$> D.serve (L.realHost j) none) ((fun _ => none, fun _ => none), fun _ => none) φ =
    mean (lawWith (ro ρ) (L.keygen j) fun _ => none) fun r =>
      out (mid ρ ν r.1.2 fun x => (νX x).map fun u => (u, L.label r.1.1 r.1.2 u)) D (fun _ => none, r.2, fun _ => none) φ := by
  rw [real_early, out_seq, mean_left]; simp only [out_serve, keyed_mid]

/-- The ideal host once the public key is made. -/
def drawn (p : Pub) : (c : Tell Pts X) → List (X × Y) → Prog Pts Hs (c.Reply Hs Y Pub × List (X × Y))
  | .pass c, s => (·, s) <$> call c
  | .pub, s => pure (p, s)
  | .label x, s => L.draw p x s
theorem ideal_early (t : St) : out (hashes ρ νX ν) (Prod.fst <$> D.serve (L.idealHost j) (none, [])) t φ =
    out (hashes ρ νX ν) (left (left (L.fake j)) >>= fun p => Prod.fst <$> D.serve (drawn L p) []) t φ := by
  refine (commutes ρ νX ν).early _ (fun c => !(c matches .pass _)) (fun | .pass c, _ => c) ?_ ?_ D [] t φ
  · rintro (c | _ | _) e <;> try cases e
    exact ⟨id, fun u => by simp [Labelling.idealHost], fun _ _ => rfl⟩
  · rintro (c | _ | _) ⟨_ | k, _⟩ e <;> try cases e
    all_goals simp [Labelling.idealHost, Labelling.keyless, drawn]
/-- The world with one more random oracle, for the labels. -/
def wide (μ : PMF Y) : Host (Two Hs fun _ : X => Y) (St × Tab fun _ : X => Y)
  | .inl c, u => (hashes ρ νX ν c u.1).map fun r => (r.1, r.2, u.2)
  | .inr x, u => (ro (fun _ => μ) x u.2).map fun r => (r.1, u.1, r.2)
def reads (p : Pub) : (c : Tell Pts X) → Prog (Pts ⊕ X) (Two Hs fun _ : X => Y) (c.Reply Hs Y Pub)
  | .pass c => call (Sum.inl c) | .pub => pure p | .label x => call (Sum.inr x)
/-- The other half of a row, which nobody reads. -/
def other : Tell Pts X → Prog (Pts ⊕ X) (Two Hs fun _ : X => Y) Unit
  | .pass (.inl (.inr x)) => (fun _ => ()) <$> call (Sum.inr x)
  | .label x => (fun _ => ()) <$> call (Sum.inl (Sum.inl (Sum.inr x)))
  | _ => pure ()
variable {μ : PMF Y}
theorem wide_mid (p : Pub) (M K W) :
    out (fun c => lawWith (wide ρ νX ν μ) (reads p c)) D (((K, part Prod.fst M), W), part Prod.snd M) φ =
    out (mid ρ ν p fun x => (νX x).bind fun u => μ.map (u, ·)) D (M, K, W) φ := by
  have c : Commutes (wide ρ νX ν μ) := commutes_pair (commutes ρ νX ν) (commutes_ro _) (fun _ _ => rfl) fun _ _ => rfl
  have e := c.extra (reads p) other D φ (((K, part Prod.fst M), W), part Prod.snd M)
  simp only [out_via] at e
  refine e.symm.trans (abs (fun u : (Tab fun _ : X => U × Y) × Tab R × Tab V =>
      (((u.2.1, part Prod.fst u.1), u.2.2), part Prod.snd u.1)) (fun _ => True) (by simp) ?_ D φ (M, K, W) trivial)
  rintro c ⟨T, K, W⟩ - ψ
  rcases c with ((c | x) | c) | _ | x <;>
    simp only [reads, other, wide, mid, hashes, lawWith_call, mean_map, mean_lawWith_map, mean_lawWith_pure, mean_lawWith_seq,
      mean_pure]
  all_goals rcases e : T x with _ | v
  · simp only [ro_none _ e, ro_none _ (show part _ T x = none by simp [part, e]), mean_map, mean_bind, part_update]
  · simp only [ro_some _ e, ro_some _ (show part _ T x = some _ by simp [part, e]; rfl), mean_pure]
  · simp only [ro_none _ e, ro_none _ (show part _ T x = none by simp [part, e]), mean_map, mean_bind, part_update]
    exact mean_comm ..
  · simp only [ro_some _ e, ro_some _ (show part _ T x = some _ by simp [part, e]; rfl), mean_pure]
variable (hμ : ∀ p T, L.next p T = μ)
include hμ
theorem drawn_wide (p : Pub) (t : St) : out (under (hashes ρ νX ν) (drawn L p)) D ([], t) φ =
    out (fun c => lawWith (wide ρ νX ν μ) (reads p c)) D (t, fun _ => none) φ := by
  refine (abs (fun u : List (X × Y) × St => (u.2, column u.1)) (fun _ => True) (by simp) ?_ D φ _ trivial).symm
  rintro c ⟨T, u⟩ - ψ
  simp only [mean_under]
  rcases c with c | _ | x <;> simp only [reads, drawn, wide, lawWith_call, mean_map, mean_lawWith_map, mean_lawWith_pure]
  unfold Labelling.draw; split <;> rename_i e
  · rw [ro_some _ (by simp [column, e]; rfl)]; simp
  · rw [ro_none _ (by simp only [column, e]; rfl)]; simp [hμ, mean_lawWith_map, lawWith_sample, column_cons]
theorem drawn_mid (p : Pub) (K) :
    out (under (hashes ρ νX ν) (drawn L p)) D ([], (K, fun _ => none), fun _ => none) φ =
    out (mid ρ ν p fun x => (νX x).bind fun u => μ.map (u, ·)) D (fun _ => none, K, fun _ => none) φ :=
  (drawn_wide ρ νX ν L D φ hμ p _).trans (wide_mid ρ νX ν D φ p (fun _ => none) K _)
/-- The ideal world in the common form. -/
theorem ideal_mid : out (hashes ρ νX ν) (Prod.fst <$> D.serve (L.idealHost j) (none, []))
      ((fun _ => none, fun _ => none), fun _ => none) φ =
    mean (lawWith (ro ρ) (L.fake j) fun _ => none) fun r =>
      out (mid ρ ν r.1 fun x => (νX x).bind fun u => μ.map (u, ·)) D (fun _ => none, r.2, fun _ => none) φ := by
  rw [ideal_early, out_seq, mean_left]; simp only [out_serve, drawn_mid ρ νX ν L D φ hμ]
end Vrf.Transparency.Random
