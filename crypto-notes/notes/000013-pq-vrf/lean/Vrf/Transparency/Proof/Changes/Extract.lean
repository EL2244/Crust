import Vrf.Transparency.Proof.Changes.Read
import Vrf.Transparency.Main.Labels
/-! # Extraction of the directory: the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Extract
open Game Classical Common Vrf.Nizk Vrf.Core Merkle Function ENNReal
section General
variable {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool}
theorem calls_weak {o' : Q → Bool} (i : ∀ x, o' x → o x) {p : Prog Q R α} {n : ℕ} (k : Law.Calls o p n) : Law.Calls o' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (k b hb)
  | ask x f ih =>
    have : (o' x).toNat ≤ (o x).toNat := by have := i x; cases h : o' x <;> simp_all
    exact ⟨this.trans k.1, fun r => Law.calls_mono (ih r (k.2 r)) (by omega)⟩
/-- A bad state that each marked call reaches with a chance of at most `ε`. `Inv m` holds with `m` calls left. -/
theorem state_rare {Inv : ℕ → σ → Prop} {Bad : σ → Prop} {ε : ℝ≥0∞}
    (h1 : ∀ x s m, (o x).toNat ≤ m → Inv m s → ¬ Bad s → mean (h x s) (fun r => ind (Bad r.2)) ≤ (o x).toNat * ε)
    (h2 : ∀ x s m, (o x).toNat ≤ m → Inv m s → ∀ r ∈ (h x s).support, Inv (m - (o x).toNat) r.2) {p : Prog Q R α} {n : ℕ}
    (k : Law.Calls o p n) {s : σ} (i : Inv n s) : mean (lawWith h p s) (fun r => ind (Bad r.2)) ≤ ind (Bad s) + n * ε := by
  induction p generalizing n s with
  | ret a => simp [lawWith]
  | draw q f ih => rw [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b (k b hb) i
  | ask x f ih =>
    by_cases b : Bad s
    · rw [ind_pos b]; exact (mean_ind_le_one _ _).trans le_self_add
    rw [lawWith, mean_bind, ind_neg b, zero_add]
    refine (mean_mono _ fun r hr => ih r.1 (k.2 r.1) (h2 x s n k.1 i r hr)).trans ?_
    rw [mean_add_const]
    refine (add_le_add (h1 x s n k.1 i b) le_rfl).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' k.1]
end General

section Host
variable {G I S W Z P K α τ : Type} {R : G → Type} {M : I → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
  (E : (g : G) → τ → PMF (R g × τ)) (μ : (i : I) → PMF (M i)) (ν : (z : Z) → PMF (V z))
abbrev St (Γ : System rel V P K) (τ : Type) (M : I → Type) := Γ.State × (τ × Tab M) × Tab V
/-- The simulated world and the oracles as one host. -/
def th := under (rh (rh E μ) ν) (Γ.idealHost (RG := Two R M) true)
variable {Γ E μ ν}
theorem th_watched (i : I) (s : St Γ τ M) : th Γ E μ ν (.other (.inr i)) s =
    (ro μ i s.2.1.2).map fun r => (r.1, s.1, (s.2.1.1, r.2), s.2.2) := by
  simp only [th, under, System.idealHost, lawWith_map, lawWith_call, rh_inl, rh_inr, PMF.map_comp]; rfl
theorem th_else {c : Try (G ⊕ I) Z S P} (hc : Try.others Sum.isRight c = false) {s : St Γ τ M} {r} (m : r ∈ (th Γ E μ ν c s).support) :
    r.2.2.1.2 = s.2.1.2 := by
  replace m := (PMF.mem_support_map_iff ..).1 m; obtain ⟨a, m, rfl⟩ := m
  rcases c with (g | i) | z | x | ⟨x, π⟩ | _
  · replace m := mem_lawWith_map.1 m; obtain ⟨b, m, rfl⟩ := m
    rw [lawWith_call] at m
    replace m := (PMF.mem_support_map_iff ..).1 m; obtain ⟨b, m, rfl⟩ := m
    replace m := (PMF.mem_support_map_iff ..).1 m; obtain ⟨b, m, rfl⟩ := m
    rfl
  · cases hc
  · exact congrArg Prod.snd (rom_run (own_left _) m).2
  · replace m := mem_lawWith_map.1 m; obtain ⟨b, m, rfl⟩ := m; exact congrArg Prod.snd (rom_run (own_left _) m).2
  · replace m := mem_lawWith_map.1 m; obtain ⟨b, m, rfl⟩ := m; exact congrArg Prod.snd (rom_run (own_left _) m).2
  · obtain rfl := mem_lawWith_pure.1 m; rfl
theorem th_step {c : Try (G ⊕ I) Z S P} {s : St Γ τ M} {r} (m : r ∈ (th Γ E μ ν c s).support) : Γ.Step true c s.1 (r.1, r.2.1) := by
  replace m := (PMF.mem_support_map_iff ..).1 m; obtain ⟨a, m, rfl⟩ := m
  exact lawWith_leaves (Γ.step true c s.1) _ _ m
theorem th_cases (c : Try (G ⊕ I) Z S P) : (∃ i, c = .other (.inr i)) ∨ Try.others Sum.isRight c = false := by
  rcases c with (g | i) | z | x | ⟨x, π⟩ | _ <;> simp [Try.others]
theorem mem_watched {i : I} {s : St Γ τ M} {r} (m : r ∈ (th Γ E μ ν (.other (.inr i)) s).support) : r.2.1 = s.1 ∧
    r.2.2.1.2 = update s.2.1.2 i (some r.1) ∧ (s.2.1.2 i = some r.1 ∨ s.2.1.2 i = none ∧ r.1 ∈ (μ i).support) := by
  rw [th_watched] at m
  replace m := (PMF.mem_support_map_iff ..).1 m; obtain ⟨a, m, rfl⟩ := m
  refine ⟨rfl, (mem_ro μ m).1, ?_⟩
  rcases q : s.2.1.2 i with _ | v
  · rw [ro_none μ q] at m; replace m := (PMF.mem_support_map_iff ..).1 m; obtain ⟨v, m, rfl⟩ := m; exact .inr ⟨rfl, m⟩
  · exact .inl (congrArg some ((mem_ro μ m).2 v q).symm)
theorem watched_at {i : I} {s : St Γ τ M} {r} (m : r ∈ (th Γ E μ ν (.other (.inr i)) s).support) : r.2.2.1.2 i = some r.1 ∧
    (s.2.1.2 i = some r.1 ∨ s.2.1.2 i = none) ∧ ∀ j ≠ i, r.2.2.1.2 j = s.2.1.2 j := by
  rw [(mem_watched m).2.1]; exact ⟨update_self .., (mem_watched m).2.2.imp id (·.1), fun j q => update_of_ne q ..⟩
/-- A property of the table that new entries keep. -/
theorem table_step {A : Tab M → Prop} (hA : ∀ C i, C i = none → ∀ v ∈ (μ i).support, A C → A (update C i (some v)))
    (c : Try (G ⊕ I) Z S P) (s : St Γ τ M) (a : A s.2.1.2) : ∀ r ∈ (th Γ E μ ν c s).support, A r.2.2.1.2 := fun r m => by
  rcases th_cases c with ⟨i, rfl⟩ | q
  · obtain ⟨-, e, q | q⟩ := mem_watched m
    · rwa [e, ← q, update_eq_self]
    · exact e ▸ hA _ _ q.1 _ q.2 a
  · exact th_else q m ▸ a
theorem table_ext (p : Trier (Two R M) V S W P K α) (s : St Γ τ M) : ∀ r ∈ (lawWith (th Γ E μ ν) p s).support, Game.Ext s.2.1.2 r.2.2.1.2 :=
  lawWith_inv (Inv := fun r : St Γ τ M => Game.Ext s.2.1.2 r.2.1.2) (table_step (A := Game.Ext s.2.1.2) fun C i n v _ e y w q => by
    rw [update_of_ne fun a => by subst a; cases (e _ _ q).symm.trans n]; exact e _ _ q) p fun _ _ => id
theorem table_supp (p : Trier (Two R M) V S W P K α) (s : St Γ τ M) (h : ∀ i v, s.2.1.2 i = some v → v ∈ (μ i).support) :
    ∀ r ∈ (lawWith (th Γ E μ ν) p s).support, ∀ i v, r.2.2.1.2 i = some v → v ∈ (μ i).support :=
  lawWith_inv (Inv := fun r : St Γ τ M => ∀ i v, r.2.1.2 i = some v → v ∈ (μ i).support)
    (table_step (A := fun C => ∀ i v, C i = some v → v ∈ (μ i).support) fun C i _ v mv h j w e => by
      by_cases q : j = i
      · subst q; rw [update_self] at e; cases e; exact mv
      · rw [update_of_ne q] at e; exact h _ _ e) p h
theorem table_bad {Bad : Tab M → Prop} {o : I → Bool} {ε : ℝ≥0∞} (c : Try (G ⊕ I) Z S P) (s : St Γ τ M) (nb : ¬ Bad s.2.1.2)
    (h : ∀ i, c = .other (.inr i) → s.2.1.2 i = none → mean (μ i) (fun v => ind (Bad (update s.2.1.2 i (some v)))) ≤ (o i).toNat * ε) :
    mean (th Γ E μ ν c s) (fun r => ind (Bad r.2.2.1.2)) ≤ (Try.others (Sum.elim (fun _ => false) o) c).toNat * ε := by
  rcases th_cases c with ⟨i, rfl⟩ | q
  · rw [th_watched, mean_map]
    rcases q : s.2.1.2 i with _ | v
    · rw [ro_none μ q, mean_map]; exact h i rfl q
    · rw [ro_some μ q, mean_pure, ind_neg nb]; exact zero_le
  · exact (mean_le _ fun r m => (ind_neg (th_else q m ▸ nb)).le).trans zero_le
/-- New entries outside `old` that fall in a set of small chance. -/
theorem late_le {old : I → Prop} {bad : (i : I) → M i → Prop} {o : I → Bool} {ε : ℝ≥0∞}
    (hb : ∀ i, ¬ old i → mean (μ i) (fun v => ind (bad i v)) ≤ (o i).toNat * ε) {p : Trier (Two R M) V S W P K α} {n : ℕ}
    (k : Law.Calls (Try.others (Sum.elim (fun _ => false) o)) p n) (s : St Γ τ M) (h0 : ∀ i v, s.2.1.2 i = some v → old i) :
    mean (lawWith (th Γ E μ ν) p s) (fun r => ind (∃ i v, r.2.2.1.2 i = some v ∧ ¬ old i ∧ bad i v)) ≤ n * ε := by
  refine (state_rare (Inv := fun _ _ => True) (Bad := fun s : St Γ τ M => ∃ i v, s.2.1.2 i = some v ∧ ¬ old i ∧ bad i v)
    (fun c s _ _ _ nb => table_bad (Bad := fun C => ∃ i v, C i = some v ∧ ¬ old i ∧ bad i v) c s nb fun i _ _ => ?_)
    (fun _ _ _ _ _ _ _ => trivial) k trivial).trans_eq (by rw [ind_neg fun ⟨i, v, a, b, _⟩ => b (h0 i v a), zero_add])
  have one {v} : (∃ j w, update s.2.1.2 i (some v) j = some w ∧ ¬ old j ∧ bad j w) → ¬ old i ∧ bad i v := fun ⟨j, w, e, r⟩ => by
    by_cases q : j = i
    · subst q; rw [update_self] at e; cases e; exact r
    · rw [update_of_ne q] at e; exact absurd ⟨j, w, e, r⟩ nb
  by_cases q : old i
  · exact (mean_le _ fun v _ => (ind_neg fun h => (one h).1 q).le).trans zero_le
  · exact (mean_mono _ fun v _ => ind_mono fun h => (one h).2).trans (hb i q)
theorem kept (p : Trier (Two R M) V S W P K α) (k : Law.Calls (· matches .simulate _) p 0) (s : St Γ τ M) :
    ∀ r ∈ (lawWith (th Γ E μ ν) p s).support, r.2.1.simulated = s.1.simulated ∧ (s.1.failed → r.2.1.failed) := fun r m => by
  obtain ⟨_, h⟩ := lawWith_inv_calls (Inv := fun n (r : St Γ τ M) => n = 0 ∧ r.1.simulated = s.1.simulated ∧ (s.1.failed → r.1.failed))
    (fun c u n le ⟨z, a, b⟩ r m => by
      have := th_step m
      subst z
      cases c with
      | other g => exact ⟨by simp, by rw [show r.2.1 = u.1 from this]; exact ⟨a, b⟩⟩
      | hash z => exact ⟨by simp, this.2.1.trans a, fun f => this.2.2.2.1 ▸ b f⟩
      | simulate x => simp at le
      | check x π => exact ⟨by simp, this.2.1.trans a, fun f => this.2.2.2.2.2 (.inl (b f))⟩
      | guesses => exact ⟨by simp, by rw [show r.2.1 = u.1 from congrArg Prod.snd this]; exact ⟨a, b⟩⟩) k ⟨rfl, rfl, id⟩ r m
  exact h.2
variable (Γ E μ ν) in
def ph : (c : (G ⊕ I) ⊕ Z) → St Γ τ M → PMF (Two (Two R M) V c × St Γ τ M) | .inl g => th Γ E μ ν (.other g) | .inr z => th Γ E μ ν (.hash z)
theorem plain_law (p : World (Two R M) V α) (s : St Γ τ M) : lawWith (th Γ E μ ν) (System.plain p) s = lawWith (ph Γ E μ ν) p s := by
  rw [System.plain, lawWith_via]; congr; funext c t; cases c <;> exact lawWith_call ..
end Host

variable {G₀ G X U Y Key Pub Pk D N Z P K σ τ : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
  {s : Setup R₀ X U Y Key Pub Pk N} {Γ : System s.L.rel V P K} {E : (g : G) → τ → PMF (R g × τ)}
  {μ : (i : X ⊕ Point Pk Y D N) → PMF (Two (fun _ => U) (fun _ => N) i)} {ν : (z : Z) → PMF (V z)}
abbrev Both (X U Pk Y D N : Type) : X ⊕ Point Pk Y D N → Type := Two (fun _ => U) fun _ => N
abbrev Mid (X U Key Pk Y D N P σ : Type) := ((Published Pk N P × σ) × Seen X U Pk Y D N) × Bool × Option (Key × Key)
variable (s) (B : World (Hashes R X U Pk Y D N) V (Published Pk N P × σ))
  (B' : σ → List (X × D) → World (Hashes R X U Pk Y D N) V (Lookup X U Y D N P))
def first : Trier (Hashes R X U Pk Y D N) V (Says U Y Pub) (Key × Key) P K (Mid X U Key Pk Y D N P σ) :=
  System.plain (B.serve watch ⟨[], []⟩) >>= fun a => (a, ·) <$> call (Try.check (.direct (s.pub a.1.1.pk) []) a.1.1.pok)
def dir (x : Mid X U Key Pk Y D N P σ) : List (X × D) :=
  x.2.2.elim [] fun w => directory (s.inv w.1 (s.pub x.1.1.1.pk)) s.known s.bits x.1.2 x.1.1.1.root
def second (x : Mid X U Key Pk Y D N P σ) : Trier (Hashes R X U Pk Y D N) V (Says U Y Pub) (Key × Key) P K (Prop × Pk × List Key) := do
  let a := x.1.1.1
  let b ← System.plain (B' x.1.1.2 (dir s x))
  let u : U ← call (Try.other (Sum.inr (Sum.inl b.x)))
  let ok ← (accepts s.zero b.path s.bits a.root a.pk).via fun c => call (Try.other (Sum.inr (Sum.inr c)))
  let r' ← call (Try.check (.direct (s.pub a.pk) b.rows) b.proof)
  pure (x.2.1 ∧ r'.1 ∧ (u, b.path.y) ∈ b.rows ∧ ok ∧ b.path.leaf ≠ find (dir s x) b.x, a.pk, keys (x.2.2.toList ++ r'.2.toList))
theorem game_eq : game (K := K) s B B' = first s B >>= second s B' := by
  simp only [game, first, LawfulMonad.bind_assoc, bind_map_left]; rfl
variable {s B B'}
theorem watch_calls {o : (G ⊕ X ⊕ Point Pk Y D N) ⊕ Z → Bool} {q} (h : Law.Calls o B q) (t) : Law.Calls o (B.serve watch t) q :=
  calls_serve_le (fun c _ => by rcases c with (g | x | a) | z <;> exact Law.calls_map.2 (Hop.calls_call _ le_rfl)) h t
theorem first_others {o q} (h : Law.Calls (Sum.elim o fun _ => false) B q) : Law.Calls (Try.others o) (first (K := K) s B) q :=
  Hop.calls_add (m := 0) (plain_others (watch_calls h _)) fun _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)
theorem second_others {o q a b} (h : ∀ t d, Law.Calls (Sum.elim o fun _ => false) (B' t d) q) (ha : ∀ x, (o (.inr (.inl x))).toNat ≤ a)
    (hb : ∀ x, (o (.inr (.inr x))).toNat ≤ b) (x) : Law.Calls (Try.others o) (second (K := K) s B' x) (q + (a + b * (s.bits.length + 3))) :=
  Hop.calls_add (plain_others (h _ _)) fun _ => Hop.calls_add (Hop.calls_call _ (ha _)) fun _ => Hop.calls_add (m := 0)
    (Hop.calls_via (accepts_calls ..) fun _ => Hop.calls_call _ (by simpa [Try.others] using hb _)) fun _ =>
      Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ le_rfl) fun _ => trivial
theorem first_fits {q} (h : Law.Calls Sum.isRight B q) : (first (K := K) s B).Fits q 0 1 :=
  (Trier.Fits.plain (watch_calls h _)).bind fun _ => (Trier.Fits.check _ _).map _
theorem quiet {α : Type} {o : Try (G ⊕ X ⊕ Point Pk Y D N) Z (Says U Y Pub) P → Bool} (h : ∀ c, o (.other c) = false)
    (p : Prog (Point Pk Y D N) (fun _ => N) α) : Law.Calls o (p.via fun c => call (Try.other (Sum.inr (Sum.inr c))) :
      Trier (Hashes R X U Pk Y D N) V (Says U Y Pub) (Key × Key) P K _) 0 := calls_via_zero (fun _ => Hop.calls_call _ (by simp [h])) _
theorem second_fits {q} (h : ∀ t d, Law.Calls Sum.isRight (B' t d) q) (x) : (second (K := K) s B' x).Fits q 0 1 :=
  (Trier.Fits.plain (h _ _)).bind (q' := 0) (n' := 0) (m' := 1) fun _ => (Trier.Fits.other _).bind (q' := 0) (n' := 0) (m' := 1) fun _ =>
    Trier.Fits.bind (q := 0) (n := 0) (m := 0) (q' := 0) (n' := 0) (m' := 1)
      ⟨quiet (fun _ => rfl) _, quiet (fun _ => rfl) _, quiet (fun _ => rfl) _⟩ fun _ =>
      (Trier.Fits.check _ _).bind fun _ => Trier.Fits.pure (q := 0) (n := 0) (m := 0) _
theorem plain_zero {α : Type} {o : Try (G ⊕ X ⊕ Point Pk Y D N) Z (Says U Y Pub) P → Bool} (h : ∀ c, o (.other c) = false)
    (h' : ∀ c, o (.hash c) = false) (p : World (Hashes R X U Pk Y D N) V α) :
    Law.Calls o (System.plain p : Trier _ V (Says U Y Pub) (Key × Key) P K _) 0 :=
  calls_via_zero (fun c => by cases c <;> exact Hop.calls_call _ (by simp [h, h'])) _
section Zero
variable {o : Try (G ⊕ X ⊕ Point Pk Y D N) Z (Says U Y Pub) P → Bool} (h : ∀ c, o (.other c) = false) (h' : ∀ c, o (.hash c) = false)
  (h'' : ∀ c π, o (.check c π) = false)
include h h' h''
theorem first_zero : Law.Calls o (first (K := K) s B) 0 :=
  Hop.calls_add (n := 0) (m := 0) (plain_zero h h' _) fun _ => Law.calls_map.2 (Hop.calls_call _ (by simp [h'']))
theorem second_zero (x) : Law.Calls o (second (K := K) s B' x) 0 :=
  Hop.calls_add (n := 0) (m := 0) (plain_zero h h' _) fun _ => Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ (by simp [h])) fun _ =>
    Hop.calls_add (n := 0) (m := 0) (quiet h _) fun _ => Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ (by simp [h''])) fun _ => trivial
end Zero

/-- The lists of queries are the table. -/
def Match (t : Seen X U Pk Y D N) (C : Tab (Both X U Pk Y D N)) : Prop :=
  (∀ x u, C (.inl x) = some u ↔ (x, u) ∈ t.names) ∧ ∀ a v, C (.inr a) = some v ↔ (a, v) ∈ t.points
theorem match_one {A B : Type} {f f' : A → Option B} {l : List (A × B)} (h : ∀ a v, f a = some v ↔ (a, v) ∈ l) {a v}
    (q : f a = some v ∨ f a = none) (e : f' a = some v) (e' : ∀ b ≠ a, f' b = f b) (b w) : f' b = some w ↔ (b, w) ∈ (a, v) :: l := by
  by_cases n : b = a
  · subst n
    simp only [e, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and, ← h]
    rcases q with q | q <;> simp [q, eq_comm]
  · simp [e' b n, h, n]
theorem watch_step {q : ℕ} (c) (v : Seen X U Pk Y D N × St Γ τ (Both X U Pk Y D N)) (n : ℕ)
    (le : (Sum.elim Sum.isRight (fun _ => false) c).toNat ≤ n) (h : Match v.1 v.2.2.1.2 ∧ v.1.points.length + n ≤ q) :
    ∀ r ∈ (under (ph Γ E μ ν) watch c v).support, Match r.2.1 r.2.2.2.1.2 ∧ r.2.1.points.length + (n - (Sum.elim Sum.isRight (fun _ => false) c).toNat) ≤ q := by
  intro r m
  obtain ⟨i, j⟩ := h
  obtain ⟨d, md, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases c with (g | x | a) | z <;> obtain ⟨e, me, rfl⟩ := mem_lawWith_map.1 md <;> rw [lawWith_call] at me
  · exact ⟨th_else rfl me ▸ i, j⟩
  · obtain ⟨e1, e2, e3⟩ := watched_at me
    exact ⟨⟨match_one i.1 e2 e1 fun _ q => e3 _ (by simpa using q), fun y w => e3 (.inr y) nofun ▸ i.2 y w⟩, le_trans (by simp) j⟩
  · obtain ⟨e1, e2, e3⟩ := watched_at me
    exact ⟨⟨fun y w => e3 (.inl y) nofun ▸ i.1 y w, match_one i.2 e2 e1 fun _ q => e3 _ (by simpa using q)⟩,
      le_trans (by simp at le ⊢; omega) j⟩
  · exact ⟨th_else rfl me ▸ i, j⟩
theorem first_run {q} (h : Law.Calls (Sum.elim Sum.isRight fun _ => false) B q) {u : St Γ τ (Both X U Pk Y D N)} (h0 : u.2.1.2 = fun _ => none)
    (h1 : u.1.simulated = []) {r} (m : r ∈ (lawWith (th Γ E μ ν) (first s B) u).support) :
    Match r.1.1.2 r.2.2.1.2 ∧ r.1.1.2.points.length ≤ q ∧ r.2.1.simulated = [] ∧
      (r.2.1.failed ∨ Γ.Good [] (.direct (s.pub r.1.1.1.1.pk) []) r.1.2) := by
  obtain ⟨a, ma, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨b, mb, rfl⟩ := mem_lawWith_map.1 m
  rw [lawWith_call] at mb
  have k := (kept _ (plain_zero (fun _ => rfl) (fun _ => rfl) _) _ _ ma).1.trans h1
  have st := th_step mb
  rw [plain_law, lawWith_serve] at ma
  obtain ⟨c, mc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ma
  obtain ⟨n, i1, i2⟩ := lawWith_inv_calls (Inv := fun n (r : Seen X U Pk Y D N × St Γ τ (Both X U Pk Y D N)) =>
    Match r.1 r.2.2.1.2 ∧ r.1.points.length + n ≤ q) watch_step h ⟨by simp [Match, h0], by simp⟩ c mc
  exact ⟨th_else rfl mb ▸ i1, le_of_add_le_left i2, st.2.1.trans k, (Classical.em _).imp id fun n => not_not.1 fun g => n (st.2.2.2.2.2 (.inr (k ▸ g)))⟩
theorem point_run {a} {u : St Γ τ (Both X U Pk Y D N)} {r} (m : r ∈ (lawWith (th Γ E μ ν) ((call a : Prog _ (fun _ => N) _).via
    fun c => call (Try.other (Sum.inr (Sum.inr c)))) u).support) : r.2.2.1.2 (.inr a) = some r.1 := by
  rw [via_call, lawWith_call] at m
  exact (watched_at m).1
theorem climb_run {π : Path Y D N} (l) {u : St Γ τ (Both X U Pk Y D N)} {r} (m : r ∈ (lawWith (th Γ E μ ν) ((climb s.zero π l).via
    fun c => call (Try.other (Sum.inr (Sum.inr c)))) u).support) : Climbs (fun a => r.2.2.1.2 (.inr a)) s.zero π l r.1 := by
  induction l generalizing r with
  | nil =>
    unfold climb at m; unfold Climbs; split at m <;> simp only [*]
    · rw [via_bind] at m
      obtain ⟨a, ma, m⟩ := mem_lawWith_seq.1 m
      exact ⟨a.1, table_ext _ _ _ m _ _ (point_run ma), point_run m⟩
    · exact point_run m
    · obtain rfl := mem_lawWith_pure.1 m; rfl
  | cons a l ih =>
    rw [climb, via_bind] at m
    obtain ⟨a, ma, m⟩ := mem_lawWith_seq.1 m
    exact ⟨a.1, (ih ma).mono fun y => table_ext _ _ _ m (.inr y), point_run m⟩
theorem accepts_run {π : Path Y D N} {root pk} {u : St Γ τ (Both X U Pk Y D N)} {r} (m : r ∈ (lawWith (th Γ E μ ν)
    ((accepts s.zero π s.bits root pk).via fun c => call (Try.other (Sum.inr (Sum.inr c)))) u).support) (ok : r.1) :
    (π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y) ∧ ∃ h, Climbs (fun a => r.2.2.1.2 (.inr a)) s.zero π (s.bits.zip π.sibs) h ∧
      r.2.2.1.2 (.inr (.root pk h)) = some root := by
  simp only [accepts, via_bind] at m
  obtain ⟨a, ma, m⟩ := mem_lawWith_seq.1 m
  obtain rfl := mem_lawWith_pure.1 m
  obtain ⟨b, mb, m⟩ := mem_lawWith_seq.1 ma
  exact ⟨ok.2.1, b.1, (climb_run _ mb).mono fun y => table_ext _ _ _ m (.inr y), ok.2.2 ▸ point_run m⟩
variable (s) in
def Clash (C : Tab (Both X U Pk Y D N)) : Prop := ∃ a v, C (.inr a) = some v ∧ (v = s.zero ∨ ∃ b ≠ a, C (.inr b) = some v)
def Old (t : Seen X U Pk Y D N) : X ⊕ Point Pk Y D N → Prop | .inl x => x ∈ t.names.map (·.1) | .inr a => a ∈ t.points.map (·.1)
variable (s) in
def names (x : Mid X U Key Pk Y D N P σ) : List U :=
  x.2.2.elim [] fun w => (leaves x.1.2.points s.bits x.1.1.1.root).map fun a => s.inv w.1 (s.pub x.1.1.1.pk) a.1
variable (s) in
def LateName (x : Mid X U Key Pk Y D N P σ) : (i : X ⊕ Point Pk Y D N) → Both X U Pk Y D N i → Prop
  | .inl y, u => (¬ ∃ u, y ∈ s.known u) ∧ u ∈ names s x | .inr _, _ => False
def values (x : Mid X U Key Pk Y D N P σ) : List N := x.1.1.1.root :: x.1.2.points.flatMap (kids ·.1)
def LatePoint (x : Mid X U Key Pk Y D N P σ) : (i : X ⊕ Point Pk Y D N) → Both X U Pk Y D N i → Prop
  | .inl _, _ => False | .inr _, v => v ∈ values x
variable (s) in
def Found (r : Pk × List Key) : Prop := ((r.2 ×ˢ r.2).find? fun k => k.1 ≠ k.2 ∧ s.L.opens (s.pub r.1) k.1 ∧ s.L.opens (s.pub r.1) k.2).isSome
theorem second_run (inv : ∀ k p y u, s.inv k p y = u ↔ s.L.label k p u = y) (kn : ∀ u, ∀ x ∈ s.known u, μ (.inl x) = .pure u)
    {x : Mid X U Key Pk Y D N P σ} {u : St Γ τ (Both X U Pk Y D N)} (mt : Match x.1.2 u.2.1.2) (nc : ¬ Clash s u.2.1.2)
    (h1 : u.1.simulated = []) (g : u.1.failed ∨ Γ.Good [] (.direct (s.pub x.1.1.1.pk) []) x.2)
    (sp : ∀ i v, u.2.1.2 i = some v → v ∈ (μ i).support) {r} (m : r ∈ (lawWith (th Γ E μ ν) (second s B' x) u).support)
    (n1 : ¬ ∃ i v, r.2.2.1.2 i = some v ∧ ¬ Old x.1.2 i ∧ LateName s x i v)
    (n2 : ¬ ∃ i v, r.2.2.1.2 i = some v ∧ ¬ Old x.1.2 i ∧ LatePoint x i v) (win : r.1.1) : r.2.1.failed ∨ Found s r.1.2 := by
  have ext := table_ext _ _ _ m
  have sp' := table_supp _ _ sp _ m
  have fl := (kept _ (second_zero (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _) _ _ m).2
  refine (Classical.em _).imp id fun nf => ?_
  obtain ⟨b, mb, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨v, mv, m⟩ := mem_lawWith_seq.1 m
  have e1 := table_ext _ _ _ m
  obtain ⟨ok, mo, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨c, mc, m⟩ := mem_lawWith_seq.1 m
  obtain rfl := mem_lawWith_pure.1 m
  obtain ⟨w1, w2, w3, w4, w5⟩ := win
  rw [lawWith_call] at mv mc
  have k : ok.2.1.simulated = [] := ((kept _ (quiet (fun _ => rfl) _) _ _ mo).1.trans (congrArg _ (mem_watched mv).1)).trans
    ((kept _ (plain_zero (fun _ => rfl) (fun _ => rfl) _) _ _ mb).1.trans h1)
  obtain ⟨w, hw, o1, -⟩ := System.good_nil.1 (g.resolve_left fun f => nf (fl f)) w1
  obtain ⟨w', hw', o2, -, lb⟩ := System.good_nil.1 (not_not.1 fun g => nf ((th_step mc).2.2.2.2.2 (.inr (k ▸ g)))) w2
  by_contra no
  have same : w.1 = w'.1 := by_contra fun ne => no (List.find?_isSome.2 ⟨(w.1, w'.1), List.pair_mem_product.2 (by
    simp only [keys, Option.mem_def.1 hw, show c.1.2 = _ from hw']; simp), by simpa using ⟨ne, o1, o2⟩⟩)
  have cu : c.2.2.1.2 (.inl b.1.x) = some v.1 := e1 _ _ (watched_at mv).1
  obtain ⟨ot, h, cl, rt⟩ := accepts_run mo w4
  rw [← th_else rfl mc] at cl rt
  have f : Fair (fun a => c.2.2.1.2 (.inr a)) s.zero x.1.2.points (· ∈ values x) :=
    ⟨fun e me e' me' q => by_contra fun ne => nc ⟨_, _, (mt.2 _ _).2 me, .inr ⟨_, Ne.symm ne, q ▸ (mt.2 _ _).2 me'⟩⟩,
      fun e me q => nc ⟨_, _, (mt.2 _ _).2 me, .inl q⟩, fun a y q t => by
        obtain ⟨e, me, rfl⟩ := List.mem_map.1 (not_not.1 fun n => n2 ⟨.inr a, y, q, n, t⟩)
        obtain rfl : e.2 = y := Option.some.inj ((ext _ _ ((mt.2 _ _).2 me)).symm.trans q)
        exact me,
      fun e me y q => .tail _ (List.mem_flatMap.2 ⟨e, me, q⟩)⟩
  have p := f.pre rt (.head _)
  have bl := f.below ot _ _ cl (p.2 h (.head _))
  have iv : s.inv w.1 (s.pub x.1.1.1.pk) b.1.path.y = v.1 := (inv ..).2 (same ▸ lb _ w3)
  have kv {y} (q : b.1.x ∈ s.known y) : v.1 = y := by simpa [kn _ _ q] using sp' _ _ cu
  have sv {y} (q : (b.1.x, y) ∈ x.1.2.names) : v.1 = y := Option.some.inj (cu.symm.trans (ext _ _ ((mt.1 _ _).2 q)))
  refine w5 (find_eq_some (fun d md => ?_) fun d q => ?_).symm 
  · simp only [dir, Option.mem_def.1 hw, Option.elim, mem_directory] at md
    obtain ⟨y, my, q⟩ := md
    have := (inv ..).1 (q.elim kv sv).symm
    rw [(inv ..).1 iv] at this
    rw [← bl, this]; exact (mem_leaves p.1).1 my
  · simp only [dir, Option.mem_def.1 hw, Option.elim, mem_directory]
    have my := (mem_leaves p.1).2 (bl.trans q)
    refine ⟨_, my, iv ▸ ?_⟩
    by_cases a : ∃ y, b.1.x ∈ s.known y
    · exact .inl (kv a.choose_spec ▸ a.choose_spec)
    · obtain ⟨e, me, q⟩ := List.mem_map.1 (not_not.1 fun n => n1 ⟨.inl b.1.x, v.1, cu, n, a, by
        simp only [names, show x.2.2 = _ from hw, Option.elim]; exact List.mem_map.2 ⟨_, my, iv⟩⟩)
      have : (b.1.x, e.2) ∈ x.1.2.names := q ▸ me
      exact .inr (sv this ▸ this)
theorem spread_le {p : PMF U} {δ : ℝ} (h0 : 0 ≤ δ) (h : Spread p δ) (l : List U) :
    mean p (fun u => ind (u ∈ l)) ≤ l.length * .ofReal δ := by
  refine (mean_mono _ fun u _ => ind_mono fun m => (⟨u, List.mem_toFinset.2 m, rfl⟩ : ∃ a ∈ l.toFinset, u = a)).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal δ) fun a _ => ?_).trans ?_))
  · rw [mean_ind, show {u | u = a} = {a} from rfl, PMF.toOuterMeasure_apply_singleton]
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) h0).2 (h a)
  · rw [nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 (List.toFinset_card_le l)) _
attribute [-instance] instDecidableEqSum
variable [Fintype N] [Nonempty N]
theorem unif_le (l : List N) {k : ℕ} (h : l.length ≤ k) : mean (unif N) (fun v => ind (v ∈ l)) ≤ k / Fintype.card N := by
  simpa using mean_unif_set (l.toFinset : Set N) k (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 ((List.toFinset_card_le l).trans h))
theorem clash_le (hμ : ∀ a, μ (.inr a) = unif N) {α : Type} {p : Trier (Hashes R X U Pk Y D N) V (Says U Y Pub) (Key × Key) P K α} {q}
    (k : Law.Calls (Try.others Sum.isRight) p q) {u : St Γ τ (Both X U Pk Y D N)} (h0 : u.2.1.2 = fun _ => none) :
    mean (lawWith (th Γ E μ ν) p u) (fun r => ind (Clash s r.2.2.1.2)) ≤ q * (q / Fintype.card N) := by
  have e : (Sum.isRight : G ⊕ X ⊕ Point Pk Y D N → Bool) = Sum.elim (fun _ => false) fun _ => true := by funext c; cases c <;> rfl
  rw [e] at k
  refine (state_rare (Inv := fun m (r : St Γ τ (Both X U Pk Y D N)) => ∃ l : List N, l.length + m ≤ q ∧ ∀ a v, r.2.1.2 (.inr a) = some v → v ∈ l)
    (Bad := fun r => Clash s r.2.1.2) (fun c r m le ⟨l, len, hl⟩ nb => table_bad c r nb fun i ec n => ?_) (fun c r m le ⟨l, len, hl⟩ t mt => ?_) k
    ⟨[], by simp, by simp [h0]⟩).trans_eq (by rw [ind_neg (by simp [Clash, h0]), zero_add])
  · subst ec
    rcases i with x | a
    · exact (mean_le _ fun v _ => (ind_neg fun h => nb (by simpa [Clash] using h)).le).trans zero_le
    · rw [hμ, Bool.toNat_true, Nat.cast_one, one_mul]
      refine (mean_mono _ fun v _ => ind_mono fun ⟨b, w, e1, e2⟩ => ?_).trans (unif_le (s.zero :: l) (by simp [Try.others] at le ⊢; omega))
      have old : ∀ {b w}, b ≠ a → update r.2.1.2 (.inr a) (some v) (.inr b) = some w → r.2.1.2 (.inr b) = some w := fun q e => by
        simpa [q] using e
      have new {w} (e : update r.2.1.2 (.inr a) (some v) (.inr a) = some w) : v = w := by simpa using e
      by_cases q : b = a
      · subst q
        obtain rfl := new e1
        exact e2.elim (· ▸ .head _) fun ⟨d, ne, e⟩ => .tail _ (hl d _ (@old d _ ne e))
      · rcases e2 with z | ⟨d, ne, e⟩
        · exact absurd ⟨b, w, old q e1, .inl z⟩ nb
        · by_cases q' : d = a
          · subst q'; exact new e ▸ .tail _ (hl _ _ (old q e1))
          · exact absurd ⟨b, w, old q e1, .inr ⟨d, ne, old q' e⟩⟩ nb
  · rcases th_cases c with ⟨x | a, rfl⟩ | q
    · exact ⟨l, by omega, fun b v e => hl b v ((watched_at mt).2.2 (.inr b) nofun ▸ e)⟩
    · refine ⟨t.1 :: l, by simp [Try.others] at le ⊢; omega, fun b v e => ?_⟩
      by_cases q : b = a
      · subst q; exact Option.some.inj ((watched_at mt).1.symm.trans e) ▸ .head _
      · exact .tail _ (hl b v ((watched_at mt).2.2 (.inr b) (by simpa using q) ▸ e))
    · exact ⟨l, by omega, th_else q mt ▸ hl⟩
theorem values_length (x : Mid X U Key Pk Y D N P σ) : (values x).length ≤ 2 * x.1.2.points.length + 1 := by
  simp only [values, List.length_cons, add_le_add_iff_right]
  induction x.1.2.points with
  | nil => simp
  | cons a l ih => have : (kids a.1).length ≤ 2 := by cases a.1 <;> simp [kids]
                   simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem names_length (x : Mid X U Key Pk Y D N P σ) : (names s x).length ≤ x.1.2.points.length := by
  unfold names; cases x.2.2
  · exact zero_le
  · simpa using leaves_length _ _
theorem run_le (inv : ∀ k p y u, s.inv k p y = u ↔ s.L.label k p u = y) (kn : ∀ u, ∀ x ∈ s.known u, μ (.inl x) = .pure u) {δ : ℝ}
    (sp : ∀ x, (∃ u, x ∈ s.known u) ∨ Spread (μ (.inl x)) δ) (h0 : 0 ≤ δ) (hμ : ∀ a, μ (.inr a) = unif N) {q q'}
    (k : Law.Calls (Sum.elim Sum.isRight fun _ => false) B q) (k' : ∀ t d, Law.Calls (Sum.elim Sum.isRight fun _ => false) (B' t d) q')
    {u : St Γ τ (Both X U Pk Y D N)} (e : u.2.1.2 = fun _ => none) (h1 : u.1.simulated = []) :
    mean (lawWith (th Γ E μ ν) (game s B B') u) (fun r => ind r.1.1) ≤
      mean (lawWith (th Γ E μ ν) (game s B B') u) (fun r => ind r.2.1.failed) +
      mean (lawWith (th Γ E μ ν) (game s B B') u) (fun r => ind (Found s r.1.2)) + ((q' + 1 : ℕ) * (q * .ofReal δ) +
        ((q' + s.bits.length + 3 : ℕ) * ((2 * q + 1 : ℕ) / Fintype.card N) + q * (q / Fintype.card N))) := by
  rw [← add_assoc, ← add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (clash_le (s := s) (E := E) (ν := ν) hμ (first_others (s := s) k) e))
  rw [game_eq, mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_seq, ← mean_add, ← mean_add_const, ← mean_add_const, ← mean_add]
  refine mean_mono _ fun x mx => ?_
  obtain ⟨mt, len, sm, g⟩ := first_run k e h1 mx
  have old : ∀ i v, x.2.2.1.2 i = some v → Old x.1.1.2 i := by
    rintro (i | i) v h
    exacts [List.mem_map_of_mem (f := (·.1)) ((mt.1 _ _).1 h), List.mem_map_of_mem (f := (·.1)) ((mt.2 _ _).1 h)]
  have weak {o : X ⊕ Point Pk Y D N → Bool} (t d) : Law.Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) (B' t d) q' :=
    calls_weak (by rintro ((_ | _) | _) <;> simp) (k' t d)
  have b1 := late_le (E := E) (ν := ν) (μ := μ) (bad := LateName s x.1) (o := Sum.isLeft) (ε := q * .ofReal δ) (by
    rintro (y | a) _
    · by_cases n : ∃ u, y ∈ s.known u
      · simp [LateName, n, ind]
      · simpa [LateName, n] using (spread_le h0 ((sp y).resolve_left n) _).trans
          (mul_le_mul_left (Nat.cast_le.2 ((names_length x.1).trans len)) _)
    · simp [LateName, ind]) (second_others (s := s) (a := 1) (b := 0) weak (fun _ => le_rfl) (fun _ => le_rfl) x.1) x.2 old
  have b2 := late_le (E := E) (ν := ν) (μ := μ) (bad := LatePoint x.1) (o := Sum.isRight) (ε := (2 * q + 1 : ℕ) / Fintype.card N) (by
    rintro (y | a) _
    · simp [LatePoint, ind]
    · simpa [LatePoint, hμ] using unif_le _ ((values_length x.1).trans (by omega : _ ≤ 2 * q + 1)))
    (second_others (s := s) (a := 0) (b := 1) weak (fun _ => le_rfl) (fun _ => le_rfl) x.1) x.2 old
  simp only [zero_mul, add_zero, zero_add, one_mul, ← add_assoc] at b1 b2
  by_cases nc : Clash s x.2.2.1.2
  · rw [ind_pos nc]; exact (mean_ind_le_one ..).trans le_add_self
  refine le_trans ?_ (le_self_add.trans' (add_le_add (add_le_add le_rfl b1) b2))
  simp only [← mean_add]
  refine mean_mono _ fun r m => (ind_mono fun win => ?_).trans ((ind_or_le ..).trans (add_le_add ((ind_or_le ..).trans
    (add_le_add (ind_or_le ..) le_rfl)) le_rfl))
  refine (Classical.em _).symm.imp (fun n2 => (Classical.em _).symm.imp (fun n1 => ?_) id) id
  exact second_run inv kn mt nc sm g (table_supp _ _ (by simp [e]) _ mx) m n1 n2 win
theorem extracts_proof : Extracts := by
  intro G₀ X U Y Key Pub Pk N R₀ _ _ s μ δ inv kn sp h0 G D Z P K σ R V Γ E ν B B' W Q
  refine ⟨fun q q' ⟨k, k'⟩ => ?_, fun q q' ⟨k, k'⟩ => ?_, fun o q q' ⟨k, k'⟩ => ?_⟩
  · have ans : W.answer = rh (rh E.answer fun | .inl x => μ x | .inr _ => unif N) ν := by
      funext c u; rcases c with (g | x) | z <;> rfl
    have c0 : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
    have e (φ : (Prop × Pk × List Key) × Γ.State → Prop) : W.Pr (φ <$> Γ.ideal true (game s B B')) = (mean W.start fun u => mean (lawWith
        (th Γ E.answer (fun | .inl x => μ x | .inr _ => unif N) ν) (game s B B') (⟨Γ.start, [], [], [], False, False⟩, u))
          fun r => ind (φ (r.1, r.2.1))).toReal := by
      rw [Env.pr_eq_mean]
      exact congrArg _ (congrArg _ (funext fun u => by rw [mean_lawWith_map, System.ideal, ans]; exact mean_lawWith_serve ..))
    rw [System.simExt, finder, Functor.map_map, add_assoc, e, e, e]
    simp only [Option.isSome_map]
    rw [← toReal_add (mean_ne_top _ fun _ => mean_ind_le_one ..) (mean_ne_top _ fun _ => mean_ind_le_one ..)]
    refine toReal_le_add_ofReal (add_ne_top.2 ⟨mean_ne_top _ fun _ => mean_ind_le_one .., mean_ne_top _ fun _ => mean_ind_le_one ..⟩)
      (by positivity) ?_
    rw [← mean_add, ← mean_add_const]
    refine mean_mono _ fun u hu => (run_le (E := E.answer) inv kn sp h0 (fun _ => rfl) (calls_weak (by rintro ((_ | _) | _) <;> simp) k)
      (fun t d => calls_weak (by rintro ((_ | _) | _) <;> simp) (k' t d)) ?_ rfl).trans (add_le_add le_rfl (le_of_eq ?_))
    · obtain ⟨_, hs', rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      obtain ⟨_, _, hs'⟩ := (PMF.mem_support_bind_iff ..).1 hs'
      obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs'
      exact (PMF.mem_support_pure_iff ..).1 m
    · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos c0, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div]
      congr 2
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (by positivity)]; push_cast; rfl
      · rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
  · have f : (game (K := K) s B B').Fits (q + q') 0 2 := game_eq s B B' ▸ (first_fits k).bind (second_fits k')
    exact ⟨f, game_eq (K := K) s B B' ▸ Hop.calls_add (n := 0) (m := 0) (first_zero (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl)
      (second_zero (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl), fun g np nv ns lw => Law.calls_map.2 (by simpa using lw.ideal_calls true f)⟩
  · refine Law.calls_map.2 (Γ.ideal_others true ?_)
    rw [game_eq]
    exact Hop.calls_le (first_others k) (second_others (a := 1) (b := 1) k' (fun _ => Bool.toNat_le _) fun _ => Bool.toNat_le _) (by omega)
theorem alternating_proof : Extract.Alternating := by
  intro X Key S F Pk N _ _ _ _ _ _ _ _ E pub zero bits
  refine extracts_proof _ _ _ _ _ _ _ _ _ _ _ _ (fun k p y u => ?_) (by simp) (fun _ => .inr fun a => by simp) (by positivity)
  simp only [Alternating.labelling, label, div_eq_iff p.α.ne_zero, sub_eq_iff_eq_add, mul_comm u]
  split
  · rw [Equiv.symm_apply_eq, eq_comm]
  · rw [Equiv.symm_apply_eq, eq_comm]
theorem block_proof : Extract.Block := by
  intro X Key S B Pk N _ _ _ _ _ _ _ _ E d pub zero bits
  refine extracts_proof _ _ _ _ _ _ _ _ _ _ _ _ (fun k p y u => ?_) (fun u x m => ?_) (fun x => .inl ⟨d.pad x, ?_⟩) le_rfl
  · simp only [Block.labelling, blockLabel, sub_eq_iff_eq_add]; rw [Equiv.symm_apply_eq, eq_comm]
  · exact congrArg _ ((d.inj.isPartialInv _ _).1 (by simpa using m))
  · simp [partialInv_left d.inj]
end Vrf.Transparency.Extract
