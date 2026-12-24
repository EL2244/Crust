import Vrf.Hash.Bias.Proof.Relay
import Vrf.Math.Database.Priced
/-! From a game with a checked verifier to the game of the database lemma. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Database
open scoped ENNReal
variable {X Y X' Y' K B τ Q G α Show : Type} {R : Q → Type}

/-- How a point of the hash is read: a stored value, or a map of the answer at a point below. -/
abbrev Reading (X Y X' Y' : Type) := X → Y ⊕ X' × (Y' → Y)
def Reading.hash (rd : Reading X Y X' Y') (g : X' → Y') (x : X) : Y := (rd x).elim id fun u => u.2 (g u.1)
def Reading.direct (rd : Reading X Y X' Y') (x : X) : Program X' Y' Y := (rd x).elim pure fun u => u.2 <$> call u.1
def Reading.asks (rd : Reading X Y X' Y') (B K : Type) (x : X) : Prog (Call X' K) (Call.Reply Y' B) Y :=
  (rd x).elim pure fun u => u.2 <$> call (R := Call.Reply Y' B) (.ask u.1)
def Reading.looks (rd : Reading X Y X' Y') (B K : Type) (x : X) : Prog (Call X' K) (Call.Reply Y' B) Y :=
  (rd x).elim pure fun u => u.2 <$> call (R := Call.Reply Y' B) (.look u.1)
variable {rd : Reading X Y X' Y'}
theorem fixed_direct (g : X' → Y') (p : Program X Y α) : fixed g (p.via rd.direct) = fixed (rd.hash g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih =>
    rw [Prog.via, fixed, ← ih, Reading.direct, Reading.hash]
    cases rd x <;> rfl
theorem plain_asks (x : X) : Law.Plain (· matches .ask _) (rd.asks B K x) 1 := by
  unfold Reading.asks; cases rd x
  · trivial
  · exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem calls_looks {p : Program X Y α} {n} (h : Law.Plain (fun _ => true) p n) (c) : Law.Calls c (p.via (rd.looks B K)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw => cases h
  | ask x k ih =>
    rw [Prog.via, Reading.looks]
    cases rd x with
    | inl y => exact Law.calls_mono (ih y (h.2.2 y)) (Nat.sub_le ..)
    | inr u => exact ⟨(Bool.toNat_le _).trans h.2.1, fun r =>
        Law.calls_mono (ih _ (h.2.2 _)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
variable (Γ : Game X' Y' K B τ Empty)
theorem serve_asks (x : X) (u) : (rd.asks B K x).serve (answer Γ) u = (·, u) <$> rd.direct x := by
  unfold Reading.asks Reading.direct; cases rd x <;> rfl
theorem recorded {g : X' → Y'} {p : Program X Y α} {r} (h : run (rd.hash g) p = some r) (s D) : ∃ D', D ⊆ D' ∧
    fixed g ((p.via (rd.looks B K)).serve (answer Γ) (s, D)) = .pure (r.1, s, D') ∧
    ∀ x ∈ r.2, ∀ u, rd x = .inr u → (u.1, g u.1) ∈ D' := by
  induction p generalizing r D with
  | ret a => cases h; exact ⟨D, subset_rfl, rfl, by simp⟩
  | draw => cases h
  | ask x k ih =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Prog.via, Reading.looks]
    cases e : rd x with
    | inl y =>
      obtain ⟨D', a, b, c⟩ := ih _ hw D
      rw [show rd.hash g x = y by simp [Reading.hash, e]] at b
      exact ⟨D', a, b, List.forall_mem_cons.2 ⟨by simp [e], c⟩⟩
    | inr u =>
      obtain ⟨D', a, b, c⟩ := ih _ hw (insert (u.1, g u.1) D)
      rw [show rd.hash g x = u.2 (g u.1) by simp [Reading.hash, e]] at b
      exact ⟨D', (Finset.subset_insert ..).trans a, b,
        List.forall_mem_cons.2 ⟨fun v hv => by cases e.symm.trans hv; exact a (Finset.mem_insert_self ..), c⟩⟩
variable {Γ} {h : (x : Q) → τ → Prog (Call X' K) (Call.Reply Y' B) (R x × τ)} {h' : (x : Q) → τ → Program X' Y' (R x × τ)}
theorem serve_same (e : ∀ x t D, (h x t).serve (answer Γ) (t, D) = (fun r => (r, r.2, D)) <$> h' x t) (A : Prog Q R α) (t D) :
    (A.serve h t).serve (answer Γ) (t, D) = (fun r => (r, r.2, D)) <$> A.serve h' t := by
  induction A using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]
/-- The database lemma at no loads, for a program in its frame. -/
def Safe (o : Q → Bool) (A : Prog Q R α) (n N : ℕ) (e : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ c, 0 ≤ δ → 0 ≤ c → ∃ e', Pays (Frame.mark o) (framed fun _ : Unit => A) n N 0 1 δ 0 c (e δ c) e'
theorem safe (claim : PricedClaim) (o : Q → Bool) (n : ℕ) : Both (α := α) (R := R) o
    (fun A q => Safe o A n (q + n) fun δ c => (q + n) * δ + c) fun A q => Safe o A n (q + n) fun δ c => ((q + n) * √(10 * δ) + √c) ^ 2 := by
  refine ⟨fun A q hA δ c a b => ⟨0, ?_⟩, fun A q d k hA δ c a b => ⟨0, ?_⟩⟩
  · simpa using claim.1 _ _ _ _ _ q n 0 1 δ 0 c (relayed.2 _ Unit _ _ (fun _ => A) o q fun _ => hA) a le_rfl b
  · have := claim.2 _ _ _ A.framed _ q d k n 0 1 10 δ 0 c ((framed_holds _ _ _ _ A o 1 q d k).2 hA) (by norm_num) a le_rfl b
    rw [framed_shadow] at this
    simpa using this
theorem bridge [Fintype Y'] [Nonempty Y'] {o : Q → Bool} {A : Prog Q R Show} {n N e} (sf : Safe o A n N e) {δ c : ℝ} {cost : τ → ℝ≥0∞} {t : τ}
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (ok : Γ.Priced N δ 0 cost) (top : Γ.top = 1) (st : Γ.start = .pure t)
    (hp : Law.Pointwise o (· matches .ask _) 1 h) (hm : ∀ x s, ¬ o x → Law.Calls (fun c => !c matches .step _) (h x s) 0)
    (same : ∀ x t D, (h x t).serve (answer Γ) (t, D) = (fun r => (r, r.2, D)) <$> h' x t)
    (rd : τ → Reading X Y X' Y') (V : Show → τ → Program X Y α) (hV : ∀ σ t, Law.Plain (fun _ => true) (V σ t) n)
    (E : α → τ → Prop) (win : ∀ g σ t r D, run ((rd t).hash g) (V σ t) = some r →
      (∀ x ∈ r.2, ∀ u, rd t x = .inr u → (u.1, g u.1) ∈ D) → E r.1 t → Γ.wins t D)
    (paid : mean (random (A.serve h' t)) (cost ·.2) ≤ .ofReal c) :
    pr (random do let r ← A.serve h' t; (E · r.2) <$> (V r.1 r.2).via (rd r.2).direct) id ≤ e δ c := by
  obtain ⟨e', sf⟩ := sf δ c hδ hc
  let last σ t : Prog (Call X' K) (Call.Reply Y' B) Bool := (fun _ => true) <$> (V σ t).via ((rd t).looks B K)
  have fit := around_fits h t last hp hm (fun y s => Law.calls_map.2 (calls_looks (hV y s) _)) A
  have key (g : X' → Y') (φ : τ × Entries X' Y' → ℝ≥0∞) : mean (fixed g do
      let s ← sample Γ.start
      Prod.snd <$> ((fun _ => ()) <$> (around h t last).run (framed fun _ => A)).serve (answer Γ) (s, ∅)) φ =
      mean (fixed g (A.serve h' t)) fun r => mean (fixed g (((V r.1 r.2).via ((rd r.2).looks B K)).serve (answer Γ) (r.2, ∅))) (φ ·.2) := by
    rw [st, around_run, fixed_seq, show fixed g (sample (PMF.pure t)) = .pure t from PMF.bind_pure _, PMF.pure_bind]
    simp only [last, Common.serve_map, serve_seq, serve_same same, fixed_map, fixed_seq, mean_map, mean_bind, bind_map_left]
  refine le_trans (pr_le_of (random_le fun g => ?_)) (sf X' Y' K B τ Empty Γ (fun _ => around h t last) cost ok (by simp) top
    (fun _ => fit) (le_trans (random_le fun g => ?_) paid)).1
  · rw [key g fun u => ind (Γ.wins u.1 u.2), fixed_seq, mean_bind]
    refine mean_mono _ fun r _ => ?_
    obtain ⟨w, hw⟩ := run_some ((rd r.2).hash g) (hV r.1 r.2)
    obtain ⟨D, -, a, b⟩ := recorded Γ hw r.2 ∅
    rw [a, fixed_map, fixed_direct, fixed_run hw, mean_map, mean_pure, mean_pure]
    exact ind_mono (win g _ _ _ D hw b)
  · rw [key g fun u => cost u.1]
    refine mean_mono _ fun r _ => ?_
    obtain ⟨w, hw⟩ := run_some ((rd r.2).hash g) (hV r.1 r.2)
    obtain ⟨D, -, a, -⟩ := recorded Γ hw r.2 ∅
    rw [a, mean_pure]
end Vrf.Hash.Bias
