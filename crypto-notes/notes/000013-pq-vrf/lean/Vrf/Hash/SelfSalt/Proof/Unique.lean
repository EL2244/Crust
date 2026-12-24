import Vrf.Hash.SelfSalt.Proof.Rule
import Vrf.Hash.SelfSalt.Proof.Lists
/-! Theorem 4 and the outsider, from the two rules. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Hash.Bias
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X Msg I V α β : Type} {w : ℕ}

theorem random_le_add {p : Code X α} {p₁ : Code X β} {p₂ : Code X V} {φ φ₁ φ₂}
    (h : ∀ g, mean (fixed g p) φ ≤ mean (fixed g p₁) φ₁ + mean (fixed g p₂) φ₂) :
    mean (random p) φ ≤ mean (random p₁) φ₁ + mean (random p₂) φ₂ := by
  let q : Code X (β × V) := p₁ >>= fun x => (x, ·) <$> p₂
  refine (random_le (p' := q) (φ' := fun r => φ₁ r.1 + φ₂ r.2) fun g => (h g).trans_eq ?_).trans ?_
  · simp [q, fixed_seq, Bias.fixed_map, mean_add]
  · rw [mean_add]
    exact add_le_add (random_le fun g => by simp [q, fixed_seq, Bias.fixed_map])
      (random_le fun g => by simp [q, fixed_seq, Bias.fixed_map])
section Fixed
variable {g : X → Node}
theorem fixed_pure (a : α) : fixed g (pure a : Code X α) = .pure a := rfl
theorem fixed_sample (p : PMF α) : fixed g (sample p : Code X α) = p := PMF.bind_pure p
theorem fixed_mapM {f : α → Code X β} {f' : α → β} (h : ∀ a, fixed g (f a) = .pure (f' a)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map f') := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, fixed_seq, Bias.fixed_map, h, ih, fixed_pure, PMF.pure_map]
theorem mem_each {n} {f : Fin n → Code X α} {v} (h : v ∈ (fixed g (each n f)).support) (i) : v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each, fixed_seq, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨a, ha, u, hu, rfl⟩ := h
    exact Fin.cases ha (fun i => ih hu i) i
variable {F : ℕ → V → V → Code X V} {f : ℕ → V → V → V} (h : ∀ j a b, fixed g (F j a b) = .pure (f j a b))
include h
theorem fixed_fill (i k y z) : fixed g (fill F i k y z) = .pure (fill (M := Id) f i k y z) := by
  induction k generalizing y z with
  | zero => rfl
  | succ k ih => simp only [fill, fixed_seq, h, ih, PMF.pure_bind]; rfl
theorem fixed_replay (i l) : fixed g (replay F i l) = .pure (replay (M := Id) f i l) := by
  induction l generalizing i with
  | nil => rfl
  | cons m l ih => cases m <;> simp only [replay, fixed_seq, Bias.fixed_map, fixed_fill h, ih, PMF.pure_bind, PMF.pure_map] <;> rfl
theorem fixed_follow [DecidableEq V] (i u v l) : fixed g (follow F i u v l) = .pure (follow (M := Id) f i u v l) := by
  induction l generalizing i u v with
  | nil => rfl
  | cons m l ih =>
    cases m
    · rw [follow_next]; simp only [follow, fixed_seq, h, PMF.pure_bind]
      split <;> simp only [Bias.fixed_map, ih, PMF.pure_map, fixed_pure]
    · rw [follow_jump]; simp only [follow, fixed_seq, fixed_fill h, PMF.pure_bind]
      split <;> simp only [Bias.fixed_map, ih, PMF.pure_map, fixed_pure]
end Fixed
theorem calls_seq {p : Code X α} {f : α → Code X β} {a b} (h : Calls p a) (k : ∀ x, Calls (f x) b) : Calls (p >>= f) (a + b) :=
  Law.calls_bind.2 (Law.spends_of_calls h (by omega) fun x m l => Law.calls_mono (k x) (by omega))
theorem calls_each {n} {f : Fin n → Code X α} {a} (h : ∀ i, Calls (f i) a) : Calls (each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact Law.calls_mono (calls_seq (h 0) fun _ => Law.calls_map.2 (ih fun i => h i.succ)) (by rw [Nat.succ_mul]; omega)
section Calls
variable {F : ℕ → V → V → Code X V} (h : ∀ j a b, Calls (F j a b) 1)
include h
theorem calls_fill (i k y z) : Calls (fill F i k y z) k := by
  induction k generalizing y z with
  | zero => trivial
  | succ k ih => exact Law.calls_mono (calls_seq (h ..) fun _ => Law.calls_map.2 (ih ..)) (by omega)
theorem calls_replay (i l) : Calls (replay F i l) (skips [l]) := by
  induction l generalizing i with
  | nil => trivial
  | cons m l ih =>
    rw [skips_cons]
    cases m
    · exact Law.calls_map.2 (Law.calls_mono (ih _) (by omega))
    · exact Law.calls_mono (calls_seq (calls_fill h ..) fun _ => Law.calls_map.2 (ih _)) (by simp [Move.skips])
end Calls
theorem calls_mapM {f : α → Code X β} {c : α → ℕ} (h : ∀ a, Calls (f a) (c a)) (l : List α) : Calls (l.mapM f) (l.map c).sum := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons, List.map_cons, List.sum_cons]; exact calls_seq (h a) fun _ => Law.calls_map.2 ih
theorem skips_eq (r : List (List (Move V))) : skips r = (r.map fun l => skips [l]).sum := by
  induction r with
  | nil => rfl
  | cons l r ih => rw [List.map_cons, List.sum_cons, ← ih]; simp [skips]

variable [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X)
theorem calls_step (ρ j a b) : Calls (step (oracle e) ρ j a b) 1 := ⟨le_rfl, fun _ => trivial⟩
/-- The check under the fixed oracle g. -/
abbrev checkAt (g : X → Node) (k : Key w) : List (Move (Str w)) → Option (List (Str w)) := follow (M := Id) (at_ e g k.salt) 0 k.u k.v
theorem fixed_check (g k r) : fixed g (check (oracle e) k r) = .pure (checkAt e g k r) := fixed_follow (fixed_step e g _) ..
abbrev Shows (w : ℕ) := Key w × Set (List (Str w))
def Valid (g : X → Node) (c : Shows w) : Prop := ∀ h ∈ c.2, History (at_ e g c.1.salt) 0 c.1.u c.1.v h
def pickPair (c : Shows w) : Pair w := if h : Split c.1.u c.1.v c.2 then
    let x := at' c.1.u c.1.v; let t := h.choose.2.2
    ⟨c.1.salt, t + 1, x h.choose.1 (t + 1), x h.choose.1 (t + 2), x h.choose.2.1 (t + 2), x h.choose.1 (t + 3)⟩
  else ⟨0, 0, 0, 0, 0, 0⟩
def pickMany (c : Shows w) : Many w := if h : Crowd c.1.u c.1.v c.2 then (c.1.salt, h.choose.1 + 1, h.choose.2) else (0, 0, 0, 0, ∅)
theorem both_pick {g} {c : Shows w} (v : Valid e g c) (h : Split c.1.u c.1.v c.2) : Both e g (pickPair c) := by
  obtain ⟨hg, hh, l, l', a, b, d⟩ := h.choose_spec
  rw [pickPair, dif_pos h]
  have x := (v _ hg).link (Nat.lt_of_succ_lt l); have y := (v _ hh).link l'
  rw [a, b] at y
  exact ⟨d, x.trans y.symm, (v _ hg).link l⟩
theorem full_pick {g} {c : Shows w} (v : Valid e g c) (h : Crowd c.1.u c.1.v c.2) : Full e g (pickMany c) := by
  obtain ⟨n, k⟩ := h.choose_spec
  rw [pickMany, dif_pos h]
  refine ⟨n, fun b hb => ?_⟩
  obtain ⟨u, hu, l, x, y, z⟩ := k b hb
  have := (v _ hu).link l
  rwa [x, y, z] at this
variable {A : I → Code X α} {n₁ n₂ : ℕ} {a b a' b' : ℝ} {pre : Code X I} {post : I → α → Code X (Shows w)} {p : Code X Prop}
theorem split_le (r : Rule w A (n₁ + n₂ + 2) a b) (h₁ : Calls pre n₁) (h₂ : ∀ i a, Calls (post i a) n₂)
    (hp : ∀ g, mean (fixed g p) ind ≤ mean (fixed g (pre >>= fun i => A i >>= post i)) fun c =>
      ind (Valid e g c ∧ Split c.1.u c.1.v c.2)) : (rom X).Pr p ≤ 8 * a := by
  refine le_trans ?_ (both_le e (post := fun i a => pickPair <$> post i a) r h₁ fun i a => Law.calls_map.2 (h₂ i a))
  rw [rom_pr, both_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (random_le fun g => (hp g).trans ?_)
  simp only [fixed_seq, Bias.fixed_map, mean_bind, mean_map, fixed_checks, mean_pure]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono fun k => both_pick e k.1 k.2
def fullTest (c : Many w) : Code X Prop :=
  (fun ys => c.2.2.2.2.card = 32 ∧ ∀ y ∈ ys, y = c.2.2.1) <$> c.2.2.2.2.toList.mapM (step (oracle e) c.1 c.2.1 c.2.2.2.1)
theorem fixed_full (c g) : fixed g (fullTest e c) = .pure (Full e g c) := by
  rw [fullTest, Bias.fixed_map, fixed_mapM (fixed_step e g _ _ _), PMF.pure_map]; simp [Full]
theorem unsound_le (r : Rule w A (n₁ + n₂ + 2) a b) (r' : Rule w A (n₁ + n₂ + 32) a' b') (h₁ : Calls pre n₁)
    (h₂ : ∀ i a, Calls (post i a) n₂) (hp : ∀ g, mean (fixed g p) ind ≤ mean (fixed g (pre >>= fun i => A i >>= post i)) fun c =>
      ind (Valid e g c ∧ ¬ Sound c.2)) : (rom X).Pr p ≤ 8 * a + b' := by
  refine le_trans ?_ (add_le_add (both_le e (post := fun i a => pickPair <$> post i a) r h₁ fun i a => Law.calls_map.2 (h₂ i a))
    (crowd_le e (post := fun i a => pickMany <$> post i a) r' h₁ (fun i a => Law.calls_map.2 (h₂ i a)) _ (fixed_full e)))
  rw [rom_pr, both_eq]
  refine toReal_le_add (mean_ne_top _ ind_le_one) (mean_ne_top _ ind_le_one) (random_le_add fun g => (hp g).trans ?_)
  simp only [fixed_seq, Bias.fixed_map, mean_bind, mean_map, fixed_checks, fixed_full, mean_pure, ← mean_add]
  refine mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun c _ => (ind_mono fun k => ?_).trans (ind_or_le ..)
  exact (unsound c.1.u c.1.v k.2).imp (both_pick e k.1) (full_pick e k.1)

theorem forks_le {A : Unit → Code X (Key w × List (List (Move (Str w))))} {s} (r : Rule w A (s + 2) a b) (r' : Rule w A (s + 32) a' b') :
    forks e s (A ()) ≤ 8 * a + b' := by
  refine unsound_le e (A := A) (pre := pure ()) (n₁ := 0) (n₂ := s) (post := fun _ c => if skips c.2 ≤ s then
    (fun l => (c.1, {h | h ∈ l})) <$> c.2.mapM (replay (step (oracle e) c.1.salt) 0) else pure (c.1, ∅))
    (by rwa [zero_add]) (by rwa [zero_add]) trivial (fun _ c => ?_) fun g => ?_
  · split
    · exact Law.calls_map.2 (Law.calls_mono (calls_mapM (calls_replay (calls_step e _) 0) _) (by rwa [← skips_eq]))
    · trivial
  simp only [fixed_seq, fixed_pure, fixed_mapM (fixed_check e g _), mean_bind, mean_pure]
  refine mean_mono _ fun c _ => ?_
  by_cases k : skips c.2 ≤ s; swap
  · simp [k]
  simp only [if_pos k, Bias.fixed_map, fixed_mapM (fixed_replay (fixed_step e g _) 0), mean_map, mean_pure]
  refine ind_mono fun ⟨_, n, u⟩ => ?_
  have z (r) (hr : r ∈ c.2) : checkAt e g c.1 r = some (replay (M := Id) (at_ e g c.1.salt) 0 r) := by
    cases h : checkAt e g c.1 r with
    | none => exact (n (List.mem_map.2 ⟨r, hr, h⟩)).elim
    | some l => rw [(follow_some h).2.2]
  rw [List.map_congr_left z] at u
  refine ⟨fun h hh => ?_, by simpa using u⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hh
  exact (follow_some (z r hr)).1
theorem calls_keygen (N) : Calls (keygen e N) (N + 1) := fun _ _ _ _ _ _ => Law.calls_map.2 (calls_fill (calls_step e _) ..)
theorem mem_keygen {g N} {k : Key w × List (Str w)} (h : k ∈ (fixed g (keygen e N)).support) :
    History (at_ e g k.1.salt) 0 k.1.u k.1.v (k.2.drop 2) ∧ (k.2.drop 2).length = N + 1 := by
  simp only [keygen, chain, fixed_seq, fixed_sample, fixed_fill (fixed_step e g _), fixed_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  obtain ⟨ρ, -, y, -, z, -, _, rfl, rfl⟩ := h
  obtain ⟨u, v, c, k, n, s⟩ := fill_spec (at_ e g ρ) 0 (N + 1) y z
  rw [k]
  exact ⟨by simpa using (s []).2 trivial, n⟩
theorem outsider_le {n N s} {A : _ → Code X (Fin n × List (Move (Str w)))} (r : Rule w A (s + n * (N + 1) + 2) a b) : outsider e n N s A ≤ 8 * a := by
  refine split_le e (A := A) (pre := each n fun _ => keygen e N) (n₁ := n * (N + 1)) (n₂ := s) (post := fun k c => if skips [c.2] ≤ s then
    (fun h => ((k c.1).1, {(k c.1).2.drop 2, h})) <$> replay (step (oracle e) (k c.1).1.salt) 0 c.2 else pure ((k c.1).1, ∅))
    (by rwa [add_comm _ s]) (calls_each fun _ => calls_keygen e N) (fun _ c => ?_) fun g => ?_
  · split
    · exact Law.calls_map.2 (Law.calls_mono (calls_replay (calls_step e _) ..) ‹_›)
    · trivial
  simp only [fixed_seq, fixed_pure, fixed_check e g, mean_bind, mean_pure]
  refine mean_mono _ fun k hk => mean_mono _ fun c _ => ?_
  by_cases u : skips [c.2] ≤ s; swap
  · simp [u]
  simp only [if_pos u, Bias.fixed_map, fixed_replay (fixed_step e g _), mean_map, mean_pure]
  refine ind_mono fun ⟨_, h, hh, l, z⟩ => ?_
  obtain ⟨x, -, y⟩ := follow_some hh
  obtain ⟨x', y'⟩ := mem_keygen e (mem_each hk c.1)
  rw [y]
  refine ⟨by rintro _ (rfl | rfl) <;> assumption, by_contra fun d => z ?_⟩
  refine List.prefix_iff_getElem?.2 fun i hi => ?_
  have := agree d (Or.inl rfl) (Or.inr rfl) (i + 2) (by omega) (by omega)
  have l' : i < ((k c.1).2.drop 2).length := by omega
  simpa only [at', List.getD_cons_succ, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ l', List.getElem?_eq_getElem l',
    Option.some.injEq] using this.symm
end Vrf.Hash.SelfSalt
