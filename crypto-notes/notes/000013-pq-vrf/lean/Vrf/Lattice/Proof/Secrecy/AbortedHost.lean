import Vrf.Lattice.Proof.Secrecy.Fresh
import Vrf.Lattice.Proof.Secrecy.KeyLaw
import Vrf.Core.Proof.Lifts
/-! # The honest code under other oracles, and the calls that it makes -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Math Prog
variable {P : Params} {G G' Q α β σ : Type} {RG : G → Type} {RG' : G' → Type} {R : Q → Type}
  {H H' : Bytes → Prog G RG P.Stream} {att att' : Walk.Request P → Seed → ℕ → Prog G RG (Verdict P)} {memo : Bool}

theorem untilBody_same {f f' : ℕ → Prog G RG (Verdict P)} (e : ∀ a, (f a).Same (f' a)) (l : List ℕ) :
    (untilBody f l).Same (untilBody f' l) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (e a).bind fun v => by split; exacts [.refl _, ih.map _]
theorem untilBody_avoids {C : G → Prop} {f : ℕ → Prog G RG (Verdict P)} (e : ∀ a, Avoids C (f a)) (l : List ℕ) :
    Avoids C (untilBody f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (e a).bind fun v => by split; exacts [trivial, ih.map _]
theorem untilBody_calls {o : G → Bool} {f : ℕ → Prog G RG (Verdict P)} {n : ℕ} (e : ∀ a, (f a).Calls o n) (l : List ℕ) :
    (untilBody f l).Calls o (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact (e a).bind_le (b := l.length * n) (fun v => by split; exacts [trivial, ih.map]) (by simp [Nat.succ_mul, add_comm])

variable (H att memo) in
/-- The host of the honest code, on its plain type of states. -/
def hostOf (c : Bytes ⊕ Ask) (s : Key P × Memo P) : Prog G RG (Reply P c × Key P × Memo P) := (honest H att memo (pure s.1)).host c s
theorem run_honest (first) (D : Player P Prop) : (honest H att memo first).run D () =
    first >>= fun k => Prod.fst <$> (D fun _ => k.1.pk).serve (hostOf H att memo) (k, []) :=
  (bind_map_left (m := Prog G RG) ..).trans (congrArg _ (funext fun _ => bind_pure_comp ..))
theorem host_via (g : (x : G) → Prog G' RG' (RG x)) (first first') (c s) : ((honest H att memo first).host c s).via g =
    (honest (fun p => (H p).via g) (fun r rnd a => (att r rnd a).via g) memo first').host c s := by
  rcases c with p | e | (⟨_, x, rnd⟩ | _) | e
  · exact via_map ..
  · simp only [honest, via_bind, via_pure]
  · simp only [honest]
    split
    · rfl
    · simp only [via_map, proveBy, via_bind]
      congr 2; funext v
      split
      · rfl
      · simp only [via_bind, via_pure, untilBody_via]
  · rfl
  · exact e.elim
theorem host_same (e : ∀ p, (H p).Same (H' p)) (e' : ∀ r rnd a, r.2.pk.length = P.offset 7 → (att r rnd a).Same (att' r rnd a))
    (first first') (c s) : ((honest H att memo first).host c s).Same ((honest H' att' memo first').host c s) := by
  rcases c with p | x | (⟨_, x, rnd⟩ | _) | x
  · exact (e p).map _
  · exact (e _).bind fun _ => (e _).left _
  · simp only [honest]
    split
    · exact .refl _
    · refine Same.map ((e _).bind fun v => ?_) _
      dsimp only
      split
      · exact .refl _
      · exact (untilBody_same (fun a => e' _ _ _ (pk_length _)) _).left _
  · exact .refl _
  · exact x.elim
/-- The calls of a request. -/
theorem host_avoids {C : G → Prop} (s : Key P × Memo P) (h0 : ∀ x, Avoids C (H (hashIn P s.1.1.pk x 0 [])))
    (h2 : ∀ x d, Avoids C (H (hashIn P s.1.1.pk x 2 d)))
    (ha : ∀ x b c rnd a, claimOf P (dot P b s.1.2.k) = some c → Avoids C (att (s.1.2, ⟨s.1.1.K, s.1.1.K7, s.1.1.pk, x, b, c⟩) rnd a))
    (first c) : Avoids C ((honest H att memo first).host (.inr c) s) := by
  rcases c with x | (⟨_, x, rnd⟩ | _) | x
  · exact (h0 _).bind fun _ => (h2 _ _).bind fun _ => trivial
  · simp only [honest]
    split
    · trivial
    · refine Avoids.map _ ((h0 _).bind fun v => ?_)
      dsimp only
      split
      · trivial
      · next c e =>
        generalize List.range 4096 = l
        exact Avoids.bind (untilBody_avoids (fun a => ha _ _ _ _ _ e) _) fun _ => Avoids.pure _
  · trivial
  · exact x.elim
theorem host_calls {o : G → Bool} (h : ∀ p, (H p).Calls o 0) (ha : ∀ r rnd a, (att r rnd a).Calls o 1) (first c s) :
    ((honest H att memo first).host c s).Calls o (4096 * (!c.isLeft).toNat) := by
  rcases c with p | x | (⟨_, x, rnd⟩ | _) | x
  · exact (h p).map
  · exact (h _).bind_le (b := 0) (fun _ => (h _).bind (b := 0) fun _ => trivial) (Nat.zero_le _)
  · simp only [honest]
    split
    · trivial
    · refine Calls.map ((h _).bind_le (b := 4096) (fun v => ?_) le_rfl)
      dsimp only
      split
      · trivial
      · have := List.length_range (n := 4096)
        generalize List.range 4096 = l at this
        exact Calls.bind_le (untilBody_calls (fun a => ha _ _ _) _) (fun _ => Calls.pure _ 0) (by omega)
  · trivial
  · exact x.elim
/-- The key stays. -/
theorem host_keeps (first c s) : Leaves (·.2.1 = s.1) ((honest H att memo first).host c s) := by
  rcases c with p | x | (⟨_, x, rnd⟩ | _) | x
  · exact Hop.leaves_map _ fun _ => rfl
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
  · simp only [honest]
    split
    · rfl
    · exact Hop.leaves_map _ fun _ => rfl
  · rfl
  · exact x.elim
theorem hostOf_keeps (c) {s : Key P × Memo P} {k : Key P} (i : s.1 = k) : Leaves (·.2.1 = k) (hostOf H att memo c s) := by
  subst i; exact host_keeps (H := H) (att := att) (memo := memo) (pure s.1) c s

theorem avoids_serve {C : G → Prop} {I : σ → Prop} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    (e : ∀ x s, I s → Avoids C (h x s) ∧ Leaves (I ·.2) (h x s)) (p : Prog Q R α) {s : σ} (i : I s) : Avoids C (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b i
  | ask x k ih =>
    obtain ⟨u, v⟩ := e x s i
    change Avoids C ((h x s).bind _)
    generalize h x s = t at u v
    induction t with
    | ret r => exact ih _ v
    | draw d k ih => exact fun b => ih b (u b) (v b)
    | ask z k ih => exact ⟨u.1, fun b => ih b (u.2 b) (v b)⟩
theorem calls_serve_mul {a : G → Bool} {m : Q → Bool} {w : ℕ} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    (hh : ∀ x s, Law.Calls a (h x s) (w * (m x).toNat)) {p : Prog Q R α} {N : ℕ} (hp : Law.Calls m p N) (s : σ) :
    Law.Calls a (p.serve h s) (w * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    exact Hop.calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by rw [← mul_add, Nat.add_sub_cancel' hp.1])
end Vrf.Lattice.Secrecy
