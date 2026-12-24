import Vrf.Qrom.Proof.Played.Aside
import Vrf.Qrom.Proof.Played.Paths
import Common.OracleGames.Proof.Move
/-! # Plays, Around, Layered and Besides -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {a o : Q → Bool} {a' o' : G → Bool}

theorem plays : Plays := by
  intro I Q α R a o j q d h
  refine ⟨fun A c u ha ho => ⟨A, ⟨u.1, fun i => (caps_mark (u.2 i) ho).mono (fun _ v => .of_plain v ha) le_rfl le_rfl le_rfl⟩,
    fun _ => .refl _⟩, fun A m u => ?_, fun p u => ⟨⟨bare, fun _ => 1, fun i => after (p i) .ret⟩, ⟨mass_bare, fun i =>
      caps_after.2 ((Law.calls_iff.1 (u i)).imp fun _ _ _ => trivial)⟩, fun i =>
      .of_eq ((shadow_after (p i) .ret _).trans (bind_ret _)).symm⟩,
    fun p ⟨B, m, e⟩ => ⟨⟨B.S, B.start, fun _ => B.tree ()⟩, ⟨m.1, fun _ => m.2 ()⟩, fun _ => e⟩, fun p ⟨A, m, e⟩ =>
    ⟨fun i => counted_tree m.1 (m.2 i) (e i), fun J f p' u => ⟨⟨A.S, A.start, fun y => A.tree (f y)⟩, ⟨m.1, fun _ => m.2 _⟩,
      fun y => (u y).trans (e _)⟩, fun _ _ _ _ hj hq hd hh =>
      ⟨A, ⟨m.1, fun i => (m.2 i).mono (fun _ u => u.mono hj) hq hd hh⟩, e⟩⟩⟩
  choose t c e using fun i => budget_tree (u i)
  exact ⟨⟨A.S, A.start, t⟩, ⟨m, c⟩, fun i => e i _⟩
/-- live_serve with two marks above. -/
theorem live_around {host : (x : Q) → σ → Prog G RG (R x × σ)} {last : α → σ → Prog G RG β} {j k m : ℕ}
    (pw : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then k else 0) ∧ host x s = (·, s) <$> g) (hl : ∀ r s, Law.Calls o' (last r s) m)
    {t : Tree S Q R α} {q d h ψ s n} (ht : t.Caps o (Reads a o · j) q d h) (u : Law.Own a o' host (t.shadow ψ) s n) :
    (t.serve host last s).Live o' ψ (n + (m + k * h)) := by
  induction t generalizing q d h ψ s n with
  | ret b =>
    have : (after (last b s) (.ret : β → Tree S G RG β)).Live o' ψ (m + 0) :=
      live_after ((Law.calls_iff.1 (hl b s)).imp fun _ _ _ => trivial)
    exact this.mono (by omega)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : a x
    · have h1 := ht.1
      have e : n + (m + k * h) = (if o x then k else 0) + (n + (m + k * (h - (o x).toNat))) := by
        cases hx : o x <;> simp only [hx] at h1 ⊢
        · simp
        · obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp [Nat.mul_succ]; omega
      obtain ⟨g, hg, eq⟩ := pw x s hx
      rw [e]
      refine live_after ?_
      rw [eq]
      refine Law.spends_map.2 ((Law.calls_iff.1 hg.calls).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) ((if_pos hx).mp u r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => (ih r.1 (ht.2 r.1) v).mono ?_)
      have := Nat.mul_le_mul_left k (Nat.sub_le h (o x).toNat)
      omega
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Live.serve (Live.imp (Lifting.own_leaves (Live.marked_every fun x => (ht.1 x).marked) u)
      fun v hv => ih ht.2.2.2 hv) host s
    rw [serve_every fun x => (Reads.served pw (ht.1 x)).1] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem around : Around := by
  rintro I J Q G α β _ R _ RG p w a o a' o' j q d h k n₁ n₂ n₃ ⟨A, c, e⟩ pw hf hl
  have sv (f : Prog Q R A.S.V) (u : Reads a o f j) := Reads.served pw u
  have cut (i) := Log.cutOff _ _ _ _ ((A.inside w).tree i) o' (Classical.arbitrary β) A.start (n₁ + n₂ + n₃ + k * h) _
    (Reads a' o' · (j * k)) q d 0 (Tree.Live.mono (live_after (e := n₂ + (n₃ + k * h)) ((hf i).imp fun y _ v =>
      (live_around pw hl (c.2 y.1) (own_same (e y.1) v)).mono (Nat.le_add_left ..))) (by omega))
    (caps_after_none fun y => caps_serve _ (c.2 y.1) (fun f s u => (sv f u).2 s) _)
  refine ⟨⟨A.S, A.start, fun i => ((A.inside w).tree i).cut o' (Classical.arbitrary β) (n₁ + n₂ + n₃ + k * h)⟩, ⟨c.1, fun i => (cut i).2.2⟩, fun i => .trans ?_ (same_of_alike (cut i).1.symm)⟩
  refine .trans (Same.bind (.refl _) fun y => ?_) (.of_eq (shadow_after (w.first i) _ A.start).symm)
  exact (((e y.1).serve _ _).bind fun _ => .refl _).trans (same_of_alike (shadow_serve w.last (c.2 y.1) (fun f v => (sv f v).1) _ _))
theorem layered : Layered := fun _ _ _ _ _ _ _ _ _ _ p L _ _ _ _ _ _ _ _ _ _ _ _ c fin pw hf hl =>
  (asides _ _ _ _ _ _ L.ν _ _ _ _ _ _ fin).1 _
    (around _ _ _ _ _ _ _ _ p ⟨L.σ, L.first, L.host, L.last⟩ _ _ _ _ _ _ _ _ _ _ _ _ c pw hf hl)
theorem besides : Besides := by
  intro Z Z' α V V' ν ν' ν₂ p e e'
  have run (T : Tab V) (T' : Tab V') : (lawWith (Core.beside (.random ν) (.random ν')).answer p (T, T')).map Prod.fst =
      lazy ν₂ p (join T T') := by
    induction p generalizing T T' with
    | ret b => exact PMF.pure_map ..
    | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b T T'))
    | ask x k ih =>
      refine (PMF.map_bind ..).trans ?_
      rw [lazy]
      rcases x with z | z
      · cases u : T z <;> simp only [Core.beside, Env.random, join, u, PMF.pure_map, PMF.pure_bind, PMF.bind_map]
        · rw [e]; exact congrArg _ (funext fun v => (ih v _ _).trans (by rw [join_left]))
        · exact ih _ _ _
      · cases u : T' z <;> simp only [Core.beside, Env.random, join, u, PMF.pure_map, PMF.pure_bind, PMF.bind_map]
        · rw [e']; exact congrArg _ (funext fun v => (ih v _ _).trans (by rw [join_right]))
        · exact ih _ _ _
  rw [Env.law_random, show (fun _ => none : Tab (Two V V')) = join (fun _ => none) fun _ => none from
    funext fun z => by cases z <;> rfl, ← run]
  simp only [Env.law, Core.beside, Env.random, PMF.pure_bind, PMF.pure_map]
end Vrf.Qrom
