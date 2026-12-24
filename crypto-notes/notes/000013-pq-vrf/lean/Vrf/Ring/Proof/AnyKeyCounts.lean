import Vrf.Ring.Proof.Calls
import Vrf.Ring.Proof.AnyKeyPlayer
import Vrf.Ring.Proof.TrialHits
import Vrf.Ring.Proof.TrialSteers
/-! # Theorem 1, part 2, and the calls of the reductions -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
variable {W : Ideal.World} {K X M V Y B α : Type}
namespace Scheme
variable (S : Scheme W K X M V)

theorem calls_announce (o : Act W.Z S.Z X V → Bool) {a b c : ℕ} (ha : ∀ pk, (o (.show pk)).toNat ≤ a)
    (hb : ∀ x v, (o (.out x v)).toNat ≤ b) (u : S.Sub) (hc : (S.T.keys u.ring).length ≤ c) :
    (S.announce (Y := Y) (B := B) u).Calls o (c * a + b) :=
  (calls_forEach (fun pk _ => (Prog.Calls.call (Act.show pk)).mono (ha pk)) hc).bind fun _ => ((Prog.Calls.call _).mono (hb _ _)).map
theorem calls_lift (p : S.Base α) : (S.lift (Y := Y) (B := B) p).Calls (· matches .out ..) 0 :=
  calls_via (o := fun _ => false) (fun c => by cases c <;> exact Prog.Calls.call _) (Prog.Calls.none p 0)
theorem calls_accepted {A : S.Owner Y B} {q n : ℕ} (hq : A.Calls (· matches .out ..) q) (hn : Leaves (·.length ≤ n) A) :
    (S.accepted A).Calls (· matches .out ..) (q + n) := by
  refine calls_bind_upto hq hn fun l hl => Prog.Calls.bind_le (a := n * 1) (b := 0) (calls_forEach (fun u _ => ?_) hl)
    (fun l' => (calls_forEach (b := 0) (fun u _ => ?_) le_rfl).map.mono (by simp)) (by simp)
  · simpa using S.calls_announce (· matches .out ..) (a := 0) (b := 1) (by simp) (by simp) u le_rfl
  · exact (S.calls_lift _).bind_le (fun _ => (S.calls_lift _).bind_le (fun _ => .pure _ 0) le_rfl) le_rfl

variable [Fintype Y] [Nonempty Y] (β : PMF B)
theorem calls_player (L : Labeller S.F) {A : S.Owner Y B} {q n : ℕ} (hq : A.Calls (· matches .out ..) q)
    (hn : Leaves (·.length ≤ n) A) : (S.player L A).Calls (· matches .try ..) (q + n) := fun ω => by
  refine calls_aside _ (calls_serve (fun c s => ?_) (S.calls_accepted hq hn) _).map
  cases c with
  | world z => trivial
  | _ => exact (Prog.Calls.call _).map

/-- The calls of the run with the extractor, for any mark on the simulated world. -/
theorem calls_extracted (m : Try (W.Z ⊕ Option X × V) S.Z (S.St × S.C) S.Pf → Bool) (m' : Act W.Z S.Z X V → Bool)
    {o : W.Z → Bool} {f i w r a b b' k n c : ℕ} (hS : S.Costs o f i w r) {A : S.Owner Y B}
    (e : ∀ z, m (.other (.inl z)) → o z) (w1 : ∀ z, m (.other (.inl z)) = m' (.world z)) (w2 : ∀ z, m (.hash z) = m' (.hash z))
    (w3 : ∀ x v, m (.other (.inr (some x, v))) = m' (.out x v)) (w4 : ∀ pk, m (.other (.inr (none, pk))) = m' (.show pk))
    (hb : ∀ pk, (m' (.show pk)).toNat ≤ b) (hb' : ∀ x v, (m' (.out x v)).toNat ≤ b') (hk : ∀ s π, (m (.check s π)).toNat ≤ k)
    (hA : A.Calls m' a) (hn : Leaves (fun l => l.length ≤ n ∧ ∀ u ∈ l, (S.T.keys u.ring).length ≤ c) A) :
    (S.extracted β A).Calls m (a + n * (c * b + b') + n * (r + (i + (k + f)))) := by
  refine calls_bind_upto (P := fun r => r.1.length ≤ n) (calls_serve (o := m') (fun c T => ?_) ?_ _)
    (leaves_serve (leaves_bind hn fun l hl => leaves_mono (leaves_forEach l _) fun _ h => h ▸ hl.1) _ _)
    fun l hl => calls_forEach (fun u _ => ?_) hl
  · cases c with
    | world z => exact w1 z ▸ (Prog.Calls.call _).map
    | hash z => exact w2 z ▸ (Prog.Calls.call _).map
    | out x v => exact w3 x v ▸ (Prog.Calls.call _).bind_le (fun _ => calls_lookup _ _ 0) le_rfl
    | «show» pk => exact w4 pk ▸ (Prog.Calls.call _).map
    | coin => exact fun _ => trivial
  · exact calls_bind_upto hA hn fun l hl => calls_forEach (fun u hu => S.calls_announce m' hb hb' u (hl.2 u hu)) hl.1
  · refine (S.calls_pub e (hS.root _)).bind fun _ => Prog.Calls.map ((S.calls_pub e (hS.inst _)).bind fun _ =>
      ((Prog.Calls.call _).mono (hk _ _)).bind fun x => ?_)
    split
    · trivial
    · exact .ite (S.calls_pub e (hS.F _ _)).map trivial
theorem leaves_extracted {n : ℕ} {A : S.Owner Y B} (hn : Leaves (·.length ≤ n) A) : Leaves (·.length ≤ n) (S.extracted β A) :=
  leaves_bind (leaves_serve (leaves_bind hn fun l hl => leaves_mono (leaves_forEach l _) fun _ h => h ▸ hl) _ _)
    fun l hl => leaves_mono (leaves_forEach _ _) fun _ h => h ▸ hl
omit [Fintype Y] [Nonempty Y] in
theorem costs_none : S.Costs (fun _ => false) 0 0 0 0 :=
  ⟨fun _ _ => .none _ _, fun _ => .none _ _, fun _ _ _ => .none _ _, fun _ => .none _ _⟩
omit [Fintype Y] [Nonempty Y] in
theorem calls_close (m : Try W.Z S.Z (S.St × S.C) S.Pf → Bool) {p : S.Sim _ (Pres X V) α} {n : ℕ}
    (hp : p.Calls (fun | .other (.inl z) => m (.other z) | .other (.inr _) => false | .hash z => m (.hash z)
                       | .simulate s => m (.simulate s) | .check s π => m (.check s π) | .guesses => m .guesses) n) :
    (S.close (fun _ => pure ()) p).Calls m n :=
  calls_via (fun c => by
    rcases c with (z | e) | z | s | ⟨s, π⟩ | _
    any_goals exact Prog.Calls.call _
    trivial) hp
theorem extR_fits {A : S.Owner Y B} {o : W.Z → Bool} {a h q s n c : ℕ} (hA : A.Fits o a h q s n c) :
    (S.extR β A).Fits h 0 n := by
  refine ⟨Prog.Calls.law (S.calls_close _ ?_), Prog.Calls.law (S.calls_close _ ?_), Prog.Calls.law (S.calls_close _ ?_)⟩
  · simpa using S.calls_extracted β _ _ (b := 0) (b' := 0) (k := 0) S.costs_none (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) hA.hash hA.proofs
  · simpa using S.calls_extracted β _ _ (b := 0) (b' := 0) (k := 0) S.costs_none (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (.none A 0) hA.proofs
  · simpa using S.calls_extracted β _ _ (b := 0) (b' := 0) (k := 1) S.costs_none (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (.none A 0) hA.proofs
end Scheme

theorem unbiased : Unbiased := fun _ _ _ _ _ _ _ _ _ S β L Φ A =>
  ⟨S.reaches_le L β Φ A, fun _ _ hq hn => S.calls_player L hq hn⟩

theorem anyKeyCounts : AnyKeyCounts := by
  intro W K X M V Y B _ _ S β A o f i w r a h q s n c hS hA
  have world : (S.inside true (S.extracted β A)).Calls (Sum.elim o fun _ => false) (a + n * (r + i + f)) :=
    S.calls_inside _ <| by
      simpa [Nat.add_assoc] using S.calls_extracted β _ _ (b := 0) (b' := 0) (k := 0) hS (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) hA.world hA.proofs
  refine ⟨S.extR_fits β hA, S.calls_close _ ?_, Prog.Calls.map ?_, ?_, (calls_closeWorld world).map, (calls_closeWorld world).map⟩
  · simpa [Nat.add_assoc] using S.calls_extracted β _ _ (b := 0) (b' := 0) (k := 0) hS (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) hA.world hA.proofs
  · have shown : (S.inside true (S.extracted β A)).Calls Sum.isRight (q + s + n * (c + 1)) :=
      S.calls_inside _ <| by
        simpa using S.calls_extracted β _ _ (b := 1) (b' := 1) (k := 0) S.costs_none (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (hA.out.or hA.shows) hA.proofs
    exact (world.or shown).of_le fun c => by cases c <;> simp
  · refine leaves_map (S.leaves_inside _ (S.leaves_extracted β (leaves_mono hA.proofs fun _ h => h.1))) fun l hl => ?_
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hl)
    clear hl
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      cases u.2.2 <;> simp only [Option.elim_none, Option.elim_some, List.length_nil, List.length_cons] <;> omega

theorem ownerHits : OwnerHits := by
  intro W K X M V Y B _ _ S β L A o a h q s n c ε j x T p hA hε hj hx hT
  have := trialHits _ _ _ _ _ β j x T p (S.player L A) (q + n) hj hx hT
    ((S.calls_player L hA.out (leaves_mono hA.proofs fun _ h => h.1)).of_le fun c => by cases c <;> simp)
  have := hε _ _ _ W.env _ _ _ _ (S.extR_fits β hA)
  have := S.reaches_le L β (hitsAll x T) A
  simp only [Scheme.env, Nat.cast_add] at *
  linarith
theorem ownerSteers : OwnerSteers := by
  intro W K X M V Y B _ _ S β L A o a h q s n c ε m d input T p hA hε hT
  have := trialSteers _ _ _ _ _ β m d input T p (S.player L A) hT
  have := hε _ _ _ W.env _ _ _ _ (S.extR_fits β hA)
  have := S.reaches_le L β (steers m d input T) A
  simp only [Scheme.env] at *
  linarith

end Vrf.Ring
