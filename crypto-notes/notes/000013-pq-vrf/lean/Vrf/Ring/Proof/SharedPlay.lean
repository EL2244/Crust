import Vrf.Ring.Proof.SharedEnds
import Vrf.Ring.Proof.HonestBeside
/-! # The real shared game with its log, beside the list of served statements -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
section
variable {Q σ : Type} {R : Q → Type} (S : Core.System Q R) (h : (x : Q) → σ → PMF (R x × σ))
/-- The log after a call. -/
def note : (c : Q ⊕ S.Ask) → Two R S.Reply c → S.Log → S.Log
  | .inr (.output e), r, l => ⟨.output e, r⟩ :: l | .inr (.act a), r, l => ⟨.act a, r⟩ :: l | _, _, l => l
theorem host_bare (c : Q ⊕ S.Ask) (u : S.State × σ) : under h S.host c u =
    (under h S.bare.host c ((u.1.1, u.1.2.1), u.2)).map fun r => (r.1, (r.2.1.1, r.2.1.2, note S c r.1 u.1.2.2), r.2.2) := by
  rcases c with x | e | a | p <;> simp only [under, Core.System.host, Core.System.bare, lawWith_map, PMF.map_comp] <;> rfl
end
/-- Two places of a table drawn whole, found with `n` calls, hold one value with chance at most `(n + 2)² / 2|B|`. -/
theorem whole_birthday {Q A B σ : Type} {R : Q → Type} [Finite A] [Fintype B] [Nonempty B] [Fintype (A → B)]
    (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog _ (Two R fun _ : A => B) (A × A)) {n : ℕ} (c : p.Calls second n) (s : σ) :
    mean (unif (A → B)) (fun H => mean (lawWith (beside h H) p s) fun r => ind (r.1.1 ≠ r.1.2 ∧ H r.1.1 = H r.1.2)) ≤
      ENNReal.ofReal ((n + 2) ^ 2 / (2 * Fintype.card B)) := by
  let p' : Prog _ (Two R fun _ : A => B) Prop := p >>= fun a => call (R := Two R fun _ : A => B) (.inr a.1) >>= fun y =>
    call (R := Two R fun _ : A => B) (.inr a.2) >>= fun y' => pure (a.1 ≠ a.2 ∧ y = y')
  have e := aside_unif h p' (fun r => ind r.1) s
  simp only [p', mean_lawWith_seq, lawWith_call, beside, mean_pure, mean_lawWith_pure] at e
  have b := keeps_birthday h p' (n := n + 2) (c.bind fun _ => (Prog.Calls.call_one _).bind fun _ =>
    (Prog.Calls.call_one _).bind fun _ => .pure _ 0) s
  push_cast at b
  refine e.symm.le.trans (le_trans ?_ b)
  rw [aside, mean_lawWith_map, mean_lawWith_serve]
  refine mean_ind_mono _ fun r hr w => ?_
  obtain ⟨⟨a, T, u⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  simp only [lawWith_seq, lawWith_call, lawWith_pure, keeps_inr, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hr
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩ := hr
  exact ⟨_, _, y.1, w.1, ((ro_holds hy').2 _ w.1).trans (ro_holds hy).1, (ro_holds hy').1.trans (congrArg some w.2.symm)⟩
namespace Scheme
variable {W : Ideal.World} {K X M V Y α β : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ} [Fintype K] [Nonempty K]
  (ω : W.Ω) (H : X × V → Y) (k : Fin U → K)
omit [Fintype K] [Nonempty K] in
theorem members_world (z T) : S.members ω k (.world z) T = .pure (W.g ω z, T) := lawWith_call ..
omit [Fintype K] [Nonempty K] in
theorem members_value (i x T) : S.members ω k (.value i x) T = .pure (S.vals ω k (i, some x), T) := S.both_calc ..
/-- The relay to the honest members, with the log. -/
def Listed.logged (c : L.Call Y U) (u : ((L.vrf Y).system U false).Log × Tab S.RZ) :
    PMF (L.Answer c × ((L.vrf Y).system U false).Log × Tab S.RZ) :=
  (lawWith (beside (S.members ω k) H) (L.relay (S.keys ω k) c) u.2).map fun r => (r.1, note _ c r.1 u.1, r.2)
variable (A : ((L.vrf Y).system U false).Player α)
abbrev Listed.story := lawWith (L.logged ω H k) (A (S.keys ω k)) ([], fun _ => none)
theorem Listed.play (last : α → ((L.vrf Y).system U false).State → Prog _ (S.Hashes Y) β) (φ) :
    let c := ((L.vrf Y).system U false).game (α := α) fun _ _ => pure True
    mean (lawWith (beside (both (W.g ω) S.ν) H) (Quantum.Code.run ⟨c.σ, c.first, c.host, last⟩ A ()) fun _ => none) φ =
      mean (unif (Fin U → K)) fun k => mean (L.story ω H k A) fun r =>
        mean (lawWith (beside (both (W.g ω) S.ν) H) (last r.1 (S.keys ω k, k, r.2.1)) r.2.2) φ := by
  intro c
  rw [Quantum.Code.run, mean_lawWith_seq]
  erw [mean_lawWith_map, L.start_law, mean_map]
  congr 1; funext k
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine (congrArg (mean · _) (lawWith_abs (h := L.logged ω H k) (fun u => ((S.keys ω k, k, u.1), u.2)) (fun c u => ?_) _
    ([], fun _ => none)).symm).trans (mean_map ..)
  refine Eq.trans ?_ (host_bare ..).symm
  erw [← L.bare_step ω H k c u.2]
  erw [PMF.map_comp, PMF.map_comp]; rfl
theorem Listed.story_via (φ : α × Tab S.RZ → ℝ≥0∞) :
    mean (lawWith (beside (S.members ω k) H) ((A (S.keys ω k)).via (L.relay (S.keys ω k))) fun _ => none) φ =
      mean (L.story ω H k A) fun r => φ (r.1, r.2.2) := by
  rw [lawWith_via, ← lawWith_abs (h := L.logged ω H k) Prod.snd (fun c u => (PMF.map_comp ..).trans (PMF.map_id _)) _
    ([], fun _ => none), mean_map]
/-- The statements that members served. -/
def Listed.noted (l : ((L.vrf Y).system U false).Log) : List S.St := l.filterMap fun
  | ⟨.act (.prove i l x m _), _⟩ => if S.keys ω k i ∈ l then
      (L.ring l).map fun g => ⟨(S.T.root g).val ω, x, m, S.vals ω k (i, some x)⟩ else none
  | _ => none
theorem Listed.story_noted (φ : (α × List S.St) × Tab S.RZ → ℝ≥0∞) :
    mean (lawWith (beside (S.members ω k) H) (((A (S.keys ω k)).via (L.relay (S.keys ω k))).serve S.noting []) fun _ => none) φ =
      mean (L.story ω H k A) fun r => φ ((r.1, L.noted ω k r.2.1), r.2.2) := by
  rw [mean_lawWith_serve, lawWith_via]
  refine (congrArg (mean · _) (lawWith_abs (h := L.logged ω H k) (fun u => (L.noted ω k u.1, u.2)) (fun c u => ?_) _
    ([], fun _ => none)).symm).trans (mean_map ..)
  have base' {γ : Type} (c : Calc W γ) (s) : lawWith (under (beside (S.members ω k) H) S.noting) (up (S.base (up c.prog))) s =
      .pure (c.val ω, s) := by
    rw [up, base, up, via_via, via_via]
    exact lawWith_calc (h := under (beside (S.members ω k) H) S.noting) (fun z u => by
      simp only [via_call, lawWith_call, under, noting, lawWith_map, beside, members_world, PMF.pure_map]) c s
  rw [logged, PMF.map_comp]
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · simp only [relay, up, via_call, lawWith_call, under, noting, lawWith_map, PMF.map_comp]; rfl
  · simp only [relay, up, via_call, lawWith_call, under, noting, lawWith_map, PMF.map_comp]; rfl
  · simp only [relay, lawWith_call, under, noting, lawWith_map, PMF.map_comp]; rfl
  · simp only [relay, lawWith_seq, lawWith_map, up, via_call, lawWith_call, under, noting, beside, members_value, PMF.pure_map,
      PMF.pure_bind]
    rfl
  · simp only [relay]
    split <;> rename_i h
    · rcases e : L.ring l with _ | g
      · simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]
        simp [note, noted, e]
      · have o := L.finds ω l g _ e h
        simp only [Option.elim, lawWith_map, beside_up, lawWith_seq, members_base, both_calc, PMF.pure_bind, lawWith_call,
          members_prove, if_pos o]
        rw [up]; simp only [via_bind, lawWith_seq]
        erw [base', PMF.pure_bind, base', PMF.pure_bind]
        simp only [via_call, lawWith_call, under, noting, lawWith_map, beside, members_prove, if_pos o, PMF.map_comp, via_pure,
          lawWith_pure, PMF.bind_map, PMF.map_bind, comp, PMF.pure_map]
        congr 1; funext r
        simp [note, noted, e, h]
    · simp only [lawWith_pure, PMF.pure_map]
      simp [note, noted, h]
  · simp only [relay, lawWith_pure, PMF.pure_map]; rfl
/-- A served statement comes from a request that counts as carried out. -/
theorem Listed.story_served : ∀ r ∈ (L.story ω H k A).support, ∀ s ∈ L.noted ω k r.2.1, ∃ i l g,
    (.prove i l s.x s.m (), true) ∈ Core.System.acts r.2.1 ∧ L.ring l = some g ∧ s.root = (S.T.root g).val ω ∧
      s.v = S.vals ω k (i, some s.x) := by
  refine lawWith_inv (Inv := fun u : ((L.vrf Y).system U false).Log × Tab S.RZ => ∀ s ∈ L.noted ω k u.1, ∃ i l g,
    (.prove i l s.x s.m (), true) ∈ Core.System.acts u.1 ∧ L.ring l = some g ∧ s.root = (S.T.root g).val ω ∧
      s.v = S.vals ω k (i, some s.x)) (fun c u i r hr => ?_) _ (s := ([], fun _ => none)) fun _ h => by cases h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases c with x | e | ⟨j, l, x, m, a⟩ | j | p
  · exact i
  · exact i
  · intro s hs
    rcases List.mem_filterMap.1 hs with ⟨b, hb, e⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · dsimp only at e
      split at e <;> rename_i h
      · obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.1 e
        simp only [relay, if_pos h, lawWith_map] at hy
        obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ⟨j, l, g, List.mem_cons_self, e', rfl, rfl⟩
      · cases e
    · obtain ⟨a, b, c, h, h'⟩ := i s (List.mem_filterMap.2 ⟨b, hb, e⟩)
      exact ⟨a, b, c, List.mem_cons_of_mem _ h, h'⟩
  · intro s hs
    obtain ⟨a, b, c, h, h'⟩ := i s hs
    exact ⟨a, b, c, List.mem_cons_of_mem _ h, h'⟩
end Scheme
end Vrf.Ring
