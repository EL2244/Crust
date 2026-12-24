import Vrf.Symmetric.Ideal.Proof.Bad
/-! # The gap between the real game and the game with no key -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Quantum (Tabled)
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K α β : Type} {V : Z → Type} {RG : G → Type}
variable {M : Mode V RG K} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
def mark : M.Call ⊕ Ask M Act Peek → Bool | .inl _ | .inr (.peek _) => true | _ => false
def onP : M.Call ⊕ Ask M Act Peek → Bool | .inl (.inr _) | .inr (.peek _) => true | _ => false
def onH : M.Call ⊕ Ask M Act Peek → Bool | .inl (.inl (.inl z)) => M.counts z | .inr (.output _) => true | _ => false
def req : M.Call ⊕ Ask M Act Peek → Bool | .inr (.output _) => true | _ => false
variable (ans : (a : Act) → Ans a) (see : Option M.Key → (p : Peek) → Seen p) (pk : M.S × M.R)

theorem up_calls (c : KCall M Peek → Bool) (hc : ∀ x, c (.side x) = false) (p : Prog (Z ⊕ G) (Two V RG) β) :
    Law.Calls c (p.via (up (Seen := Seen) M)) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [hc], fun r => Modes.calls_le (ih r) (Nat.zero_le _)⟩
theorem head_calls (c : KCall M Peek → Bool) (hc : ∀ x, c (.side x) = false) : Law.Calls c (head (Seen := Seen) M pk) 1 :=
  Modes.calls_seq (up_calls c hc _) (Nat.zero_le _) fun _ => Modes.calls_seq (up_calls c hc _) (Nat.zero_le _) fun _ =>
    ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem relay_calls (c : KCall M Peek → Bool) (hc : ∀ x, c (.side x) = false) (o : M.Call ⊕ Ask M Act Peek → Bool)
    (h₁ : ∀ b x u v, (c (.fwd u v)).toNat ≤ (o (.inl (.inr (b, x)))).toNat ∧ (c (.inv u v)).toNat ≤ (o (.inl (.inr (b, x)))).toNat)
    (h₂ : ∀ x n r, (c (.keyed n r)).toNat ≤ (o (.inr (.output x))).toNat) (h₃ : ∀ x, (c (.test x)).toNat ≤ (o (.inr (.peek x))).toNat)
    (x s) : Law.Calls c (relay' (Seen := Seen) M ans pk x s) (o x).toNat := by
  refine Law.calls_map.2 ?_
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  · exact ⟨by simp [hc], fun _ => trivial⟩
  · exact ⟨(h₁ ..).2, fun _ => trivial⟩
  · exact ⟨(h₁ ..).1, fun _ => trivial⟩
  · simp only [relay, owner]
    split
    · trivial
    · exact Modes.calls_seq (up_calls c hc _) (Nat.zero_le _) fun _ => ⟨h₂ .., fun _ => trivial⟩
  · trivial
  · exact ⟨h₃ _, fun _ => trivial⟩
variable {p : Prog _ (Rep M Ans Seen) α} {q d h n : ℕ}
theorem player_counted (c : Counted mark onP 1 q d h p) :
    Counted (Keyed.Call.oracle fun _ => true) Keyed.Call.counted 1 q d h (player M ans pk p) := by
  have hd : Law.Calls Keyed.Call.counted (head (Seen := Seen) M pk) 0 :=
    Modes.calls_seq (up_calls _ (fun _ => rfl) _) le_rfl fun _ => Modes.calls_seq (up_calls _ (fun _ => rfl) _) le_rfl fun _ =>
      ⟨le_rfl, fun _ => trivial⟩
  have := counted_serve (host := fun _ => relay' M ans pk) c (a' := Keyed.Call.oracle fun _ => true) (fun _ x s hx => ?_)
    (fun _ => relay_calls ans pk _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) fun _ => le_rfl) hd
    fun y => (y.2.2, [], [])
  · rwa [Nat.zero_add] at this
  rcases x with (z | ⟨_ | _, x⟩) | x | a | x
  · exact ⟨up M z, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inv () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.fwd () _) fun b => .ret (b - s.1), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨.ask (.test x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
theorem player_batches (c : Law.Calls req p n) : Law.Calls Keyed.Call.batch (player M ans pk p) (n + 1) :=
  Modes.calls_seq (head_calls pk _ fun _ => rfl) (Nat.le_add_left _ _) fun _ => Law.calls_map.2 (Modes.calls_serve
    (relay_calls ans pk _ (fun _ => rfl) _ (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ => le_rfl) fun _ => le_rfl) c _)
variable {ν : (z : Z) → PMF (V z)} {E : Env G RG} {B : M.S × M.R → Prog _ (Rep M Ans Seen) α}
theorem below_reads (pt P) (x : M.Call ⊕ Ask M Act Peek) (s : St M Ans Seen) (hx : mark x) : ∃ g, Reads (Sum.elim all fun _ => true)
    (Sum.elim M.counts fun _ => false) g (onH x).toNat ∧ below M ans pt see P none x s = (·, s) <$> g := by
  rcases x with ((z | z) | x) | x | a | x
  · exact ⟨.ask (.inl z) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inr z) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨pure _, trivial, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨pure _, trivial, rfl⟩
theorem below_calls (pt P) (x : M.Call ⊕ Ask M Act Peek) (s : St M Ans Seen) :
    Law.Calls (Sum.elim M.counts fun _ => false) (below M ans pt see P none x s) (onH x).toNat := by
  rcases x with ((z | z) | x) | x | a | x
  iterate 2 exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · simp only [below, owner]
    split
    · trivial
    · exact ⟨Bool.toNat_le _, fun _ _ _ => trivial⟩
  · trivial
  · trivial
theorem idle_counted (ok : M.Ok ν) (c : Counted mark onH 1 q d h (B pk)) :
    Select.Player (fun _ => true) M.counts q d (1 + h) (idle M ans see B pk) := by
  have := counted_serve (host := fun y : M.X × (M.Key → M.X) × Equiv.Perm M.X => below M ans (M.inputAt pk) see y.2.2 none) c
    (fun y => below_reads ans see _ _) (fun y => below_calls ans see _ _) (n := 1)
    (pre := do let c ← M.hash (M.seedAt pk.1); let t ← M.target pk; let P ← sample (unif (Equiv.Perm M.X)); pure (c, t, P))
    ⟨Bool.toNat_le _, fun _ => Modes.calls_seq (p := M.target pk) (ok.plain pk).2 (Nat.zero_le _) fun _ _ _ => trivial⟩ fun _ => ([], [])
  simpa only [Select.Player, idle, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, Functor.map_map] using
    this.map fun r => (r.1, r.2.1, r.2.2.1)
theorem below_keeps (g : Table V) (pt P) (p : Prog _ (Rep M Ans Seen) α) (s : St M Ans Seen) (hs : (s.1.map (·.1)).Nodup ∧
    ∀ x ∈ s.1, x.2.1 = M.block _ (g (pt x.1))) : Leaves (fun r => (r.2.1.map (·.1)).Nodup ∧
    ∀ x ∈ r.2.1, x.2.1 = M.block _ (g (pt x.1))) (Select.given g (p.serve (below M ans pt see P none) s)) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b s hs
  | ask x k ih =>
    rcases x with ((z | z) | x) | x | a | x
    · exact ih _ s hs
    · exact fun v => ih v s hs
    · exact ih _ s hs
    · simp only [Prog.serve, below, owner]
      split
      · exact ih _ (s.1, _) hs
      · rename_i he
        refine fun y => ih _ (s.1 ++ [(x, _, _)], _) ⟨?_, fun e he => (List.mem_append.1 he).elim (hs.2 e) fun h => by
          rw [List.mem_singleton.1 h]⟩
        simpa [List.nodup_append, hs.1] using he
    · exact ih _ (s.1, _) hs
    · exact ih _ s hs
theorem idle_reads (g : Table V) : Leaves (fun r => (r.1.2.1.map (·.1)).Nodup ∧ ∀ x ∈ points M pk r.2.1 r.1.2.1,
    x.2 = M.block _ (g x.1)) (Select.given g (idle M ans see B pk)) := by
  simp only [idle, Select.given, via_bind, via_map]
  refine Hop.leaves_bind (P := (· = M.block _ (g (M.seedAt pk.1)))) rfl fun c hc => Hop.leaves_bind (Hop.leaves_true _) fun t _ P => ?_
  refine Hop.leaves_bind (p := Select.given g ((B pk).serve (below M ans (M.inputAt pk) see P none) ([], [])))
    (f := fun x => pure (x, c, t)) (below_keeps ans see g _ P (B pk) ([], []) (by simp)) fun r hr => ⟨hr.1, fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hc
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hr.2 y hy
variable [∀ z, Fintype (V z)]
/-- A counted program lists points with their blocks. -/
theorem has_of (hT : Select.Tuples) (hE : Whole E) {p : Prog (Z ⊕ G) (Two V RG) β} (c : Select.Player (fun _ => true) M.counts q d h p)
    (pts : β → List (Z × M.X)) (z₀ : Z) (fit : ∀ r, ∀ x ∈ pts r, M.counts x.1 ∧ (ν x.1).map (M.block x.1) = unif M.X)
    (rd : ∀ g, Leaves (fun r => ∀ x ∈ pts r, x.2 = M.block _ (g x.1)) (Select.given g p)) {t} (S : Set (Fin t → M.X))
    {ε : ℝ} (hS : mass (unif _) S ≤ ε) :
    (beside (.random ν) E).law ((fun r => Has S (pts r)) <$> p) True ≤ .ofReal (work q d (h + 1 : ℕ) ^ t * ε) := by
  have := hT Unit Z G M.X _ V RG ν (.pure ()) (fun _ => E) (fun _ => true) M.counts t
    ⟨fun _ z => M.counts z ∧ (ν z).map (M.block z) = unif M.X, fun _ => M.block, fun _ => unif M.X⟩ (fun _ => S)
    (fun _ => p) (fun _ r => Has S (pts r)) (fun r => if h : Has S (pts r) then fun i => (h.choose i).1 else fun _ => z₀) q d h ε
    (fun _ z hz => ⟨hz.1, fun y => by rw [hz.2]⟩) (fun _ => ⟨Proof.whole_tabled hE _, c, fun g _ y hy hw => ?_⟩) ?_
  · rw [mean_pure] at this
    exact this.trans (le_of_eq (by push_cast; rfl))
  · obtain ⟨s, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have rd := lawWith_leaves (rd g) s r hr
    obtain ⟨a, b, c⟩ := hw.choose_spec
    rw [dif_pos hw]
    generalize hw.choose = u at a b c
    exact ⟨b, fun i => fit _ _ (a i), (funext fun i => rd _ (a i) : (fun i => (u i).2) = _) ▸ c⟩
  · rw [mean_pure]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hS)
    rw [mass, show (unif _).toOuterMeasure S = _ from (mean_ind _ (· ∈ S)).symm, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    refine tsum_congr fun y => congrArg (· * _) ?_
    simp [unif_apply, ENNReal.inv_pow]
theorem has_le (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) (c : Counted mark onH 1 q d h (B pk)) {t} (S : Set (Fin t → M.X))
    {ε : ℝ} (hS : mass (unif _) S ≤ ε) : (beside (.random ν) E).law ((fun r => Has S (points M pk r.2.1 r.1.2.1)) <$>
      idle M ans see B pk) True ≤ .ofReal (work q d (h + 2 : ℕ) ^ t * ε) := by
  refine (has_of hT hE (idle_counted ans see pk ok c) (fun r => points M pk r.2.1 r.1.2.1) (M.seedAt pk.1) (fun r x hx => ?_)
    (fun g => Qrom.leaves_imp (fun _ h => h.2) (idle_reads ans see pk g)) S hS).trans (by rw [Nat.add_comm 1 h])
  rcases List.mem_cons.1 hx with e | e
  · rw [e]; exact ok.seeds _
  · obtain ⟨y, -, e⟩ := List.mem_map.1 e
    rw [← e]; exact ok.hashes _ _
end Vrf.Symmetric.Ideal
