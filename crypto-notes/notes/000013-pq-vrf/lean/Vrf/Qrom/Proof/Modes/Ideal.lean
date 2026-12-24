import Vrf.Qrom.Proof.Modes.Counts
import Vrf.Qrom.Proof.Modes.Loads
import Common.Tools.OracleTable
/-! # The ideal game as one host, and the finders -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal
variable {K Ky Hv Us T Z G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type} (F : Mode M Ky Hv) (Q : ℕ) (home : Us → Z)
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky] [Nonempty Ky] [Fintype Hv] [Nonempty Hv]
  [Fintype Us] (test : Option (Us → Ky) → (x : T) → U x) (ρ : (x : G) → PMF (RG x))

/-- The entries of a batch. -/
def fresh {n : ℕ} (c : Fin n → Us × Z) (v : Fin n → Hv) (y : ∀ i, M (F.key (v i))) : List (Entry F Us Z) :=
  List.ofFn fun i => ⟨((c i).1, (c i).2, v i), y i⟩
/-- The ideal game as one host, whose state lists the requests with their answers. -/
def rich (P : ∀ k, Equiv.Perm (M k)) : (x : Ask M Us T Z G) → List (Entry F Us Z) →
    Prog (Z ⊕ G) (Side Z Hv RG) (x.Reply Hv U RG × List (Entry F Us Z))
  | .fwd k a, e => .ret (P k a, e)
  | .inv k b, e => .ret ((P k).symm b, e)
  | .test x, e => .ret (test none x, e)
  | .side x, e => .ask x fun r => .ret (r, e)
  | .eval _ c, e => if Refused Q home c (e.map (·.1)) then .ret (none, e) else (hashes fun i => (c i).2) >>= fun v =>
      .draw (unif (∀ i, M (F.key (v i)))) fun y => .ret (some fun i => ⟨_, y i⟩, e ++ fresh F c v y)
theorem rich_no {P n} {c : Fin n → Us × Z} {e} (h : Refused Q home c (e.map (·.1))) :
    rich (RG := RG) F Q home test P (.eval n c) e = .ret (none, e) := if_pos h
theorem rich_yes {P n} {c : Fin n → Us × Z} {e} (h : ¬ Refused Q home c (e.map (·.1))) :
    rich (RG := RG) F Q home test P (.eval n c) e = (hashes fun i => (c i).2) >>= fun v =>
      .draw (unif (∀ i, M (F.key (v i)))) fun y => .ret (some fun i => ⟨_, y i⟩, e ++ fresh F c v y) := if_neg h
variable (p : Prog (Ask M Us T Z G) (Ask.Reply Hv U RG) α)
theorem held_rich (P) : p.serve (held F Q home test) (P, []) =
    (fun r => (r.1, P, r.2.map (·.1))) <$> p.serve (rich F Q home test P) [] := by
  refine (serve_abs (fun e : List (Entry F Us Z) => (P, e.map (·.1))) (fun x e => ?_) p []).symm
  rcases x with _ | _ | _ | ⟨n, c⟩ | _
  iterate 3 rfl
  · by_cases h : Refused Q home c (e.map (·.1))
    · rw [rich_no F Q home test h, held, front_no F Q home h]; rfl
    · rw [rich_yes F Q home test h, held_yes F Q home test h, _root_.map_bind]
      refine congrArg _ (funext fun v => congrArg _ (funext fun y => ?_))
      show Prog.ret _ = _
      simp [fresh, List.map_ofFn, comp_def]
  · rfl
theorem lifted_host {β : Type} (b P s l) (u : Prog (Z ⊕ G) (Side Z Hv RG) β) :
    (lifted (M := M) u).serve (Keyed.host test b P s) l = (·, l) <$> u := by
  induction u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem game_rich (P s) : (Prod.fst <$> p.serve (front F Q home) []).serve (Keyed.host test false P s) [] =
    (fun r => (r.1, r.2.map (logged F))) <$> p.serve (rich F Q home test P) [] := by
  rw [Common.serve_map, serve_serve_pair, show (([], []) : List (Us × Z × Hv) × Keyed.Log M (Us → Ky)) =
    (fun e : List (Entry F Us Z) => (e.map (·.1), e.map (logged F))) [] from rfl,
    ← serve_abs (h := rich F Q home test P) (fun e : List (Entry F Us Z) => (e.map (·.1), e.map (logged F))) fun x e => ?_]
  · simp only [Functor.map_map]
  rcases x with _ | _ | _ | ⟨n, c⟩ | _
  iterate 3 rfl
  · by_cases h : Refused Q home c (e.map (·.1))
    · rw [rich_no F Q home test h, front_no F Q home h]; rfl
    · rw [rich_yes F Q home test h, front_yes F Q home h, serve_seq, lifted_host, bind_map_left, _root_.map_bind, _root_.map_bind]
      refine congrArg _ (funext fun v => congrArg (Prog.draw _) (funext fun y => ?_))
      show Prog.ret _ = Prog.ret _
      simp [fresh, List.map_ofFn, comp_def, logged]; rfl
  · rfl

/-- The oracles of the world. -/
abbrev laws : (x : Z ⊕ G) → PMF (Side Z Hv RG x) | .inl _ => unif Hv | .inr x => ρ x
/-- The mean of φ on the list of requests and the table at the end of the ideal game. -/
def run (φ : α → List (Entry F Us Z) → Tab (Side Z Hv RG) → ℝ≥0∞) : ℝ≥0∞ := mean (unif _) fun P =>
  mean (lawWith (ro (laws ρ)) (p.serve (rich F Q home test P) []) fun _ => none) fun r => φ r.1.1 r.1.2 r.2
theorem mean_world {β : Type} (u : Prog (Z ⊕ G) (Side Z Hv RG) β) (φ : β → ℝ≥0∞) :
    mean ((world Z Hv ρ).law u) φ = mean (lawWith (ro (laws ρ)) u fun _ => none) fun r => φ r.1 :=
  by
  have e : world Z Hv ρ = Env.random (laws ρ) := congrArg Env.random (funext fun x => by cases x <;> rfl)
  rw [e]; exact (Env.mean_law _ u φ).trans (mean_pure _ _)
theorem ideal_eq (V) : chance F test ρ Q home false p V =
    (run F Q home test ρ p fun a e _ => mean (unif _) fun s => ind (V (a, s, e.map (logged F)))).toReal := by
  unfold chance Keyed.chance Core.mass Keyed.game run
  rw [← mean_ind, mean_world]
  simp only [mean_lawWith_sample_seq, game_rich, bind_pure_comp, mean_lawWith_map]
  rw [mean_comm]
  exact congrArg _ (congrArg _ (funext fun P => mean_comm _ _ _))

theorem keeps {β : Type} (u : Prog (Z ⊕ G) (Side Z Hv RG) β) (t) : ∀ r ∈ (lawWith (ro (laws ρ)) u t).support,
    ∀ z v, t z = some v → r.2 z = some v :=
  lawWith_inv (Inv := fun t' : Tab (Side Z Hv RG) => ∀ z v, t z = some v → t' z = some v) (fun x t' i r hr z v e => by
    obtain ⟨a, b⟩ := mem_ro _ hr
    rw [a]
    by_cases c : z = x
    · subst c; simp [b v (i z v e)]
    · simp [c, i z v e]) u fun _ _ e => e
theorem hashes_tab {n : ℕ} (x : Fin n → Z) (t) : ∀ r ∈ (lawWith (ro (laws ρ)) (hashes (Hv := Hv) x) t).support,
    ∀ i, r.2 (.inl (x i)) = some (r.1 i) := by
  induction n generalizing t with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr i
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases ?_ (fun i => ih (fun i => x i.succ) _ b hb i) i
    rw [lawWith_call] at ha
    exact keeps ρ _ _ b hb _ _ (by rw [(mem_ro _ ha).1]; simp)
/-- At most Q requests, allowed together, with the values of the table. -/
def Sound (e : List (Entry F Us Z)) (t : Tab (Side Z Hv RG)) : Prop :=
  e.length ≤ Q ∧ (e.map (tag F)).Pairwise (Allowed home) ∧ ∀ x ∈ e, t (.inl x.1.2.1) = some x.1.2.2
theorem sound (P) : ∀ r ∈ (lawWith (ro (laws ρ)) (p.serve (rich F Q home test P) []) fun _ => none).support,
    Sound F Q home r.1.2 r.2 := by
  refine lawWith_serve_inv (Inv := Sound F Q home) (fun x e t i r hr => ?_) p ⟨Nat.zero_le _, List.Pairwise.nil, by simp⟩
  have old : ∀ x ∈ e, r.2 (.inl x.1.2.1) = some x.1.2.2 := fun y hy => keeps ρ _ t r hr _ _ (i.2.2 y hy)
  have same : r.1.2 = e → Sound F Q home r.1.2 r.2 := fun u => u ▸ ⟨u ▸ i.1, u ▸ i.2.1, u ▸ old⟩
  rcases x with _ | _ | _ | ⟨n, c⟩ | _
  iterate 3 exact same (by rw [mem_lawWith_pure.1 hr])
  · by_cases h : Refused Q home c (e.map (·.1))
    · rw [rich_no F Q home test h] at hr; exact same (by rw [mem_lawWith_pure.1 hr])
    · rw [rich_yes F Q home test h] at hr
      obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have er := mem_lawWith_pure.1 hr
      rw [Refused, not_or, not_lt, not_not, List.length_map, List.map_map] at h
      rw [er] at old ⊢
      refine ⟨by simpa [fresh] using h.1, by rw [fresh, List.map_append, List.map_ofFn]; exact h.2, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact old x hx
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        exact hashes_tab ρ _ t v hv j
  · obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact same (by rw [mem_lawWith_pure.1 hr])
theorem run_mono {φ φ' : α → List (Entry F Us Z) → Tab (Side Z Hv RG) → ℝ≥0∞}
    (h : ∀ a e t, Sound F Q home e t → φ a e t ≤ φ' a e t) : run F Q home test ρ p φ ≤ run F Q home test ρ p φ' :=
  mean_mono _ fun P _ => mean_mono _ fun r hr => h _ _ _ (sound F Q home test ρ p P r hr)
theorem run_add (φ φ' : α → List (Entry F Us Z) → Tab (Side Z Hv RG) → ℝ≥0∞) :
    run F Q home test ρ p (fun a e t => φ a e t + φ' a e t) = run F Q home test ρ p φ + run F Q home test ρ p φ' := by
  simp only [run, mean_add]
theorem run_const (c : ℝ≥0∞) : run F Q home test ρ p (fun _ _ _ => c) = c := by simp only [run, mean_const]

/-- A list with t fitting points lets the finder win. -/
theorem has_le [Inhabited Z] {t : ℕ} (ok) (X : Set (Fin t → Hv))
    (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α)
    {q d h} (hA : A.Caps Ask.oracle 1 q d h) : run F Q home test ρ (A.shadow ()) (fun _ e _ => ind (Has ok X (e.map (·.1)))) ≤
      .ofReal (found ρ ok X ((finder F test Q home ok X A).shadow ())) := by
  rw [found, Env.ofReal_pr, ← mean_ind_true, mean_world, mean_lawWith_seq]
  refine le_trans (mean_mono _ fun P _ => ?_) (mean_bind _ _ _).ge
  refine le_trans ?_ (congrArg (Common.mean · _) ((shadow_serve (h := held F Q home test) _ (hA.2 ())
    (fun _ u => stays_plain (held_pointwise F Q home test) u) A.start (P, [])).lawWith_eq _ _)).le
  rw [← bind_eq, mean_lawWith_seq]
  erw [held_rich]
  rw [mean_lawWith_map]
  refine mean_mono _ fun r hr => ?_
  dsimp only
  by_cases c : Has ok X (r.1.2.map (·.1))
  · rw [ind_pos c]
    erw [mean_pure, dif_pos c]
    rw [mean_lawWith_seq]
    refine le_mean _ fun v hv => le_trans ?_ (mean_pure _ _).ge
    refine (ind_pos ?_).ge
    obtain ⟨m, inj, hX⟩ := c.choose_spec
    refine ⟨inj, (funext fun i => ?_ : _ = v.1) ▸ hX⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 (m i)
    have := keeps ρ _ _ v hv _ _ ((sound F Q home test ρ _ P r hr).2.2 x hx)
    rw [ex, hashes_tab ρ _ _ v hv i] at this
    exact (Option.some.inj this).symm
  · rw [ind_neg c]; exact zero_le

end Vrf.Qrom.Modes
