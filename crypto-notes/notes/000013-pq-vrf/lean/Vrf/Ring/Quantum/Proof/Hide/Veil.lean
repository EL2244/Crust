import Vrf.Ring.Quantum.Proof.Hide.Chain
import Vrf.Math.SteadyLaws
/-! # Records that differ at hidden points

A request leaves a note. On the left its record also reads a coin u, which nothing else reads. -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Vrf.Late Function
open scoped ENNReal
variable {G Z St P K N U A A' α : Type} {RG : G → Type} {V : Z → Type}
theorem counter_prove (side : Table RG) (rep : A → Option P) (look : Notes St A → Table V) (sv s u l) :
    counter side False rep look sv (.prove s u) l = (sv s l).map fun r => (rep r, (s, r) :: l) := by
  show Option.elim (List.find? _ l) _ _ = _
  rw [List.find?_eq_none.2 (by simp)]; rfl
theorem counter_map {side : Table RG} {rep : A → Option P} {rep' : A' → Option P} {look : Notes St A → Table V} {look' sv sv'} (π : A → A')
    (hr : ∀ y, rep' (π y) = rep y) (hl : ∀ l, look' (read π l) = look l) (law : ∀ s l, (sv s l).map π = sv' s (read π l))
    (p : Asker RG V St Unit P α) (φ : α × Notes St A' → ℝ≥0∞) :
    mean (lawWith (counter side False rep look sv) p []) (fun r => φ (r.1, read π r.2)) =
      mean (lawWith (counter side False rep' look' sv') p []) φ := by
  refine through (read π) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x l _ ψ => ?_) p φ [] trivial
  cases x with
  | prove s u =>
    simp only [counter_prove, mean_map, ← hr, ← law]; rfl
  | _ => simp [counter, hl]
theorem veiled (side : Table RG) (τ : PMF (Table V)) (ξ : PMF U) (note : Table V → St → PMF N) (right : N → Out V P K)
    (left : N → U → Out V P K) (f : Table V → St → PMF (Out V P K)) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (rep : ∀ a u, (left a u).reply = (right a).reply)
    (dom : ∀ a u z, (right a).writes z = none → (left a u).writes z = none)
    (rare : ∀ a z, ¬ (right a).flag → mean ξ (fun u => ind ((left a u).writes z ≠ (right a).writes z)) ≤ .ofReal ε)
    (le : ∀ g s (ψ : Out V P K → ℝ≥0∞), mean (note g s) (fun a => mean ξ fun u => ψ (left a u) * ind (¬ (right a).flag)) ≤ mean (f g s) ψ)
    (stuck : ∀ g s, mean (note g s) (fun a => ind (right a).flag) ≤ .ofReal η)
    {p : Asker RG V St Unit P Prop} {j q d h n : ℕ} (hp : Plays j q d h p) (hn : Law.Calls asks p n) :
    |won (play side False τ f p) - won (play side False τ (fun g s => (note g s).map right) p)| ≤
      √(Core.work (j * q) d h * ε) + n * η := by
  obtain ⟨u₀, -⟩ := ξ.support_nonempty
  let key (a : N) : Out V P K := { right a with key := none }
  have lose := spoils _ _ _ _ _ _ RG V side False τ (fun g s => (note g s).map key) p n η 0 hη le_rfl
    (by convert hn using 2 with c; cases c <;> rfl) (fun g s => by rw [mean_map]; exact stuck g s) fun g s l _ _ => by simp [key, ind]
  have := gap_le (play side False τ f p) (play side False τ (fun g s => (note g s).map right) p) (e := .ofReal (cost j q d h ε) +
    mean (play side False τ (fun g s => (note g s).map key) p) fun r => ind (Bad r.2)) (by simp [mean_ind_ne_top]) fun out => ?_
  · rw [ENNReal.toReal_add (by simp) (mean_ind_ne_top _ _), ENNReal.toReal_ofReal (cost_nonneg hε)] at this
    exact this.trans (add_le_add cost_le (lose.trans_eq (by ring)))
  simp only [play, mean_bind]
  rw [← add_assoc, ← mean_add_const, ← mean_add]
  refine mean_mono _ fun g _ => ?_
  let cell (c : Fin n → U) (i : ℕ) : U := if h : i < n then c ⟨i, h⟩ else u₀
  let sv (s : St) (l : Notes St (N × ℕ)) : Prog (Fin n) (fun _ => U) (N × ℕ) := (·, l.length) <$> sample (note g s)
  let Inv (l : Notes St (N × ℕ)) (T : Over fun _ : Fin n => U) : Prop := (T = fun _ => none) ∧ ∀ y ∈ l, y.2.2 < l.length
  let bad {B : Type} (l : Notes St (N × B)) : Prop := (∃ y ∈ l, (right y.2.1).flag) ∨ n < l.length
  have stays {B : Type} (y) (l : Notes St (N × B)) (b : bad l) : bad (y :: l) :=
    b.imp (fun ⟨x, m, e⟩ => ⟨x, List.mem_cons_of_mem _ m, e⟩) fun b => b.trans (Nat.lt_succ_self _)
  have keeps (s l T) (_ : New False s l) (i : Inv l T) : ∀ r ∈ (lawWith (rand fun _ => ξ) (sv s l) T).support, Inv ((s, r.1) :: l) r.2 := fun r hr => by
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨(mem_lawWith_sample.1 hv).2.trans i.1, List.forall_mem_cons.2 ⟨Nat.lt_succ_self _, fun y m => (i.2 y m).trans (Nat.lt_succ_self _)⟩⟩
  have run (π : N → Out V P K) (a : ∀ y, (π y).reply = (right y).reply) (b : ∀ y, (π y).writes = (right y).writes) (φ) :=
    clerk_fresh (side := side) (once := False) (rep := fun y => (right y.1).reply) (look := fun l => view (read (right ·.1) l) g)
      (look' := (view · g)) (sv' := fun s _ => (note g s).map π) (fun y : N × ℕ => π y.1) (fun _ => ξ) (sv := sv) (fun _ => a _)
      (fun l => funext fun z => by simp only [view_read, b]) (Inv := Inv) ⟨rfl, by simp⟩ keeps
      (fun s l T _ _ ψ => by simp only [sv, mean_lawWith_map, mean_lawWith_sample, mean_map]) p φ
  rw [desk_eq, ← run right (fun _ => rfl) fun _ => rfl]
  refine (mean_le_add_bad (g' := fun r : Prop × Notes St (N × ℕ) × _ => ind (out r.1 ∧ ¬ bad r.2.1)) _
    (fun _ => ind_le_one _) fun r _ n => ind_mono fun o => ⟨o, n⟩).trans (add_le_add ?_ ?_)
  · refine (clerk_late (fun _ => ξ) (fun l c => view (read (fun y => left y.1 (cell c y.2)) l) g) (sv := sv) (bad := bad) hε (Inv := Inv)
      ⟨rfl, by simp⟩ keeps stays (fun z l T i b => ?_) p hp out).trans (add_le_add ?_ le_rfl)
    · have lt (y) (m : y ∈ l) : y.2.2 < n ∧ ¬ (right y.2.1).flag := ⟨(i.2 y m).trans_le (not_lt.1 fun c => b (.inr c)), fun c => b (.inl ⟨y, m, c⟩)⟩
      rw [i.1]
      simp only [view_read]
      clear i b
      induction l with
      | nil => simp [ind]
      | cons y l ih =>
        simp only [List.findSome?_cons]
        cases e : (right y.2.1).writes z with
        | none => simp only [dom _ _ _ e]; exact ih fun y m => lt y (List.mem_cons_of_mem _ m)
        | some v =>
          obtain ⟨a, b⟩ := lt y List.mem_cons_self
          refine le_trans (mean_ind_mono _ fun c _ ne => ?_) ((Math.mean_pi_one (fun _ => ξ) ⟨_, a⟩ _).trans_le (rare y.2.1 z b))
          intro c'
          refine ne ?_
          rw [show cell (fill (fun _ => none) c) y.2.2 = c ⟨_, a⟩ from dif_pos a, c', e]
    · let tp (s : St) (l : Notes St (N × U)) : Prog (Fin n) (fun _ => U) (N × U) := sample (note g s) >>= fun a =>
        if h : l.length < n then (a, ·) <$> call (R := fun _ => U) ⟨_, h⟩ else pure (a, u₀)
      let sv' (s : St) (l : Notes St (N × U)) : PMF (N × U) := (note g s).bind fun a => if l.length < n then ξ.map (a, ·) else .pure (a, u₀)
      have one (c : Fin n → U) := counter_map (side := side) (rep := fun y => (right y.1).reply) (rep' := fun y => (right y.1).reply)
        (look := fun l => view (read (fun y => left y.1 (cell c y.2)) l) g) (look' := fun l => view (read (fun y => left y.1 y.2) l) g)
        (sv := fun s l => fixed c (sv s l)) (sv' := fun s l => fixed c (tp s l)) (fun y : N × ℕ => (y.1, cell c y.2)) (fun _ => rfl)
        (fun l => by simp only [Late.read, List.map_map]; rfl) (fun s l => by
          simp only [sv, tp, cell, Math.fixed_map, Math.fixed_seq, Math.fixed_sample, List.length_map, PMF.map_comp]
          split_ifs with lt <;> refine (PMF.bind_pure_comp ..).symm.trans (congrArg _ (funext fun a => ?_))
          exacts [congrArg (fun u => PMF.pure (a, u)) (dif_pos lt), congrArg (fun u => PMF.pure (a, u)) (dif_neg lt)]) p fun r => ind (out r.1 ∧ ¬ bad r.2)
      have two (c : Fin n → U) (l : Notes St (N × ℕ)) : bad (read (fun y : N × ℕ => (y.1, cell c y.2)) l) ↔ bad l := by simp [bad]
      simp only [two] at one
      simp only [one]
      rw [tape_fresh (fun _ => ξ) (sv := tp) (sv' := sv') (Inv := fun l T => ∀ i : Fin n, l.length ≤ i → T i = none) (fun _ _ => rfl)
        (fun s l T _ i r hr k hk => ?_) fun s l T _ i ψ => ?_, desk_eq]
      · refine le_trans (by exact le_rfl) <| counter_below (fun y : N × U => left y.1 y.2) (fun _ => rep ..) (fun _ => rfl) stays
          (fun s l _ ψ => ?_) p out
        by_cases lt : l.length < n
        · refine le_trans ?_ (le g s ψ)
          simp only [sv', if_pos lt, mean_bind, mean_map]
          exact mean_mono _ fun a _ => mean_mono _ fun u _ => mul_le_mul_right (ind_mono fun b c => b (.inl ⟨_, List.mem_cons_self, c⟩)) _
        · exact (mean_le _ fun x _ => by rw [ind_neg, mul_zero]; exact not_not.2 (.inr (Nat.lt_succ_of_le (not_lt.1 lt)))).trans zero_le
      · rw [lawWith_sample_seq] at hr
        obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [List.length_cons] at hk
        split_ifs at hr with lt
        · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
          simp only [lawWith_call, rand, Env.random, i ⟨_, lt⟩ le_rfl] at hv
          obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
          have ne : k ≠ ⟨_, lt⟩ := fun e => by rw [e] at hk; simp at hk
          simpa [ne] using i k (by omega)
        · obtain rfl := mem_lawWith_pure.1 hr; exact i k (by omega)
      · simp only [tp, sv', mean_lawWith_sample_seq, mean_bind]
        refine congrArg _ (funext fun a => ?_)
        split_ifs with lt
        · simp only [mean_lawWith_map, lawWith_call, rand, Env.random, i ⟨_, lt⟩ le_rfl, mean_map]
        · simp [lawWith_ret]
  · have := run key (fun _ => rfl) (fun _ => rfl) fun r => ind ((∃ y ∈ r.2, y.2.flag) ∨ n < r.2.length)
    rw [desk_eq]
    refine le_of_eq_of_le (Eq.trans (by simp [bad, key]) this) (mean_ind_mono _ fun r hr b => .inr (b.resolve_right ?_))
    exact not_lt.2 (length_le (fun _ _ => rfl) hn r hr)
end Vrf.Ring.Hide
