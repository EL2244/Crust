import Vrf.Math.Late.Proof.Desk
/-! # The planted table, and the left game on a tape of coins -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable {G Z St P K A α : Type} {RG : G → Type} {V : Z → Type}

theorem pi_two {C : K → Type} [Fintype K] [e : DecidableEq K] (ν : (k : K) → PMF (C k)) (i j : K) (F : Table C → ℝ≥0∞) :
    mean (pi ν) F = mean (ν i) fun v => mean (ν j) fun w => mean (pi ν) fun c => F (update (update c j w) i v) := by
  obtain rfl : e = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  rw [Tape.pi_update ν i]
  exact congrArg _ (funext fun v => Tape.pi_update ν j _)
theorem mem_pi {C : K → Type} [Fintype K] {ν : (k : K) → PMF (C k)} {c} (h : c ∈ (pi ν).support) (k) : c k ∈ (ν k).support :=
  Finset.prod_ne_zero_iff.1 h k (Finset.mem_univ k)
theorem one_key (π : A → Out V P K) {l : Notes St A} (good : ¬ Bad (read π l)) {k : K} {y y'} (hy : y ∈ l) (hy' : y' ∈ l)
    (e : k ∈ (π y.2).key) (e' : k ∈ (π y'.2).key) : y = y' := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    rw [read, List.map_cons, bad_cons, not_or, not_or] at good
    have no (y) (hy : y ∈ l) (e : k ∈ (π y.2).key) (e' : k ∈ (π x.2).key) : False :=
      good.2.2 ⟨k, e', _, List.mem_map_of_mem hy, e⟩
    rcases List.mem_cons.1 hy with h | h <;> rcases List.mem_cons.1 hy' with h' | h'
    exacts [h.trans h'.symm, (no _ h' e' (h ▸ e)).elim, (no _ h e (h' ▸ e')).elim, ih good.1 h h']
theorem view_read (π : A → Out V P K) (l : Notes St A) (g : Table V) (z : Z) :
    view (read π l) g z = (l.findSome? fun y => (π y.2).writes z).getD (g z) := by
  rw [view, read, List.findSome?_map]; rfl
theorem findSome_one {β γ : Type} {l : List β} {f : β → Option γ} {y} (hy : y ∈ l) (h : ∀ x ∈ l, x = y ∨ f x = none) :
    l.findSome? f = f y := by
  cases e : l.findSome? f with
  | none => exact (List.findSome?_eq_none_iff.1 e y hy).symm
  | some v =>
    obtain ⟨x, hx, e'⟩ := List.exists_of_findSome?_eq_some e
    rcases h x hx with rfl | n
    · exact e'.symm
    · rw [n] at e'; cases e'
theorem findSome_congr {β γ : Type} {l : List β} {f f' : β → Option γ} (h : ∀ x ∈ l, f x = f' x) :
    l.findSome? f = l.findSome? f' := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.findSome?_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

namespace Slots
variable (Γ : Slots V St P K)
abbrev Cell : K ⊕ K → Type := Two (fun _ => Γ.W) fun _ => Γ.U
def cells : (c : K ⊕ K) → PMF (Γ.Cell c) | .inl k => Γ.cell k | .inr k => Γ.rest k
def sown (c : Table Γ.Cell) (g : Table V) (k : K) : Γ.X × Table V := Γ.plant k (c (.inl k)) (c (.inr k)) g
/-- The table with the slots of S planted. -/
def plantedOn (S : K → Prop) (c : Table Γ.Cell) (g : Table V) : Table V := fun z =>
  (Γ.slot z).elim (g z) fun k => if S k then (Γ.sown c g k).2 z else g z
abbrev planted := Γ.plantedOn fun _ => True
variable {Γ} {τ good ε} (ok : Γ.Ok τ good ε)
theorem near_off {S : K → Prop} {k} (h : ¬ S k) (c g) : Γ.Near k g (Γ.plantedOn S c g) := fun z e => by
  rcases e with e | e <;> simp [plantedOn, e, h]
include ok
theorem near_sown (c g k) : Γ.Near k (Γ.planted c g) (Γ.sown c g k).2 := fun z e => by
  rcases e with e | e
  · simp [plantedOn, e]
  · rw [sown, ok.writes _ _ _ _ _ (by simp [e])]; simp [plantedOn, e]

theorem law_on [Fintype K] (S : Finset K) (F : (K → Γ.X) → Table V → ℝ≥0∞) :
    mean (pi Γ.coins) (fun x => mean (pi Γ.cells) fun c => mean τ fun g =>
      F (fun k => if k ∈ S then (Γ.sown c g k).1 else x k) (Γ.plantedOn (· ∈ S) c g)) =
    mean (pi Γ.coins) fun x => mean τ (F x) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have this (c g) : Γ.plantedOn (fun _ => False) c g = g := funext fun z => by unfold plantedOn; cases Γ.slot z <;> simp
    simp [this]
  | insert k S hk ih =>
    let F' (w u) (x : K → Γ.X) (g : Table V) := F (update x k (Γ.plant k w u g).1) (Γ.plant k w u g).2
    have step (x : K → Γ.X) (w u c g) :
        F (fun j => if j ∈ insert k S then (Γ.sown (update (update c (.inr k) u) (.inl k) w) g j).1 else x j)
          (Γ.plantedOn (· ∈ insert k S) (update (update c (.inr k) u) (.inl k) w) g) =
        F' w u (fun j => if j ∈ S then (Γ.sown c g j).1 else x j) (Γ.plantedOn (· ∈ S) c g) := by
      have here : Γ.sown (update (update c (.inr k) u) (.inl k) w) g k = Γ.plant k w u g := by simp [sown]
      have there (j) (e : j ≠ k) : Γ.sown (update (update c (.inr k) u) (.inl k) w) g j = Γ.sown c g j := by simp [sown, e]
      have r := ok.reads k w u g _ (near_off (S := (· ∈ S)) hk c g)
      simp only [F']
      congr 1
      · funext j
        by_cases e : j = k
        · subst e; simp [here, r.1]
        · simp [e, there j e]
      · funext z
        by_cases e : Γ.slot z = some k
        · rw [← r.2 z (.inl e)]; simp [plantedOn, e, here]
        · rw [ok.writes _ _ _ _ _ e]
          unfold plantedOn
          cases e' : Γ.slot z with
          | none => rfl
          | some j => have : j ≠ k := fun h => e (h ▸ e'); simp [this, there j this]
    calc _ = mean (Γ.cell k) fun w => mean (Γ.rest k) fun u => mean (pi Γ.coins) fun x => mean τ (F' w u x) := by
          simp only [← ih, ← step]
          simp only [← mean_comm (pi Γ.coins)]
          exact congrArg _ (funext fun x => pi_two Γ.cells (.inl k) (.inr k) _)
      _ = _ := by
          rw [Tape.pi_update Γ.coins k]
          simp only [← mean_comm (pi Γ.coins)]
          refine congrArg _ (funext fun x => ?_)
          simpa only [mean_bind, mean_map] using congrArg (mean · fun y => F (update x k y.1) y.2) (ok.law k)
/-- The coins of all slots with the planted table have the law of the left game. -/
theorem law_all [Fintype K] (F : (K → Γ.X) → Table V → ℝ≥0∞) :
    mean τ (fun g => mean (pi Γ.cells) fun c => F (fun k => (Γ.sown c g k).1) (Γ.planted c g)) =
      mean τ fun g => mean (pi Γ.coins) fun x => F x g := by
  have := law_on ok Finset.univ F
  simp only [Finset.mem_univ, if_true, mean_const] at this
  rw [mean_comm, this, mean_comm]
omit ok

variable (Γ)
def tapeL (g : Table V) (s : St) (l : Book V St P K) : Prog K (fun _ => Γ.X) (Out V P K) :=
  sample (Γ.pick g s) >>= fun y => y.elim (pure ⟨none, none, fun _ => none, False⟩) fun y =>
    take Γ.coins (∃ e ∈ l, y.1 ∈ e.2.key) y.1 >>= fun x => (fun r => ⟨r.1, some y.1, r.2, False⟩) <$> sample (Γ.left y.1 y.2 s x g)
theorem tapeL_eq [Fintype K] (side : Table RG) (once : Prop) (g : Table V) (p : Asker RG V St Unit P α) (φ : α × _ → ℝ≥0∞) :
    mean (pi Γ.coins) (fun x => mean (lawWith (counter side once (·.reply) (view · g) fun s l => fixed x (Γ.tapeL g s l)) p []) φ) =
      mean (lawWith (desk side once g (Γ.serveL g)) p []) φ := by
  rw [desk_eq]
  refine tape_fresh Γ.coins (Inv := fun l T => ∀ k, (¬ ∃ e ∈ l, k ∈ e.2.key) → T k = none) (fun _ _ => rfl)
    (fun s l T _ i r hr k hk => ?_) (fun s l T _ i ψ => ?_) p φ
  · rw [tapeL, lawWith_sample_seq] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have old : T k = none := i k fun ⟨e, he, h⟩ => hk ⟨e, List.mem_cons_of_mem _ he, h⟩
    cases y with
    | none => obtain rfl := mem_lawWith_pure.1 hr; exact old
    | some y =>
      rw [Option.elim_some, take_law _ (i _)] at hr
      obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
      have ne : k ≠ y.1 := fun e => hk ⟨_, List.mem_cons_self, by simp [e]⟩
      rw [(mem_lawWith_sample.1 hv).2]
      split_ifs
      exacts [old, (update_of_ne ne ..).trans old]
  · simp only [tapeL, serveL, mean_lawWith_sample_seq, mean_bind]
    refine congrArg _ (funext fun y => ?_)
    cases y with
    | none => simp [lawWith_ret]
    | some y => simp only [Option.elim_some, take_law _ (i _), mean_bind, mean_lawWith_map, mean_lawWith_sample, mean_map]
end Slots
end Vrf.Late
