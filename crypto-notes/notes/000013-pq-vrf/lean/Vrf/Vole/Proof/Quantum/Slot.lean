import Vrf.Vole.Proof.Quantum.Ends
/-! # Points by salts, and where the entries of a proof lie -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
/-- A running transcript: each challenge names the salt and shows the commitments. -/
structure Runs (slot : Pt R X → Option X.Salt) (cm : κ.C.D → S.Leaves S.Com) : Prop where
  own : ∀ σ z, κ.Mine σ z → slot z = some σ
  last : ∀ σ h i, κ.I σ h → slot (.grind (κ.d h) i) = some σ ∧ slot (.delta (κ.d h) i) = some σ
  salt : ∀ z, Pt.isSalt z → slot z = none
  inj : Injective κ.d
  first : ∀ g s σ f m, cm (val g (κ.C.first s σ f m)) = f.1
  second : ∀ g h α β m, cm (val g (κ.C.second h α β m)) = cm h
  next : ∀ g k h m, cm (val g (κ.C.next k h m)) = cm h
  third : ∀ g h a b, cm (val g (κ.C.third h a b)) = cm h
variable {κ} {slot cm} {g g' : Tab X R} {σ : X.Salt}
theorem Runs.rounds (ru : κ.Runs slot cm) (k a h l) : cm (val g (κ.C.rounds k a h l)).1 = cm h := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih => simp only [Chain.rounds, val_bind, ih, ru.next]
theorem Runs.look (ru : κ.Runs slot cm) (x c s d) : let v := val g (κ.O.look x σ c s d); cm v.h = fun i j => (v.t i j).1 := by
  obtain ⟨h₁, c₁, h₂, a⟩ := Ops.looks (O := κ.O) g x σ c s d
  intro v
  erw [show v.h = _ from a.h, ru.third, show h₂ = _ from congrArg Prod.fst a.rounds, ru.rounds, ru.second, a.first, ru.first]
theorem Runs.front (ru : κ.Runs slot cm) (x w k) : cm (val g (κ.front x w σ k)).1 = comsOf g σ (val g (κ.T.grow σ k.1 (w ∘ .inl))) := by
  rw [front_val]
  simp only [Chain.talk, val_bind, val_pure, ru.third, ru.rounds, ru.second, ru.first, Ops.commit, val_allD, at', val_call]
  rfl
theorem planOv_ne {h P} {z : Pt R X} (e : planOv h P z ≠ none) : ∃ i, z = .grind h i ∨ z = .delta h i := by
  cases z with
  | grind h' i => exact ⟨i, .inl (by rw [show h' = h from by_contra fun n => e (if_neg n)])⟩
  | delta h' i => exact ⟨i, .inr (by rw [show h' = h from by_contra fun n => e (if_neg n)])⟩
  | _ => exact (e rfl).elim
theorem labOv_ne {t l y} {z : Pt R X} (e : labOv σ t l y z ≠ none) : ∃ k, z = .label σ t k (l k) := by
  cases z with
  | label σ' t' k l' =>
    have : σ' = σ ∧ t' = t ∧ l' = l k := by_contra fun n => e (if_neg n)
    exact ⟨k, by rw [this.1, this.2.1, this.2.2]⟩
  | _ => exact (e rfl).elim
theorem fill_none {Z : Type} {V : Z → Type} {A : Over V} {g : Table V} {z} (h : A z = none) : Late.fill A g z = g z := by rw [Late.fill, h]; rfl
theorem fill_congr {Z : Type} {V : Z → Type} {A : Over V} {g g' : Table V} {z} (h : g z = g' z) : Late.fill A g z = Late.fill A g' z := by
  rw [Late.fill, Late.fill, h]
theorem plan_none {h P} {z : Pt R X} (n : ¬ z.isLast) : planOv h P z = none :=
  by_contra fun e => by obtain ⟨i, rfl | rfl⟩ := planOv_ne e <;> exact n trivial
theorem lack_none {m : κ.Kept} {w z} (n : ¬ Pt.isLabel m.σ z) : lack m w z = none :=
  by_contra fun e => by obtain ⟨i, rfl⟩ := labOv_ne e; exact n rfl
theorem told_label (m : κ.Kept) (w σ t k l) : told κ.tells m w (.label σ t k l) = lack m w (.label σ t k l) := by
  simp only [told, hashedTells, lack, labOv]
  by_cases a : σ = m.σ ∧ t = X.tag fun i j => (m.v.t i j).1
  · rw [if_pos a, Option.bind_some]
    refine if_congr ⟨fun e => ⟨a.1, a.2, by rw [e, add_comm l, ← add_assoc, add_self2, zero_add]⟩, fun e => ?_⟩ rfl rfl
    rw [e.2.2, add_right_comm, add_self2, zero_add]
  · rw [if_neg a, if_neg fun e => a ⟨e.1, e.2.1⟩]; rfl
theorem told_other (m : κ.Kept) (w) {z : Pt R X} (n : ∀ σ, ¬ z.isLabel σ) : told κ.tells m w z = told κ.A m w z := by
  cases z <;> first | rfl | exact (n _ rfl).elim
theorem hidden_share (x c s) (C : S.Leaves S.Com) : mean (unif S.Draws) (fun d =>
    ind ((fun i j => ((val g (κ.O.look x σ c s d)).t i j).1) = C)) ≤ .ofReal (1 / card S.Com ^ S.τ) := by
  have one (d : S.Draws) : ind ((fun i j => ((val g (κ.O.look x σ c s d)).t i j).1) = C) ≤ ind (d.2.2.1 = fun i => C i (part c i)) :=
    ind_mono fun e => by
      obtain ⟨_, _, _, a⟩ := Ops.looks (O := κ.O) g x σ c s d
      funext i; rw [← e, a.t]; simp
  refine (mean_mono _ fun d _ => one d).trans (le_of_eq ?_)
  simp only [mean_unif_prod, mean_const, mean_ind_eq, unif_apply, card_pi, Finset.prod_const, Finset.card_univ, card_fin]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by have := card_pos (α := S.Com); positivity), ENNReal.ofReal_pow (by positivity)]
  simp
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem hid_none {c y u t} {z : Pt R X} (n : ¬ z.isTree σ) : κ.H.hid σ c y u t z = none := by
  rw [Paths.hid, Ov.or, ok.own σ c y u z fun h => n (node_tree h)]
  cases z with
  | leaf σ' i j s => exact if_neg fun e => n e.1
  | _ => rfl
theorem mk_congr (h : ∀ z, κ.Mine σ z → g z = g' z) (x sent P i c o d left) :
    κ.mk' g x sent σ P i c o d left = κ.mk' g' x sent σ P i c o d left := by
  rw [mk', mk', ← seeds_congr ok (fun z n => h z (.inl (node_tree n))),
    (look_congr (fun z n => h z (.inr (.inr n))) (fun _ _ _ => h _ (.inl rfl)) fun _ => h _ (.inr (.inl rfl))).1]
omit ok [Fintype (Pt R X)] in
theorem mk_I (x sent P i c o d left) : κ.I σ (κ.mk' g x sent σ P i c o d left).v.h :=
  (look_congr (g' := g) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl).2
omit ok [Fintype (Pt R X)] in
theorem writes_ne (af : κ.H.After κ.F κ.A ε) {m : κ.Kept} {w z} (e : writes m w z ≠ none) :
    (∃ i, z = .grind (κ.d m.v.h) i ∨ z = .delta (κ.d m.v.h) i) ∨ z.isTree m.σ ∨ z.isLabel m.σ := by
  by_cases a : planOv (κ.d m.v.h) m.plan z = none
  · refine .inr ?_
    cases b : κ.tells.guess m z with
    | none => simp [writes, Ov.or, a, told, b] at e
    | some δ => exact guess_salt af b
  · exact .inl (planOv_ne a)
/-- After the proof is shown, the planted table and the simulator's answers differ at hidden nodes and leaves alone. -/
theorem after_share (af : κ.H.After κ.F κ.A ε) {m : κ.Kept} {w y} (hy : y ∈ (κ.H.shown m.c).support)
    (ho : m.o = κ.H.opens (w ∘ .inl) m.c y) (sh : κ.H.short m.c) (z) :
    mean κ.H.rest (fun u => ind (Late.fill (planOv (κ.d m.v.h) m.plan) (Late.fill (κ.H.hid m.σ m.c y u (m.unseen w).1)
      (Late.fill (lack m w) g)) z ≠ (writes m w z).getD (g z))) ≤ .ofReal ε := by
  by_cases a : z.isTree m.σ
  · have n1 : ¬ z.isLast := by cases z <;> first | exact id | exact a.elim
    have n2 : ∀ σ, ¬ z.isLabel σ := fun _ => by cases z <;> first | exact id | exact a.elim
    refine le_of_eq_of_le (congrArg _ (funext fun u => ?_)) (af.after m w y hy ho sh g z)
    rw [fill_none (plan_none n1), Late.fill, fill_none (lack_none (n2 _)), writes, Ov.or, plan_none n1, told_other _ _ n2]; rfl
  · refine le_of_eq_of_le ((mean_ind_eq_zero ..).2 fun u _ n => n ?_) zero_le
    rw [Late.fill, fill_none (hid_none ok a), writes, Ov.or]
    cases planOv (κ.d m.v.h) m.plan z with
    | some v => rfl
    | none =>
      cases z with
      | label => rw [told_label]; rfl
      | _ => rw [told_other _ _ fun _ => id, told, af.own _ _ a]; rfl
end Kit
end Vrf.Vole
