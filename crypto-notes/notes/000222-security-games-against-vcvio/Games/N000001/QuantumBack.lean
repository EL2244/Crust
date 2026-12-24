import Games.N000001.Quantum
import Games.Layer.Table
/-! Each quantum adversary of note 000001 whose layers read a finite set of points, one call a slot, is a quantum program of note 000005
with the same law and counts. -/
open Sylvanite Sylvanite.Quantum Matrix Classical
namespace Games.N000001
variable {Y α σ : Type} {RY : Y → Type} {S : _root_.Quantum.Regs} (D : Finset Y) (ψ₀ : Ket S.Basis)

noncomputable abbrev reg : Reg Y := { W := S.Basis, D := D, init := ψ₀ }

/-- The point of `D` that a routine reads, and its result on the answers `H`. -/
noncomputable def point : Common.Prog Y RY S.V → Option Y
  | .ask y _ => if y ∈ D then some y else none
  | _ => none
noncomputable def value (H : ∀ y, RY y) : Common.Prog Y RY S.V → S.V
  | .ret v => v
  | .ask y k => if y ∈ D then (match k (H y) with | .ret v => v | _ => 0) else 0
  | _ => 0

/-- Adds `v x` to the answer of slot `i`. -/
noncomputable def add (i : Fin S.K) (v : S.X → S.V) : Equiv.Perm S.Basis where
  toFun z := (z.1, Function.update z.2.1 i (z.2.1 i + v (z.1 i)), z.2.2)
  invFun z := (z.1, Function.update z.2.1 i (z.2.1 i - v (z.1 i)), z.2.2)
  left_inv z := by simp
  right_inv z := by simp

noncomputable def slot (f : S.X → Common.Prog Y RY S.V) (i : Fin S.K) : Query RY (reg D ψ₀) where
  at' z := point D (f (z.1 i))
  σ H := add i fun x => value D H (f x)
  dom z y h := by
    cases e : f (z.1 i) <;> simp only [e, point] at h <;> try cases h
    split_ifs at h with m; cases h; exact m
  reads H H' z h := by
    have : value D H (f (z.1 i)) = value D H' (f (z.1 i)) := by
      cases e : f (z.1 i) with
      | ask y k => by_cases m : y ∈ D <;> simp only [value, m, if_false]; rw [h y (by simp [e, point, m])]
      | _ => rfl
    simp only [add, Equiv.coe_fn_mk, this]
  keeps _ _ := rfl

/-- Draws of chance 0 are sent to a possible branch. -/
noncomputable def program : _root_.Quantum.Tree S Y RY α → Quantum.Prog RY (reg D ψ₀) Y RY α
  | .ret a => .pure a
  | .draw p k => .sample p fun b => program (k (if p b = 0 then p.support_nonempty.some else b))
  | .ask y k => .query (.inr y) fun r => program (k r)
  | .act m op k => if h : ∑ i, (op i)ᴴ * op i = 1 then .query (.inl (.act ⟨m + 1, op, h⟩)) fun o => program (k o) else program (k 0)
  | .layer l f k => l.toList.foldr (fun i c => .query (.inl (.query (slot D ψ₀ f i))) fun _ => c) (program k)

/-- One call at a point of `D`, or none. -/
def Within (o : Y → Bool) (p : Common.Prog Y RY S.V) : Prop := Common.Law.Plain o p 1 ∧ ∀ y k, p = .ask y k → y ∈ D

variable [∀ y, Nonempty (RY y)] {D ψ₀} {o : Y → Bool}

theorem program_eq {h : ∀ y, σ → PMF (RY y × σ)} {H : σ → ∀ y, RY y} (still : ∀ s, ∀ y ∈ D, h y s = PMF.pure (H s y, s))
    (T : _root_.Quantum.Tree S Y RY α) {q d n} (caps : T.Caps o (Within D o) q d n) (ψ : Ket S.Basis) (a : ℂ) (ha : a ≠ 0) (s) :
    (up (T.shadow (a • ψ.1))).run h s = (((program D ψ₀ T).sim (step Comp.ask) ψ).run h s).map fun o => (o.1.1, o.2) := by
  induction T generalizing q d n ψ a s with
  | ret x => simp [program, _root_.Quantum.Tree.shadow, up, Comp.sim, Comp.run, PMF.pure_map]
  | draw p k ih =>
    simp only [program, _root_.Quantum.Tree.shadow, up, Comp.sim, Comp.run, PMF.map_bind]
    ext z; simp only [PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases e : p b = 0
    · simp [e]
    · rw [if_neg e, ih b (caps b e) ψ a ha]
  | ask y k ih => simp [program, _root_.Quantum.Tree.shadow, up, Comp.sim, step, Comp.ask, Functor.map, Comp.bind, Comp.run, PMF.map_bind,
      fun r => ih r (caps.2 r) ψ a ha]
  | act m op k ih =>
    have scaled (φ : S.Basis → ℂ) : ∑ w, ‖(a • φ) w‖ ^ 2 = ‖a‖ ^ 2 * ∑ w, ‖φ w‖ ^ 2 := by simp [mul_pow, Finset.mul_sum]
    have w (i) : _root_.Quantum.mass (op i *ᵥ a • ψ.1) / _root_.Quantum.mass (a • ψ.1) = ∑ w, ‖(op i *ᵥ ψ.1) w‖ ^ 2 := by
      rw [_root_.Quantum.mass, _root_.Quantum.mass, mulVec_smul, scaled, scaled, ψ.2, mul_one, mul_div_cancel_left₀ _ (by simpa)]
    have one : ∑ o, ENNReal.ofReal (∑ w, ‖(op o *ᵥ ψ.1) w‖ ^ 2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, (Instr.mk _ op caps.1).sum_sq, ψ.2, ENNReal.ofReal_one]
    simp only [program, dif_pos caps.1, _root_.Quantum.Tree.shadow, up, Comp.sim, step, Comp.coin, Comp.bind, Comp.run, PMF.map_bind,
      _root_.Quantum.born, w, dif_pos one, Instr.born, PMF.bind_map]
    ext z
    simp only [PMF.bind_apply, tsum_fintype, PMF.ofFintype_apply, Function.comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : ∑ w, ‖(op i *ᵥ ψ.1) w‖ ^ 2 = 0
    · simp [e]
    · have pos : ((√(∑ w, ‖(op i *ᵥ ψ.1) w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
        rwa [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
      rw [← ih _ (caps.2 i) _ (a * (√(∑ w, ‖(op i *ᵥ ψ.1) w‖ ^ 2) : ℝ)) (mul_ne_zero ha pos), mulVec_smul, Quantum.normalize]
      erw [dif_neg e]
      congr 5; funext w
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  | layer l f k ih =>
    have val (x) : (up (f x)).run h s = PMF.pure (value D (H s) (f x), s) := by
      obtain ⟨p, m⟩ := caps.1 x
      cases e : f x with
      | ret => rfl
      | draw => rw [e] at p; exact p.elim
      | ask y k =>
        rw [e] at p
        have := p.2.2 (H s y)
        simp only [up, Comp.run, still s y (m _ _ e), PMF.pure_bind, value, if_pos (m _ _ e)]
        cases e : k (H s y) <;> rw [e] at this
        exacts [rfl, this.elim, absurd this.2.1 (lt_irrefl _)]
    obtain ⟨G, e, hG⟩ := run_readAll (M := reg D ψ₀) (hash := Common.call) (h := h) (H := H) (fun s y m => by simp [up_call, Comp.run, still s y m]) D.toList
      (fun _ => Finset.mem_toList.1) s
    have all (c : Quantum.Prog RY (reg D ψ₀) Y RY α) (L : List (Fin S.K)) (nd : L.Nodup) (ψ : Ket S.Basis) : ∃ φ : Ket S.Basis,
        φ.1 = _root_.Quantum.shift L.toFinset (fun x => value D (H s) (f x)) ψ.1 ∧
        ((L.foldr (fun i c => Comp.query (.inl (.query (slot D ψ₀ f i))) fun _ => c) c).sim (step Comp.ask) ψ).run h s =
          (c.sim (step Comp.ask) φ).run h s := by
      induction L generalizing ψ with
      | nil => exact ⟨ψ, by ext z; simp [_root_.Quantum.shift], rfl⟩
      | cons i L ih =>
        obtain ⟨hi, nd⟩ := List.nodup_cons.1 nd
        have σG : (slot D ψ₀ f i).σ G = (slot D ψ₀ f i).σ (H s) := Equiv.ext fun w => (slot D ψ₀ f i).reads _ _ _ fun x hx =>
          hG x (Finset.mem_toList.2 ((slot D ψ₀ f i).dom _ _ hx))
        obtain ⟨φ, e₁, e₂⟩ := ih nd (ψ.perm ((slot D ψ₀ f i).σ (H s)))
        refine ⟨φ, e₁.trans (funext fun z => congrArg ψ.1 (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl))), ?_⟩
        · by_cases c : j = i
          · subst c; simp [slot, add, hi]
          · simp [slot, add, c]
        · simp only [List.foldr_cons, Comp.sim, step, Functor.map, run_bind, Function.comp]
          erw [e]; simp only [PMF.pure_bind, Comp.run, σG, e₂]
    obtain ⟨φ, e₁, e₂⟩ := all (program D ψ₀ k) l.toList l.nodup_toList ψ
    rw [program, e₂, ← ih caps.2.2.2 φ a ha, e₁, _root_.Quantum.Tree.shadow, up_bind, run_bind, _root_.Quantum.every, up_map, run_bind,
      run_each _ _ _ fun n => val _]
    simp only [PMF.pure_bind, Comp.run, Equiv.symm_apply_apply, Finset.toList_toFinset]
    rfl

/-- The same law, under each host that answers the points of `D` from its state, with no draw and no change of state. -/
theorem program_law {I : Type} (A : _root_.Quantum.Attacker I Y RY α) (D : Finset Y) {q d n} (hA : A.Meets o (Within D o) q d n) (i)
    (h : ∀ y, σ → PMF (RY y × σ)) (H : σ → ∀ y, RY y) (still : ∀ s, ∀ y ∈ D, h y s = PMF.pure (H s y, s)) (s) :
    Common.lawWith h (A.shadow i) s = (den Comp.ask (program D ⟨A.start, hA.1⟩ (A.tree i))).run h s := by
  have := program_eq (ψ₀ := ⟨A.start, hA.1⟩) still (A.tree i) (hA.2 i) ⟨A.start, hA.1⟩ 1 one_ne_zero s
  rw [one_smul] at this
  rw [lawWith_eq]; refine this.trans ?_
  simp [den, Functor.map, run_bind, Comp.run, ← PMF.bind_pure_comp, Function.comp_def]

omit [∀ y, Nonempty (RY y)] in
/-- The same counts of queries in superposition and of classical calls. -/
theorem program_cost (T : _root_.Quantum.Tree S Y RY α) {ok q d n} (caps : T.Caps o ok q d n) :
    (program D ψ₀ T).Cost (weight 1 fun _ => 0) q ∧ (program D ψ₀ T).Cost (weight 0 fun y => (o y).toNat) n := by
  induction T generalizing q d n with
  | ret => exact ⟨.pure _ _, .pure _ _⟩
  | draw p k ih =>
    have := fun b => ih _ (caps (if p b = 0 then p.support_nonempty.some else b) (by split_ifs with e; exacts [p.support_nonempty.some_mem, e]))
    exact ⟨.sample _ _ _ fun b => (this b).1, .sample _ _ _ fun b => (this b).2⟩
  | ask y k ih => exact ⟨cost_query.2 ⟨q.zero_le, fun r => (ih r (caps.2 r)).1⟩, cost_query.2 ⟨caps.1, fun r => (ih r (caps.2 r)).2⟩⟩
  | act m op k ih =>
    rw [program, dif_pos caps.1]
    exact ⟨cost_query.2 ⟨q.zero_le, fun r => (ih r (caps.2 r)).1⟩, cost_query.2 ⟨n.zero_le, fun r => (ih r (caps.2 r)).2⟩⟩
  | layer l f k ih =>
    have all (a w m) (L : List (Fin S.K)) (h : (program D ψ₀ k).Cost (weight a w) m) :
        (L.foldr (fun i c => Comp.query (.inl (.query (slot D ψ₀ f i))) fun _ => c) (program D ψ₀ k)).Cost (weight a w) (L.length * a + m) := by
      induction L with
      | nil => simpa using h
      | cons i L ih => rw [List.length_cons, Nat.succ_mul, Nat.add_right_comm, Nat.add_comm]; exact .query _ _ _ fun _ => ih
    have h₁ := all 1 _ _ l.toList (ih caps.2.2.2).1
    have h₂ := all 0 _ _ l.toList (ih caps.2.2.2).2
    rw [Finset.length_toList, mul_one, Nat.add_sub_cancel' caps.2.1] at h₁
    rw [mul_zero, zero_add] at h₂
    exact ⟨h₁, h₂⟩

/-- Under a random oracle on a finite domain the laws agree in both directions. -/
theorem rom_laws {I : Type} [Fintype Y] [∀ y, Fintype (RY y)] (ν : ∀ y, PMF (RY y)) (i : I) :
    (∀ (M : Reg Y) (c : I → Quantum.Prog RY M Y RY α), rom ν (up ((attacker Common.call c).shadow i)) = rom ν (den Comp.ask (c i))) ∧
    ∀ (A : _root_.Quantum.Attacker I Y RY α) q d n (hA : A.Meets o (Within Finset.univ o) q d n),
      rom ν (up (A.shadow i)) = rom ν (den Comp.ask (program Finset.univ ⟨A.start, hA.1⟩ (A.tree i))) := by
  refine ⟨fun M c => ?_, fun A q d n hA => ?_⟩ <;> rw [rom_eq_table, rom_eq_table] <;> refine congrArg _ (funext fun H => ?_) <;>
    rw [eval_eq_run, eval_eq_run, ← lawWith_eq]
  · rw [attacker_law Common.call c i _ (fun _ => H) fun _ _ _ => by simp [up_call, Comp.run]]; rfl
  · rw [program_law A _ hA i _ (fun _ => H) fun _ _ _ => rfl]

end Games.N000001
