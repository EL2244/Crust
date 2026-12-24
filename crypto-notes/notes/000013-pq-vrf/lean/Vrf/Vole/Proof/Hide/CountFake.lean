import Vrf.Vole.Proof.Hide.CountBase
import Vrf.Vole.Proof.Hide.Events
import Vrf.Vole.Proof.Hide.Only
import Vrf.Vole.Proof.ExplainParts
/-! # One simulated proof, and the events Stuck and Collide -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Fintype Gadget Shape
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} (A : Setup R X ζ)

/-- The simulator after its salt. -/
def late (s : A.St) (sent : X.Sent) (σ : X.Salt) : Run X R (Option (A.O.Made A.F)) := do
  let plan ← sample A.F.plan
  let some (i, c) := A.F.found plan | pure none
  let o ← sample (A.F.opening c); let d ← sample (unif S.Draws)
  let some r ← A.O.T.regrow σ c o | pure none
  let v ← A.O.look (A.U.st s, A.a s) σ c r d
  pure (some ⟨σ, A.O.shown d v sent i o, ← A.F.note σ (A.O.shown d v sent i o), v.h, plan⟩)
def fresh (s : A.St) : Run X R (Option (A.O.Made A.F)) := do
  let sent ← A.O.nonce; A.late s sent (← A.O.salt (A.U.st s) sent)
/-- The simulator's step on its list. -/
def sim (s : A.St) (l : A.Sim) : Run X R (Option (Proof A.O) × A.Sim) := A.Γ.simulate s l
variable {A}
theorem fake_same (s : A.St) : (A.O.fake A.F (A.U.st s, A.a s)).Same (A.fresh s) := by
  refine ((Ops.parts A.O).2 A.F _).trans (.right _ fun sent => .right _ fun σ => .right _ fun plan => ?_)
  rcases A.F.found plan with _ | ⟨i, c⟩
  · rfl
  refine .right _ fun o => .right _ fun d => .right _ fun y => ?_
  rcases y with _ | y <;> rfl
/-- A request is answered from the list, or by a new proof. -/
theorem simulate_same (hU : A.U.Direct A.x A.a) (s : A.St) (l : A.Sim) :
    (∃ y ∈ l, (A.co.once ∧ A.U.st y.1 = A.U.st s) ∧ A.sim s l = pure (y.2.map (·.π), l)) ∨
    (∀ y ∈ l, ¬ (A.co.once ∧ A.U.st y.1 = A.U.st s)) ∧
      (A.sim s l).Same ((fun m => (m.map (·.π), (s, m) :: l)) <$> A.fresh s) := by
  unfold sim Setup.Γ Ops.system
  dsimp only
  split
  · next y e => exact .inl ⟨y, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, rfl⟩
  · next e =>
    refine .inr ⟨fun y hy => by simpa using List.find?_eq_none.1 e y hy, ?_⟩
    rw [hU.fake]
    exact Prog.Same.trans (Prog.Same.sample_pure _ _) ((fake_same s).left _)
theorem simulate_leaves (s : A.St) (l : A.Sim) : Leaves (fun r => r.2 = l ∨ ∃ m, r.2 = (s, m) :: l) (A.sim s l) := by
  unfold sim Setup.Γ Ops.system
  dsimp only
  split
  · exact .inl rfl
  · exact fun _ => Hop.leaves_map _ fun m => Or.inr ⟨m, rfl⟩
/-- The step of a potential that reads the simulator's list and the table. -/
theorem step_le (hU : A.U.Direct A.x A.a) {s : A.St} {l : A.Sim} {T} (L) {φ : A.Sim → Tab (Pt.Ans (R := R) (X := X)) → ℝ≥0∞} {c : ℝ≥0∞}
    (h0 : A.co.once → φ l T ≤ c) (h1 : mean (lawWith (ro Pt.law) (A.fresh s) T) (fun r => φ ((s, r.1) :: l) r.2) ≤ c) :
    mean (lawWith (ro Pt.law) (Nizk.record (A.sim s l) L) T) (fun r => φ r.1.1.2 r.2) ≤ c := by
  refine (Nizk.mean_record Pt.law (A.sim s l) L T fun r => φ r.1.2 r.2).trans_le ?_
  rcases simulate_same hU s l with ⟨y, -, o, e⟩ | ⟨-, e⟩
  · rw [e]; exact (mean_pure ..).trans_le (h0 o.1)
  · rw [e, mean_lawWith_map]; exact h1
theorem only_nonce {D : Pt R X → Prop} : Only D A.O.nonce := by
  unfold Setup.O hashed; dsimp only; split <;> first | trivial | exact fun _ => trivial
theorem only_salt {D : Pt R X → Prop} (h : ∀ s r, D (.salt s r)) (s r) : Only D (A.O.salt s r) := by
  unfold Setup.O hashed; dsimp only; split <;> first | trivial | exact only_call (h ..)
theorem nonce_fresh (h : A.co = .fresh) : A.O.nonce = (sample (unif X.Sent) : Run X R X.Sent) := by
  unfold Setup.O hashed; dsimp only; split <;> first | rfl | simp_all
theorem found_short {p i c} (e : A.F.found p = some (i, c)) : A.short c := by
  rw [found_eq] at e
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  have := List.find?_some hj
  exact (of_decide_eq_true this).2.2

theorem late_none (s sent σ T) : mean (lawWith (ro Pt.law) (A.late s sent σ) T) (fun r => ind (r.1 = none)) ≤ .ofReal A.F.stuck := by
  rw [Faker.stuck, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _), late, mean_lawWith_sample_seq]
  refine mean_mono _ fun p _ => ?_
  rcases e : A.F.found p with _ | ⟨i, c⟩
  · exact (mean_ind_le_one ..).trans (ind_pos rfl).ge
  simp only [mean_lawWith_sample_seq]
  refine mean_le _ fun o ho => mean_le _ fun d _ => mean_le _ fun r hr => ind_mono fun n => ?_
  refine absurd n (lawWith_leaves (P := (· ≠ none)) (Hop.leaves_bind (A.Y.regrows σ c (found_short e) o ho) fun y hy => ?_) _ r hr)
  rcases y with _ | y
  · cases hy
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => nofun
variable (A)
theorem stuck_rare : A.Stuck := fun hU G α RG E B q n hB => by
  refine (A.Γ.potential Pt.law 0 q (Inv := fun _ _ _ => True) (f := fun L t => ind (stuck (L, t)))
    (Ψ := fun _ n _ t _ => ind (∃ y ∈ (show A.Sim from t.sim), y.2 = none) + n * .ofReal A.F.stuck)
    (fun q n L t T z _ _ => mean_le _ fun r hr => by rw [(A.Γ.mem_query _ hr).1]) (fun q n L t T s w _ _ _ => ?_)
    (fun _ _ _ _ _ _ _ => Hop.leaves_true _) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => by gcongr; omega)
    (fun _ _ _ _ _ _ _ => le_self_add) E B hB (by simp) trivial).trans ?_
  · refine step_le hU (s := s) (l := t.sim) _ (c := ind (∃ y ∈ (show A.Sim from t.sim), y.2 = none) + (n + 1 : ℕ) * .ofReal A.F.stuck) (φ := fun l _ => ind (∃ y ∈ l, y.2 = none) + n * .ofReal A.F.stuck) (fun _ => by gcongr; omega) ?_
    rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
    gcongr
    refine (mean_mono _ fun r _ => (ind_mono fun h => ?_).trans (ind_or_le (∃ y ∈ (show A.Sim from t.sim), y.2 = none) (r.1 = none))).trans ?_
    · obtain ⟨y, hy, e⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [.inr e, .inl ⟨y, hy, e⟩]
    rw [mean_add, mean_const]
    gcongr
    simp only [fresh, mean_lawWith_seq]
    exact mean_le _ fun _ _ => mean_le _ fun _ _ => late_none ..
  · rw [ind_neg (fun ⟨_, h, _⟩ => nomatch h), zero_add]

theorem collide_rare : A.Collide := fun ns hs G α RG E B q n hB => by
  let f : (z : Pt R X) → z.Ans → X.Salt ⊕ Pt R X := fun | .salt .., v => .inl v | z, _ => .inr z
  have hf (x z : Pt R X) (w : z.Ans) (ne : x ≠ z) : mean (Pt.law x) (fun v => ind (f x v = f z w)) ≤ (card X.Salt : ℝ≥0∞)⁻¹ := by
    by_cases h : ∃ s a, x = .salt s a
    · obtain ⟨s, a, rfl⟩ := h
      rcases f z w with y | y
      · simp only [f, Sum.inl.injEq]; exact (mean_ind_eq ..).trans_le (unif_apply _).le
      · exact mean_le _ fun _ _ => by simp [f]
    · have e (v) : f x v = .inr x := by cases x <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h
      refine mean_le _ fun v _ => (ind_neg ?_).trans_le zero_le
      rw [e]; cases z <;> first | (simp [f]; done) | simpa [f] using ne
  let C := fun T : Tab (Pt.Ans (R := R) (X := X)) => ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ f z v = f z' v'
  let N := q + n * ns
  have one {β : Type} (p : Run X R β) (k : ℕ) (hp : Law.Calls (fun _ => true) p k) (L T) (m : Nizk.Mirror L T) (l : L.length + k ≤ N) :
      mean (lawWith (ro Pt.law) p T) (fun r => ind (C r.2)) ≤ ind (C T) + k * (N * (card X.Salt : ℝ≥0∞)⁻¹) := by
    refine (ro_birthday Pt.law f hf p hp T m.size).trans ?_
    gcongr; exact_mod_cast l
  refine (A.Γ.potential Pt.law ns N (Inv := fun _ _ _ => True) (f := fun L t => ind (collide (L, t)))
    (Ψ := fun q n _ _ T => ind (C T) + (q + n * ns : ℕ) * (N * (card X.Salt : ℝ≥0∞)⁻¹))
    (fun q n L t T z h _ => ?_) (fun q n L t T s w h _ _ => ?_)
    (fun _ _ _ _ _ _ _ => Hop.leaves_true _) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => by gcongr; omega)
    (fun _ _ _ t _ h _ => le_trans (ind_mono fun ⟨_, s, a, s', a', σ, ne, e, e'⟩ =>
      ⟨.salt s a, .salt s' a', σ, σ, by simpa using ne, h.1.1 _ e, h.1.1 _ e', rfl⟩) le_self_add) E B hB le_rfl trivial).trans ?_
  · have c : Law.Calls (fun _ => true) (A.Γ.query true z t) 1 := by
      unfold Nizk.System.query; split
      · trivial
      · exact ⟨le_rfl, fun _ => trivial⟩
    rw [mean_add_const, show q + 1 + n * ns = 1 + (q + n * ns) by omega, Nat.cast_add 1, add_mul, ← add_assoc]
    gcongr
    exact one _ 1 c _ _ h.1 (by have := h.2 hs; omega)
  · rw [mean_add_const, show q + (n + 1) * ns = ns + (q + n * ns) by ring, Nat.cast_add ns, add_mul, ← add_assoc]
    gcongr
    exact one _ ns (Nizk.calls_record (hs s _) _) _ _ h.1 (by have := h.2 hs; rw [Nat.add_mul] at this; omega)
  · rw [ind_neg (by simp [C]), zero_add, ← mul_assoc]; simp [N, div_eq_mul_inv, sq]
end Vrf.Vole.Setup
