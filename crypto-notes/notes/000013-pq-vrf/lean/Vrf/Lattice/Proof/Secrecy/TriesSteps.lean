import Vrf.Lattice.Proof.Secrecy.TriesHost
/-! # What each call does to the key, the noted requests and the count of attempts -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Count
open Classical Common Vrf.Core Vrf.Lattice.Streams Qrom
open scoped ENNReal
variable {P : Params} (r : ℝ) (g : Qrom.Table (Both P))

/-- Under the answer σ of H(0, ·), some admissible claim has a rate below r. -/
def Poor (k : Key P) (σ : P.Stream) : Prop := ∃ c, ClaimOk P c ∧ rate k.1.K k.1.K7 (inputVec P σ) c < r
def Bad (j : ℕ) (u : St P) : Prop := ∃ e ∈ u.1.2.take j, Poor r u.1.1 (g (.inl (zero u.1.1 e.1.1)))
abbrev message (x : Bytes ⊕ Ask) : Bool := !x.isLeft
variable {g}
theorem mem_still {α β : Type} {p : Prog _ (Both P) α} {u : β} {y : α × β} (h : y ∈ (fixed g ((·, u) <$> p)).support) : y.2 = u := by
  rw [fixed_fmap] at h; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
theorem mem_fresh {u : St P} {x rnd b y} (h : y ∈ (fixed g (fresh u x rnd b)).support) :
    y.2.1 = (u.1.1, ((x, rnd), y.1) :: u.1.2) := by
  unfold fresh at h; split at h
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; rfl
  · rw [fixed_fmap] at h; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
/-- A call keeps the state, or it is a request that is not noted yet. -/
theorem joint_cases (x : Bytes ⊕ Ask) (u : St P) : (∃ f, joint x u = (·, u) <$> f) ∨ ∃ i z rnd, x = .inr (.act (.prove i z rnd)) ∧
    joint (.inr (.act (.prove i z rnd))) u = ask (zero u.1.1 z) >>= fun σ => fresh u z rnd (inputVec P σ) := by
  rcases x with p | e | (⟨i, z, rnd⟩ | i) | e
  · exact .inl ⟨_, joint_hash p u⟩
  · exact .inl ⟨_, joint_output e u⟩
  · exact (joint_prove i z rnd u).imp (fun ⟨a, h⟩ => ⟨pure a, h⟩) fun h => ⟨i, z, rnd, rfl, h⟩
  · exact .inl ⟨pure none, rfl⟩
  · exact e.elim
theorem shape (x : Bytes ⊕ Ask) (u : St P) : ∀ y ∈ (fixed g (joint x u)).support,
    y.2 = u ∨ (message x ∧ ∃ e, y.2.1 = (u.1.1, e :: u.1.2)) := fun y hy => by
  rcases joint_cases x u with ⟨f, e⟩ | ⟨i, z, rnd, rfl, e⟩ <;> rw [e] at hy
  exacts [.inl (mem_still hy), .inr ⟨rfl, _, mem_fresh hy⟩]
theorem bad_mono (j j' : ℕ) (u : St P) (l : j ≤ j') : Bad r g j u → Bad r g j' u :=
  fun ⟨e, he, b⟩ => ⟨e, (List.take_sublist_take_left l).subset he, b⟩
theorem bad_keeps (x : Bytes ⊕ Ask) (u : St P) (j : ℕ) (b : Bad r g j u) :
    ∀ y ∈ (fixed g (joint x u)).support, Bad r g (j + (message x).toNat) y.2 := fun y hy => by
  rcases shape x u y hy with e | ⟨m, e', e⟩
  · exact e ▸ bad_mono r _ _ _ (by omega) b
  · obtain ⟨a, ha, b⟩ := b
    unfold Bad; rw [e, m]
    exact ⟨a, List.mem_cons_of_mem _ ha, b⟩
theorem key_stays (k : Key P) {α : Type} (p : Prog _ (Reply P) α) (u : St P) (h : u.1.1 = k) {N : ℕ} (c : Law.Calls message p N) :
    ∀ y ∈ (fixed g (p.serve joint u)).support, y.2.1.1 = k :=
  stays (bad := fun _ u => u.1.1 = k) (fun _ _ _ _ => id) (fun x u _ b y hy => by
    rcases shape x u y hy with e | ⟨-, _, e⟩ <;> rw [e] <;> exact b) p N u 0 c h
theorem step (fits : Claims.Fits P) (hr : 0 < r) (x : Bytes ⊕ Ask) (u : St P) :
    let M := mean (fixed g (joint x u)) fun y => (y.2.2.2 : ℝ≥0∞)
    M ≤ u.2.2 + (message x).toNat * .ofReal (1 / r) ∨
      (message x ∧ M ≤ u.2.2 + 4096 ∧ ∀ y ∈ (fixed g (joint x u)).support, Bad r g 1 y.2) := by
  intro M
  rcases joint_cases x u with ⟨f, e⟩ | ⟨i, z, rnd, rfl, e⟩
  · exact .inl (mean_le _ fun y hy => by rw [e] at hy; rw [mem_still hy]; exact le_self_add)
  let σ := g (.inl (zero u.1.1 z))
  have e' : fixed g (joint (.inr (.act (.prove i z rnd))) u) = fixed g (fresh u z rnd (inputVec P σ)) := by rw [e]; rfl
  have key : M ≤ u.2.2 + 4096 ∧ (¬ Poor r u.1.1 σ → M ≤ u.2.2 + .ofReal (1 / r)) := by
    simp only [M, e', fresh]
    split
    · exact ⟨(mean_pure _ _).le.trans le_self_add, fun _ => (mean_pure _ _).le.trans le_self_add⟩
    · rename_i c hc
      have U := until_mean g (request u.1.1 z (inputVec P σ) c) rnd (R := .ofReal (1 / r)) (List.range 4096) u.2
      rw [fixed_fmap, mean_map]
      refine ⟨by simpa using U.1, fun b => U.2 ?_⟩
      have hQ : (0 : ℤ) < P.Q := by unfold Params.Q; positivity
      have ok := (Claims.digits_centres P fits _ (fun i => ⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩) c hc).1
      have : r ≤ rate u.1.1.1.K u.1.1.1.K7 (inputVec P σ) c := not_lt.1 fun l => b ⟨c, ok, l⟩
      rw [verdicts _ fun v => ind v.body.isSome, mean_ind]
      calc (1 : ℝ≥0∞) = .ofReal r * .ofReal (1 / r) := by rw [← ENNReal.ofReal_mul hr.le, mul_one_div_cancel hr.ne', ENNReal.ofReal_one]
        _ ≤ _ := by gcongr; exact ENNReal.ofReal_le_of_le_toReal this
  by_cases b : Poor r u.1.1 σ
  · refine .inr ⟨rfl, key.1, fun y hy => ?_⟩
    unfold Bad; rw [mem_fresh (e' ▸ hy)]
    exact ⟨_, List.mem_cons_self, b⟩
  · exact .inl (by simpa using key.2 b)

/-! ## Calls of H(0, ·) -/
def zeros : Bytes ⊕ Bytes → Bool | .inl p => kind P p = .hash 0 | .inr _ => false
theorem joint_calls (x : Bytes ⊕ Ask) (u : St P) (h : ¬ x.isLeft) : Law.Calls (zeros (P := P)) (joint x u) 1 := by
  rcases x with p | e | (⟨i, z, rnd⟩ | i) | e
  · exact (h rfl).elim
  · rw [joint_output]
    exact (Prog.Calls.map (Prog.Calls.bind (b := 0) (.call_one _) fun _ => .map (.call_zero (by simp [zeros, kind_hash]) _))).law
  · rcases joint_prove i z rnd u with ⟨a, e⟩ | e <;> rw [e]
    · trivial
    · refine (Prog.Calls.bind (b := 0) (.call_one _) fun σ => ?_).law
      unfold fresh; generalize List.range 4096 = l; split
      · trivial
      · exact Prog.Calls.map (until_calls _ _ _ _)
  · trivial
  · exact e.elim
theorem look_reads (l : List (Bytes × P.Stream)) (p : Bytes) : Reads all (zeros (P := P)) (look l p) 1 := by
  unfold look; split
  · cases l.find? (·.1 = p)
    exacts [⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩
end Vrf.Lattice.Secrecy.Count
