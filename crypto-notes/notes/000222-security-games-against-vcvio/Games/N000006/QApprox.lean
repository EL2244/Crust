import Sylvanite.Spec.Quantum
import Games.N000006.QForm
/-! Note 000006: a complex-amplitude quantum program (in note 000005's model) as a rational-amplitude program. -/
open Sylvanite Sylvanite.Quantum Faest Finset Matrix
namespace Games.N000006
variable {m d : ℕ} {α β σ : Type}

theorem nrm_app_le (E : Fin d → Fin d → ℝ) {η : ℝ} (h : ∀ i j, |E i j| ≤ η) (v : Vec d) : nrm (app E v) ≤ (d * η) ^ 2 * nrm v := by
  have row (i) : app E v i * app E v i ≤ d * η ^ 2 * nrm v := by
    rw [← sq, app]
    refine (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul ?_ (by simp [nrm, sq]) (by positivity) (by positivity))
    exact (sum_le_card_nsmul _ _ _ fun j _ => sq_le_sq' (abs_le.1 (h i j)).1 (abs_le.1 (h i j)).2).trans_eq (by simp)
  exact (sum_le_card_nsmul _ _ _ fun i _ => row i).trans_eq (by simp; ring)

/-- A real contraction is close to a rational one. -/
theorem exists_gate (U : Fin d → Fin d → ℝ) (hU : ∀ v, nrm (app U v) ≤ nrm v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Fin d → Fin d → ℚ, (∀ ψ, qnorm (applyGate G ψ) ≤ qnorm ψ) ∧
      ∀ v, nrm (fun i => app (fun i w => G i w) v i - app U v i) ≤ δ ^ 2 * nrm v := by
  obtain ⟨s, s0, s1, sδ⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 2 * s ≤ δ := ⟨min (1 / 2) (δ / 2), by positivity,
    (min_le_left ..).trans_lt (by norm_num), by linarith [min_le_right (1 / 2) (δ / 2)]⟩
  choose G hG using fun i j => exists_rat_near ((1 - s) * U i j) (show 0 < s / (d + 1) by positivity)
  let E i j := (G i j : ℝ) - (1 - s) * U i j
  have hE (v) : nrm (app E v) ≤ s ^ 2 * nrm v := (nrm_app_le E (fun i j => by rw [abs_sub_comm]; exact (hG i j).le) v).trans <| by
    gcongr
    · exact nrm_nonneg v
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have split (v i) : app (fun i w => G i w) v i = (1 - s) * app U v i + app E v i := by
    simp only [app, E, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  refine ⟨G, fun ψ => ?_, fun v => ?_⟩
  · have : s * nrm (app (fun i w => G i w) (cast ψ)) ≤ s * (1 - s) * nrm (app U (cast ψ)) + nrm (app E (cast ψ)) := by
      simp only [nrm, mul_sum, ← sum_add_distrib, split]
      exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (sub_nonneg.2 s1.le) (sq_nonneg (s * app U (cast ψ) i - app E (cast ψ) i))]
    have h : nrm (app (fun i w => G i w) (cast ψ)) ≤ nrm (cast ψ) := le_of_mul_le_mul_left (this.trans (by
      nlinarith [hE (cast ψ), mul_le_mul_of_nonneg_left (hU (cast ψ)) (mul_nonneg s0.le (sub_nonneg.2 s1.le))])) s0
    rw [app_cast, nrm_cast, nrm_cast] at h; exact_mod_cast h
  · have : nrm (fun i => app (fun i w => G i w) v i - app U v i) ≤ 2 * s ^ 2 * nrm (app U v) + 2 * nrm (app E v) := by
      simp only [nrm, mul_sum, ← sum_add_distrib, split]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (s * app U v i + app E v i)]
    have h2 : (2 * s) ^ 2 * nrm v ≤ δ ^ 2 * nrm v := by gcongr; exact nrm_nonneg v
    nlinarith [hE v, mul_le_mul_of_nonneg_left (hU v) (sq_nonneg s)]

open Classical in
/-- A gate within `δ` of the real matrix `U`, if that is a contraction. -/
noncomputable def near {S : Faest.Sig} (δ : ℝ) (U : Fin d → Fin d → ℝ) (k : QProg S m d α) : QProg S m d α :=
  if h : (∀ v, nrm (app U v) ≤ nrm v) ∧ 0 < δ then .gate _ (exists_gate U h.1 h.2).choose_spec.1 k else k

variable (M : Reg Query) (N : ℕ)

/-- The basis: that of `M`, a bit for the real or imaginary part, and room for the outcome of an instrument. -/
abbrev Basis := (M.W × Bool) × Fin (N + 1)
abbrev dim := Fintype.card (Basis M N)
noncomputable abbrev idx : Basis M N ≃ Fin (dim M N) := Fintype.equivFin _

def part (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

variable {M}
/-- One complex vector for each outcome, as a real vector. -/
noncomputable def pack (φ : Fin (N + 1) → M.W → ℂ) : Vec (dim M N) := fun j => let b := (idx M N).symm j; part (φ b.2 b.1.1) b.1.2
noncomputable def emb (ψ : M.W → ℂ) : Vec (dim M N) := pack N fun a => if a = 0 then ψ else 0
noncomputable def unpack (v : Vec (dim M N)) (a : Fin (N + 1)) (w : M.W) : ℂ := ⟨v (idx M N ((w, false), a)), v (idx M N ((w, true), a))⟩

theorem nrm_pack (φ : Fin (N + 1) → M.W → ℂ) : nrm (pack N φ) = ∑ a, ∑ w, ‖φ a w‖ ^ 2 := by
  rw [nrm, ← (idx M N).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [pack, Fintype.sum_prod_type, part, Complex.sq_norm, Complex.normSq_apply, add_comm]
theorem pack_unpack (v : Vec (dim M N)) : pack N (unpack N v) = v := by
  funext j; obtain ⟨⟨⟨w, b⟩, a⟩, rfl⟩ := (idx M N).surjective j; cases b <;> simp [pack, unpack, part]
theorem nrm_emb (ψ : M.W → ℂ) : nrm (emb N ψ) = ∑ w, ‖ψ w‖ ^ 2 := by
  rw [emb, nrm_pack, sum_eq_single 0] <;> simp +contextual

/-- The Kraus operator for the outcome `a`. -/
noncomputable def kraus (I : Instr M.W) (a : Fin (N + 1)) : Matrix M.W M.W ℂ := if h : a.val < I.n then I.K ⟨a, h⟩ else 0

/-- All Kraus operators at once, each into its own room. -/
noncomputable def spread (I : Instr M.W) : Fin (dim M N) → Fin (dim M N) → ℝ := fun i j =>
  let b := (idx M N).symm i; let c := (idx M N).symm j
  if c.2 = 0 then part (kraus N I b.2 b.1.1 c.1.1 * if c.1.2 then Complex.I else 1) b.1.2 else 0

theorem app_spread (I : Instr M.W) (φ) : app (spread N I) (pack N φ) = pack N fun a => kraus N I a *ᵥ φ 0 := by
  funext i; obtain ⟨⟨⟨w, b⟩, a⟩, rfl⟩ := (idx M N).surjective i
  rw [app, ← (idx M N).sum_comp, Fintype.sum_prod_type]
  cases b <;> simp [spread, pack, part, Fintype.sum_prod_type, mulVec, dotProduct, Complex.re_sum, Complex.im_sum, ← sum_sub_distrib, ← sum_add_distrib]
  all_goals exact sum_congr rfl fun _ _ => by ring

theorem sum_rooms {n} (h : n ≤ N + 1) (f : Fin (N + 1) → ℝ) (h0 : ∀ a, ¬a.val < n → f a = 0) : ∑ a, f a = ∑ i : Fin n, f (i.castLE h) := by
  rw [← sum_subset (subset_univ (univ.map (Fin.castLEEmb h))), sum_map]; rfl
  exact fun a _ ha => h0 a fun lt => ha (mem_map.2 ⟨⟨a, lt⟩, mem_univ _, rfl⟩)

theorem spread_short (I : Instr M.W) (h : I.n ≤ N + 1) (v) : nrm (app (spread N I) v) ≤ nrm v := by
  rw [← pack_unpack N v, app_spread, nrm_pack, nrm_pack, sum_rooms N h _ fun a ha => by simp [kraus, ha]]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun a => ∑ w, ‖unpack N v a w‖ ^ 2) (fun _ _ => by positivity) (mem_univ 0))
  simpa [kraus] using I.sum_sq (unpack N v 0)

/-- Room `a` moves to room 0. -/
noncomputable def move (a : Fin (N + 1)) : Fin (dim M N) → Fin (dim M N) → ℚ := fun i j =>
  let b := (idx M N).symm i; if b.2 = 0 ∧ j = idx M N (b.1, a) then 1 else 0

theorem app_move (a) (φ : Fin (N + 1) → M.W → ℂ) : app (fun i j => move N a i j) (pack N φ) = emb N (φ a) := by
  funext i; obtain ⟨⟨⟨w, b⟩, c⟩, rfl⟩ := (idx M N).surjective i
  by_cases h : c = 0
  · rw [app, sum_eq_single (idx M N ((w, b), a))] <;> simp +contextual [move, emb, pack, h]
  · simp [app, move, emb, pack, h, part]

theorem move_short (a) (ψ : QState (dim M N)) : qnorm (applyGate (move N a) ψ) ≤ qnorm ψ := by
  have : nrm (app (fun i j => move N a i j) (cast ψ)) ≤ nrm (cast ψ) := by
    rw [← pack_unpack N (cast ψ), app_move, nrm_emb, nrm_pack]
    exact single_le_sum (f := fun a => ∑ w, ‖unpack N (cast ψ) a w‖ ^ 2) (fun _ _ => by positivity) (mem_univ a)
  rw [app_cast, nrm_cast, nrm_cast] at this; exact_mod_cast this

/-- Tests the listed rooms in turn. -/
noncomputable def branch {S : Faest.Sig} {ι : Type} (room : ι → Fin (N + 1)) (k : ι → QProg S m (dim M N) α) (last : QProg S m (dim M N) α) :
    List ι → QProg S m (dim M N) α
  | [] => last
  | i :: l => .measure (fun j => ((idx M N).symm j).2 = room i) fun r => if r then .gate _ (move_short N (room i)) (k i) else branch room k last l

theorem form_branch (H : Query → BitVec m) {ι : Type} (room : ι → Fin (N + 1)) (k last) (l : List ι) (hl : (l.map room).Nodup) (φ : Fin (N + 1) → M.W → ℂ)
    (h0 : ∀ a ∉ l.map room, φ a = 0) :
    form H (branch N room k last l) (pack N φ) (pack N φ) = (l.map fun i => form H (k i) (emb N (φ (room i))) (emb N (φ (room i)))).sum := by
  induction l generalizing φ with
  | nil =>
    have := form_bounds H last (pack N φ)
    rw [nrm_pack] at this
    exact le_antisymm (this.2.trans_eq (by simp [h0])) this.1
  | cons i l ih =>
    have e1 : (fun j => if decide (((idx M N).symm j).2 = room i) then pack N φ j else 0) = pack N fun a => if a = room i then φ a else 0 := by
      funext j; simp only [pack]; split <;> simp_all [part]
    have e2 : (fun j => if decide (((idx M N).symm j).2 = room i) then 0 else pack N φ j) = pack N fun a => if a = room i then 0 else φ a := by
      funext j; simp only [pack]; split <;> simp_all [part]
    rw [List.map_cons, List.nodup_cons] at hl
    rw [branch, form, e1, e2, if_pos rfl, if_neg Bool.false_ne_true, form, app_move, if_pos rfl, ih hl.2, List.map_cons, List.sum_cons]
    · congr 2; exact List.map_congr_left fun j hj => by rw [if_neg fun e : room j = room i => hl.1 (e ▸ List.mem_map_of_mem hj)]
    · intro a ha; split
      · rfl
      · exact h0 a (by simp_all)

theorem outcomes_pos (I : Instr M.W) : 0 < I.n := Nat.pos_of_ne_zero fun h => by
  have := I.sum_sq M.init.1
  rw [M.init.2, sum_eq_zero fun i _ => (i.cast h).elim0] at this
  exact zero_ne_one this

variable {Y : Type} {RY : Y → Type}

/-- Quantum programs of note 000005 whose coins are dice. -/
abbrev QDice (m : ℕ) (M : Reg Query) (Y : Type) (RY : Y → Type) := Dice (Op (fun _ => BitVec m) M ⊕ Y) (SumR OpR RY)

/-- Writing the answer twice undoes it, as for `|x, y⟩ ↦ |x, y ⊕ H x⟩`. -/
def Twice (q : Quantum.Query (fun _ => BitVec m) M) : Prop := ∀ H w, q.σ H (q.σ H w) = w

/-- The standard query is of this kind if answers act by involutions, as XOR does. -/
theorem twice_std {X A : Type} (e : M.W ≃ X × A) (a : X → Option M.D) (π : Query → BitVec m → Equiv.Perm A) (h : ∀ q y z, π q y (π q y z) = z) :
    Twice (Query.std M e a π) := fun H w => by
  cases c : a (e w).1 <;> simp [Query.std, Equiv.prodShear, c, h]

/-- Instruments have at most `N + 1` outcomes, and superposition queries are involutions. -/
def Plain : QDice m M Y RY α → Prop
  | .pure _ => True
  | .unif _ k => ∀ i, Plain (k i)
  | .query (.inl (.act I)) k => I.n ≤ N + 1 ∧ ∀ i, Plain (k i)
  | .query (.inl (.query q)) k => Twice q ∧ Plain (k ())
  | .query (.inr _) k => ∀ r, Plain (k r)

open Classical in
/-- The same steps with rational gates. The errors along a path add up to less than `ε`. -/
noncomputable def steps : QDice m M Y RY α → ℝ → QProg ⟨Y, RY⟩ m (dim M N) α
  | .pure a, _ => .pure a
  | .unif n k, ε => .unif n fun i => steps (k i) ε
  | .query (.inr y) k, ε => .query y fun r => steps (k r) ε
  | .query (.inl (.act I)) k, ε => near (ε / 6) (spread N I)
      (branch N (fun i : Fin I.n => Fin.ofNat _ i) (fun i => steps (k i) (ε / 2)) (steps (k ⟨0, outcomes_pos I⟩) ε) (List.finRange I.n))
  | .query (.inl (.query q)) k, ε =>
    if h : Twice q then .qquery (fun j => (q.at' ((idx M N).symm j).1.1).getD ⟨.H0, []⟩)
      (fun y j => let b := (idx M N).symm j; idx M N ((q.σ (fun _ => y) b.1.1, b.1.2), b.2))
      (fun y j => by simp [q.keeps, h _ _]) (steps (k ()) ε)
    else steps (k ()) ε

/-- Prepares the first state of `M`. -/
noncomputable def prepare (M : Reg Query) : Fin (dim M N) → Fin (dim M N) → ℝ := fun i j => if j.val = 0 then emb N M.init.1 i else 0

/-- A program with rational amplitudes whose chance of any event is within `ε` of that of `c`. -/
noncomputable def approx (c : QDice m M Y RY α) (ε : ℝ) : QProg ⟨Y, RY⟩ m (dim M N) α := near (ε / 6) (prepare N M) (steps N c (ε / 2))

end Games.N000006
