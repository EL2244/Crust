import Vrf.Transparency.Proof.Steps
/-! The claims of Statement/ListProof.lean. -/
noncomputable section
namespace Vrf.Transparency
open Classical Function Finset Vrf.Vole Vrf.Math.Sumcheck
namespace Lists
variable {K X R J W : Type} [Field K] [Algebra F2 K] [Fintype W] {z : Size} (L : Lists K X R J W z)
def run (s : L.St) (u : z.Pad → K) (l : List (K × (Fin 2 → K))) : State K W z := (L.opened s (l.map Prod.fst), L.hidden s u l)
omit [Algebra F2 K] in
theorem run_cons (s : L.St) (u : z.Pad → K) (x y : K × (Fin 2 → K)) (l : List (K × (Fin 2 → K))) (h : l.length < z.steps.length) :
    L.run s u (x :: y :: l) = L.step s (L.run s u (y :: l)) (y.2 + pads u z.steps[l.length]) x.1 z.steps[l.length] := by
  simp [run, step, opened, hidden, h]
theorem card_bad {α : Type} {d : ℕ} {P : α → Prop} (h : AllBut d P) : Nat.card {c // ¬ P c} ≤ d := by
  obtain ⟨b, c, p⟩ := h
  refine le_trans ?_ c
  rw [← Nat.card_eq_finsetCard b]
  exact Nat.card_le_card_of_injective (fun t => ⟨t.1, by_contra fun n => t.2 (p _ n)⟩)
    fun t t' e => Subtype.ext (congrArg (Subtype.val : b → α) e)
/-- Doomed: a constraint of the keys fails, or the steps that are left force a false requirement. -/
def Doomed (s : L.St) (x : X ⊕ z.Pad → K) (l : List (K × (Fin 2 → K))) : Prop :=
  (∃ k, L.high s k (x ∘ .inl) ≠ 0) ∨ L.forced s (z.steps.drop (l.length - 1))
    (fun τ => ¬ (L.last s (fun j => L.key j (x ∘ .inl)) τ.1 τ.2 = 0 ∧ Met z τ.2)) (L.run s (x ∘ .inr) l)
theorem Doomed.step {s x l} (h : L.Doomed s x l) (pos : 0 < l.length) (le : l.length ≤ z.steps.length) :
    AllBut 2 fun c => ∀ a, L.Doomed s x ((c, a) :: l) := by
  rcases h with h | h
  · exact AllBut.of_all fun _ _ => .inl h
  obtain _ | ⟨y, l⟩ := l
  · simp at pos
  have lt : l.length < z.steps.length := le
  rw [List.length_cons, Nat.add_sub_cancel, List.drop_eq_getElem_cons lt] at h
  exact (h _).mono le_rfl fun c g a => .inr (by rw [L.run_cons s _ _ _ _ lt]; exact g)
variable [Fintype K]
def doom : L.rel.Doom (2 / Fintype.card K) where
  doomed s _ := L.Doomed s
  step s m x l h pos le := by
    have e : (2 / Fintype.card K : ℝ) * Fintype.card L.rel.Ch = (2 : ℕ) := by
      have : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      exact (div_mul_cancel₀ _ this).trans (by norm_num)
    rw [e, Nat.cast_le]
    simp only [← not_forall]
    exact card_bad (Doomed.step L h pos le)
  last s m x l h e := by
    rcases h with ⟨k, h⟩ | h
    · exact ⟨.base k, h⟩
    have e : List.length (α := K × (Fin 2 → K)) l - 1 = z.steps.length := (congrArg (· - 1) e).trans rfl
    rw [e, List.drop_length] at h
    by_contra c; push Not at c
    exact h ⟨c .last, fun d hd => c (.product ⟨d, hd⟩)⟩
theorem doom_fails (s : L.St) (c : K) (a : Fin 2 → K) (x : X ⊕ z.Pad → K) (h : ¬ L.True s (x ∘ .inl)) :
    L.doom.Fails s () c a x := by
  by_cases q : ∀ k, L.quad s k (x ∘ .inl) = 0
  swap
  · exact .inl (not_forall.1 q)
  by_cases g : ∀ k, L.high s k (x ∘ .inl) = 0
  swap
  · exact .inr (.inl (not_forall.1 g))
  refine .inr (.inr ?_)
  have := (L.whole s (fun j => L.key j (x ∘ .inl)) (L.run s (x ∘ .inr) [(c, a)]) ⟨rfl, rfl, rfl⟩).2
    fun o => h ⟨q, g, (L.first_iff s _ _).1 o⟩
  have := L.forced_append s (l' := []) (Q := fun τ => ¬ (L.last s (fun j => L.key j (x ∘ .inl)) τ.1 τ.2 = 0 ∧ Met z τ.2))
    (fun τ p n => p.2 ((L.last_iff s _ τ p.1).2 n)) _ _ this
  rwa [List.append_nil] at this
theorem sound : L.Sound := ⟨L.doom, L.doom_fails⟩

def told (a : List K → Fin 2 → K) : List K → List (K × (Fin 2 → K))
  | [] => []
  | c :: l => (c, a (c :: l)) :: told a l
theorem said_eq (a : List K → Fin 2 → K) : ∀ l, L.rel.said a l = told a l
  | [] => rfl
  | c :: l => congrArg ((c, a (c :: l)) :: ·) (said_eq a l)
omit [Field K] [Algebra F2 K] [Fintype K] in
theorem told_fst (a : List K → Fin 2 → K) : ∀ l, (told a l).map Prod.fst = l
  | [] => rfl
  | c :: l => congrArg (c :: ·) (told_fst a l)
omit [Field K] [Algebra F2 K] [Fintype K] in
theorem told_length (a : List K → Fin 2 → K) (l : List K) : (told a l).length = l.length := by
  rw [← List.length_map Prod.fst, told_fst]
def sent (s : L.St) (key : J → K) (u : z.Pad → K) (l : List K) : Fin 2 → K :=
  (z.steps[l.length - 1]?).elim 0 fun t => L.message s key (L.opened s l) t + pads u t
omit [Fintype K] in
theorem honest_run (s : L.St) (key : J → K) (u : z.Pad → K) {Q : State K W z → Prop}
    (h : ∀ x, L.reached s key z.steps Q (L.run s u [x])) (l : List K) : ∀ c, l.length ≤ z.steps.length →
    L.reached s key (z.steps.drop l.length) Q (L.run s u (told (L.sent s key u) (c :: l))) := by
  have := char2 K
  induction l with
  | nil => exact fun c _ => h _
  | cons c' l ih =>
    intro c hl
    have lt : l.length < z.steps.length := hl
    have := ih c' lt.le
    rw [List.drop_eq_getElem_cons lt] at this
    have e := L.run_cons s u (c, L.sent s key u (c :: c' :: l)) (c', L.sent s key u (c' :: l))
      (told (L.sent s key u) l) (by rwa [told_length])
    simp only [told_length] at e
    refine (e.trans ?_).symm ▸ this c
    congr 1
    simp only [sent, List.length_cons, Nat.add_sub_cancel, List.getElem?_eq_getElem lt, Option.elim_some, add_assoc, run,
      told_fst]
    funext i; simp [CharTwo.add_self_eq_zero]
omit [Fintype K] in
theorem shaped (s : L.St) (key : J → K) (u : z.Pad → K) : ∀ l, Shaped (z := z) (told (L.sent s key u) l)
  | [] => trivial
  | c :: l => by
    refine ⟨fun i => ?_, shaped s key u l⟩
    simp only [sent, told_length, List.length_cons, Nat.add_sub_cancel]
    cases z.steps[l.length]? with
    | none => exact fun _ => rfl
    | some t =>
      intro hi
      have hi : t.size ≤ i.val := hi
      simp only [Option.elim_some, Pi.add_apply, pads, dif_neg (not_lt.2 hi), add_zero]
      cases t <;> fin_cases i <;> first | rfl | simp [Size.Step.size] at hi
theorem complete : L.Complete := fun s w h u => by
  refine ⟨h.1, fun l hl k => ?_⟩
  set key := fun j => L.key j fun k => algebraMap F2 K (w k)
  obtain _ | ⟨c, l⟩ := l
  · simp at hl
  have e : List.length (α := K) l = z.steps.length := Nat.succ.inj hl
  have fin := L.honest_run s key u (fun x => (L.whole s key _ ⟨rfl, rfl, rfl⟩).1 ((L.first_iff s _ _).2 h.2.2)) l c e.le
  rw [e, List.drop_length] at fin
  have ok := (L.last_iff s key _ fin.1).1 fin.2
  refine (congrArg (fun l => L.rel.high s () l k (up w u)) (L.said_eq (L.sent s key u) (c :: l))).trans ?_
  cases k with
  | base k => exact h.2.1 k
  | product d => exact ok.2 d d.2
  | last => exact ok.1
  | format => exact if_pos (L.shaped s key u _)

omit [Algebra F2 K] [Fintype K] in
theorem hidden_deg (s : L.St) (u : K → z.Pad → K) (hu : ∀ p, IsPoly 1 fun t => u t p) : ∀ l,
    (IsPoly 1 fun t => (L.hidden s (u t) l).c) ∧ (IsPoly 1 fun t => (L.hidden s (u t) l).p) ∧
    (IsPoly 1 fun t => (L.hidden s (u t) l).b) ∧ ∀ e, IsPoly 2 fun t => (L.hidden s (u t) l).req e
  | [] | [_] => ⟨.const _ _, .const _ _, .const _ _, fun _ => .const _ _⟩
  | x :: y :: l => by
    obtain ⟨c, p, b, q⟩ := hidden_deg s u hu (y :: l)
    simp only [hidden]
    cases z.steps[l.length]? with
    | none => exact ⟨c, p, b, q⟩
    | some a =>
      have m : ∀ i, IsPoly 1 fun t => (y.2 + pads (u t) a) i := fun i => by
        simp only [Pi.add_apply, pads]
        split_ifs
        exacts [(Math.Sumcheck.IsPoly.const _ _).add (hu _), .const _ _]
      cases a with
      | coord | weight => exact ⟨c, p, b, q⟩
      | row => exact ⟨(c.add (((m 0).add (m 1)).smul _)).add (((m 0).add ((m 1).smul _)).smul _), p, b, q⟩
      | inner => exact ⟨c.add (m 0), m 0, b, q⟩
      | gate => exact ⟨c, (m 0).add (((p.add (m 1)).add ((m 1).smul _)).smul _), b, q⟩
      | mu => exact ⟨c.add (b.smul _), p, b, q⟩
      | ends d =>
        refine ⟨c.add ((m 0).smul _), p, m 1, fun e => ?_⟩
        by_cases h : e = d
        · subst h; simpa only [Option.elim_some, hiddenStep, update_self] using ((m 0).mul (m 1)).add (p.mono one_le_two)
        · simpa only [Option.elim_some, hiddenStep, update_of_ne h] using q e
omit [Algebra F2 K] [Fintype K] in
theorem lineDeg_inl {P : Type} {d : ℕ} {φ : (X → K) → K} (h : LineDeg d φ) : LineDeg d fun x : X ⊕ P → K => φ (x ∘ .inl) :=
  fun w v => h (w ∘ .inl) (v ∘ .inl)
theorem quadratic : L.Quadratic := fun hk => by
  have own : ∀ s l k, (∀ b, k ≠ .base b) → LineDeg 2 (L.rel.high s () l k) := fun s l k nb w v => by
    obtain ⟨c, -, -, q⟩ := L.hidden_deg s (fun t => (w + t • v) ∘ .inr) (fun p => by
      simpa [mul_comm] using (Math.Sumcheck.IsPoly.const 1 (w (.inr p))).add (IsPoly.id.smul (v (.inr p)))) l
    cases k with
    | base b => exact absurd rfl (nb b)
    | product d => exact q d
    | format => exact Math.Sumcheck.IsPoly.const _ _
    | last =>
      refine IsPoly.mono (c.add (IsPoly.sum univ fun n _ => IsPoly.smul _ ?_)) one_le_two
      unfold Circuit.input
      split
      exacts [.const _ _, lineDeg_inl (hk _) w v, .const _ _, .const _ _]
  refine ⟨own, fun d hd hq hh => ⟨fun s _ k => lineDeg_inl (hq s k), fun s _ l k => ?_⟩⟩
  cases k with
  | base b => exact lineDeg_inl (hh s b)
  | _ => exact fun w v => IsPoly.mono (own s l _ (fun _ e => by cases e) w v) hd
theorem bitwise : L.Bitwise := fun h s _ _ x q g => h s (x ∘ .inl) q fun k => g (.base k)
end Lists

theorem Circuit.passLoop {R J W : Type} [Fintype W] (C : Circuit R J W) (K : Type) [Field K] : C.PassLoop K := by
  intro d xs w mem ord
  have add : ∀ a b : W → K, C.pass d (a + b) = C.pass d a + C.pass d b := fun a b => by
    simp [Circuit.pass, add_smul, sum_add_distrib]
  have smul : ∀ (c : K) (a : W → K), C.pass d (c • a) = c • C.pass d a := fun c a => by
    simp [Circuit.pass, smul_sum, mul_smul]
  have single : ∀ a, C.pass d (Pi.single a (1 : K)) = C.expand d a := fun a => by simp [Circuit.pass, Pi.single_apply]
  have list : ∀ l : List W, C.pass d (l.map fun a => (Pi.single a 1 : W → K)).sum = (l.map (C.expand d)).sum := fun l => by
    induction l with
    | nil => simp [Circuit.pass]
    | cons a l ih => simp [add, single, ih]
  have off : ∀ (l : List W) m, m ∉ l → (l.map fun a => (Pi.single a 1 : W → K)).sum m = 0 := fun l m h => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.mem_cons, not_or] at h; simp [ih h.2, h.1]
  have main : ∀ xs : List W, (∀ n ∈ xs, C.IsXor n ∧ C.depth n = d) → xs.Pairwise (C.rank · ≤ C.rank ·) →
      C.pass d (xs.foldr C.give w) = C.pass d w ∧ ∀ n ∈ xs, xs.foldr C.give w n = 0 := fun xs mem ord => by
    induction xs with
    | nil => simp
    | cons n xs ih =>
      obtain ⟨⟨l, g⟩, e⟩ := mem n (by simp)
      obtain ⟨p, q⟩ := ih (fun m h => mem m (by simp [h])) ord.of_cons
      simp only [List.foldr_cons]
      generalize xs.foldr C.give w = v at p q
      simp only [Circuit.give, g]
      constructor
      · have : v = update v n 0 + v n • Pi.single n 1 := by
          funext m; by_cases h : m = n
          · subst h; simp
          · simp [h]
        rw [← p, add, smul, list, ← C.expand_xor g e, ← single, ← smul, ← add, ← this]
      · intro m hm
        have : m ∉ l := fun c => by
          have := C.rank_xor n l g m c
          rcases List.mem_cons.1 hm with rfl | h
          · omega
          · have := List.rel_of_pairwise_cons ord h; omega
        rw [Pi.add_apply, Pi.smul_apply, off l m this, smul_zero, add_zero]
        by_cases h : m = n
        · subst h; simp
        · simpa [h] using q m ((List.mem_cons.1 hm).resolve_left h)
  obtain ⟨p, q⟩ := main xs (fun n h => (mem n).1 h) ord
  rw [← p]
  generalize xs.foldr C.give w = v at q
  have : ∀ n, v n • (C.expand d n : W → K) = Pi.single n (v n) := fun n => by
    by_cases h : n ∈ xs
    · simp [q n h]
    · rw [C.expand_other fun c => h ((mem n).2 c), ← Pi.single_smul', smul_eq_mul, mul_one]
  simp only [Circuit.pass, this, univ_sum_single]

theorem Size.count (z : Size) : z.Count := by
  have mem : ∀ t, t ∈ z.steps := fun t => by cases t <;> simp [Size.steps, Size.layer]
  have sum : ∀ f : Fin z.top → ℕ, ((List.finRange z.top).reverse.map f).sum = ∑ d, f d := fun f => by
    rw [List.map_reverse, List.sum_reverse, Fin.sum_univ_def]
  have nd : z.steps.Nodup := by
    have a : ∀ {n} (f : Fin n → z.Step), Injective f → ((List.finRange n).map f).Nodup :=
      fun f h => (List.nodup_finRange _).map h
    simp only [Size.steps, List.nodup_append, List.nodup_flatMap]
    refine ⟨⟨a _ fun _ _ h => by simpa using h, a _ fun _ _ h => by simpa using h, by simp⟩, ⟨fun d _ => ?_, ?_⟩, ?_⟩
    · simp only [Size.layer, List.nodup_append, List.nodup_cons]
      refine ⟨⟨a _ fun _ _ h => by simpa using h, ⟨by simp, a _ fun _ _ h => by simpa using h⟩, ?_⟩, by simp, ?_⟩
      · simp
      · simp; rintro _ (⟨_, rfl⟩ | rfl | ⟨_, rfl⟩) <;> simp
    · refine (List.nodup_reverse.2 (List.nodup_finRange _)).imp fun {d e} h t => ?_
      cases t <;> simp [Size.layer] <;> grind
    · simp [Size.layer]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> grind
  have one : (z.steps.map (·.size)).sum = ∑ d, (2 * z.ν + 2 * z.lg d + 3) := by
    have : ∀ d, ((z.layer d).map (·.size)).sum = 2 * z.ν + 2 * z.lg d + 3 := fun d => by
      simp [Size.layer, comp_def, Size.Step.size]; ring
    rw [← sum, ← funext this]
    simp [Size.steps, List.flatMap_def, List.sum_flatten, comp_def, Size.Step.size]
  refine ⟨one, ?_, ?_, nd, mem⟩
  · rw [← one, ← List.sum_toFinset _ nd, Fintype.card_sigma]
    exact sum_congr (by ext t; simp [mem]) fun _ _ => Fintype.card_fin _
  · rw [← sum]
    simp [Size.steps, Size.layer, add_assoc]
end Vrf.Transparency
