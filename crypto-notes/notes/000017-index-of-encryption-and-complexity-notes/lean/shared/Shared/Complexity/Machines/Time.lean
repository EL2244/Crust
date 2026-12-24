import Shared.Complexity.PolyTime.Bridge

/-! Time beyond polynomial. To compute in time polynomial in `T a` is to compute in polynomial time from `a` together with
`T a` in unary, provided that one can tell when a counter has reached `T a`. -/

noncomputable section

namespace Complexity

open TuringMachine

universe u

variable {α γ : Type} [Coded α] [Coded γ] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} {T T' : α → ℕ}

/-- The code of `a`, padded with `T a` in unary. -/
def paddedBy (T : α → ℕ) (a : α) : Tree := enc (a, T a)

@[ptime] theorem PTime.paddedBy_self : PTime (paddedBy T) fun a => a := PTree.self.fst
theorem PTime.paddedBy_bound (T : α → ℕ) : PTime (paddedBy T) T := PTree.self.snd

theorem pbound_paddedBy_iff {n : α → ℕ} : PBound (paddedBy T) n ↔ ∃ c, ∀ a, n a ≤ (codeLength a + T a + 1) ^ c := by
  constructor
  · intro h
    have base : PBound (fun a : α => enc (codeLength a + T a + 1)) fun a => codeLength a + T a + 1 :=
      PTime.pbound PTree.self
    refine (h.pull_of_size id (((PBound.const 2).mul base).of_le fun a => ?_)).exists_le_pow fun a => ?_
    · change (enc a).size + (enc (T a)).size + 1 ≤ _
      rw [size_enc_nat, codeLength_eq]
      omega
    · have := codeLength_pos a
      omega
  · exact fun ⟨c, h⟩ => ((PTime.paddedBy_self.codeLength.addNat (.paddedBy_bound T)).succ.pbound.pow c).of_le h

/-- A term counts up to the first number that passes a test, and then computes `f` from it. -/
theorem exists_term_of_search {R : α → ℕ → Prop} {n : α → ℕ} (hR : PDec (enc : α × ℕ → Tree) fun p => R p.1 p.2)
    (hn : PBound (paddedBy T) n) (found : ∀ a, R a (n a))
    (hf : PTime (sub enc fun p : α × ℕ => R p.1 p.2) fun p => f p.1.1) :
    ∃ (t : Term) (s : α → ℕ), PBound (paddedBy T) s ∧ ∀ a, Eval t (enc a) (enc (f a)) (s a) := by
  classical
  have next : PTime (enc : α × ℕ → Tree) fun p => (p.1, p.2 + 1) := PTime.self.fst.pair PTime.self.snd.succ
  obtain ⟨step, s₁, h₁, ev₁⟩ := next
  obtain ⟨test, s₂, h₂, ev₂⟩ := PTime.decide hR.not
  obtain ⟨last, s₃, h₃, ev₃⟩ := hf
  obtain ⟨init, s₀, h₀, ev₀⟩ := (PTime.self (α := α)).pair (.const (0 : ℕ))
  obtain ⟨c, hc⟩ := (h₁.add h₂).add (.const 1)
  have ex (a) : ∃ k, R a k := ⟨_, found a⟩
  have le (a) : Nat.find (ex a) ≤ n a := Nat.find_min' _ (found a)
  have size (a : α) (i : ℕ) (h : i ≤ n a) : (enc (a, i)).size ≤ (enc a).size + (enc (n a)).size + 1 := by
    change (enc a).size + (enc i).size + 1 ≤ _
    simp only [size_enc_nat]
    omega
  have sizes : PBound (paddedBy T) fun a => (enc a).size + (enc (n a)).size + 1 :=
    (PTime.paddedBy_self.size.add hn.size_enc_nat).add (.const 1)
  let b (a : α) := ((enc a).size + (enc (n a)).size + 1 + 1) ^ c
  have round (a i) (h : i ≤ n a) : s₁ (a, i) + s₂ (a, i) + 1 ≤ b a :=
    (hc _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (size a i h)) c)
  have rest (a j i) (h : i + j = Nat.find (ex a)) :
      ∃ s ≤ (j + 1) * b a, Eval (.loop test step) (enc (a, i)) (enc (a, Nat.find (ex a))) s := by
    have := le a
    induction j generalizing i with
    | zero =>
      obtain rfl : i = _ := h
      have stop := ev₂ (a, Nat.find (ex a))
      simp only [Nat.find_spec (ex a), not_true_eq_false, decide_false] at stop
      exact ⟨_, by have := round a _ (le a); omega, .done stop⟩
    | succ j ih =>
      obtain ⟨s, hs, ev⟩ := ih (i + 1) (by omega)
      refine ⟨_, ?_, .again (ev₂ (a, i)) ?_ (ev₁ (a, i)) ev⟩
      · have := round a i (by omega)
        rw [Nat.succ_mul (j + 1)]
        omega
      · simpa [enc_bool_eq_nil] using Nat.find_min (ex a) (show i < _ by omega)
  choose s hs ev using fun a => rest a _ 0 (Nat.zero_add _)
  have loop : PBound (paddedBy T) s := ((hn.add (.const 1)).mul ((sizes.add (.const 1)).pow c)).of_le fun a =>
    (hs a).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le a)))
  have final := h₃.pull_of_size (fun a => ⟨(a, Nat.find (ex a)), Nat.find_spec (ex a)⟩) (sizes.of_le fun a => size a _ (le a))
  exact ⟨.comp last (.comp (.loop test step) init), _,
    ((((h₀.pull id (PTime.paddedBy_self (T := T))).add loop).add (.const 1)).add final).add (.const 1),
    fun a => .comp (.comp (ev₀ a) (ev a)) (ev₃ ⟨(a, Nat.find (ex a)), Nat.find_spec (ex a)⟩)⟩

/-- **Search.** Some number that is polynomial in `T a` passes a test, and `f a` is easy to compute from any that does. -/
theorem polyTimeIn_of_search {R : α → ℕ → Prop} {n : α → ℕ} (hR : PDec (enc : α × ℕ → Tree) fun p => R p.1 p.2)
    (hn : PBound (paddedBy T) n) (found : ∀ a, R a (n a))
    (hf : PTime (sub enc fun p : α × ℕ => R p.1 p.2) fun p => f p.1.1) : PolyTimeIn T f := by
  obtain ⟨t, s, hs, ev⟩ := exists_term_of_search hR hn found hf
  obtain ⟨M, h⟩ := t.exists_machine_word
  obtain ⟨c, hc⟩ := pbound_paddedBy_iff.1 ((PBound.const 200).mul ((PTime.paddedBy_self.size.add hs).pow 2))
  exact ⟨M, c, fun a => (h _ _ _ (ev a)).mono (hc a)⟩

/-- **An algorithm with a budget.** Given a budget in unary it runs in polynomial time, and gives the right answer or
none. It answers at some budget that is polynomial in `T a`. Nobody needs to compute `T`. -/
theorem polyTimeIn_of_budget {g : ∀ a, ℕ → Option (β a)} {n : α → ℕ}
    (hg : PTime (enc : α × ℕ → Tree) fun p => g p.1 p.2) (right : ∀ a k b, g a k = some b → b = f a)
    (hn : PBound (paddedBy T) n) (enough : ∀ a, g a (n a) ≠ none) : PolyTimeIn T f :=
  polyTimeIn_of_search (R := fun a k => g a k ≠ none) (.ne hg .none) hn enough <| .of_some <|
    hg.restrict.congr fun p => by
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 p.2
      rw [hb, right _ _ b hb]

/-- **Calling** a function on an argument for which its time bound is polynomial. -/
theorem PolyTimeIn.ptime {ι : Type u} {e : ι → Tree} {x : ι → α} (h : PolyTimeIn T f) (hx : PTime e x)
    (small : PBound e fun i => T (x i)) : PTime e fun i => f (x i) :=
  let ⟨_, c, h⟩ := h
  .of_encode (ptime_of_outputs hx.encode (((hx.codeLength.pbound.add small).add (.const 1)).pow c) fun i => h (x i))

theorem pdec_eq_of_pdec_le (hT : PDec (enc : α × ℕ → Tree) fun p => T p.1 ≤ p.2) :
    PDec (enc : α × ℕ → Tree) fun p => T p.1 = p.2 :=
  (hT.and ((PDec.eq PTime.self.snd (.const 0)).or (hT.pull (fun p : α × ℕ => (p.1, p.2 - 1))
    (PTime.self.fst.pair (PTime.self.snd.subNat (.const 1)))).not)).congr fun p => by dsimp only; omega

theorem PTime.of_paddedBy (h : PTime (paddedBy T) f) : PTime (sub enc fun p : α × ℕ => T p.1 = p.2) fun p => f p.1.1 :=
  h.pull _ (PTree.self.congr fun p => by rw [paddedBy, p.2]; rfl)

/-- **Padding.** -/
theorem polyTimeIn_iff_ptime (hT : PDec (enc : α × ℕ → Tree) fun p => T p.1 ≤ p.2) :
    PolyTimeIn T f ↔ PTime (paddedBy T) f :=
  ⟨fun h => h.ptime .paddedBy_self (PTime.paddedBy_bound T).pbound, fun h =>
    polyTimeIn_of_search (R := fun a k => T a = k) (pdec_eq_of_pdec_le hT) (PTime.paddedBy_bound T).pbound (fun _ => rfl)
      h.of_paddedBy⟩

theorem pdec_pow_le {b k : α → ℕ} (hb : PTime enc b) (hk : PTime enc k) :
    PDec (enc : α × ℕ → Tree) fun p => b p.1 ^ k p.1 ≤ p.2 := by
  have hb' : PTime (enc : α × ℕ → Tree) fun p => b p.1 := hb.pull Prod.fst PTree.self.fst
  have hk' : PTime (enc : α × ℕ → Tree) fun p => k p.1 := hk.pull Prod.fst PTree.self.fst
  have : PDec (enc : α × ℕ → Tree) fun p => p.2 < b p.1 ^ k p.1 := by ptime [PDec.lt_pow]
  exact this.not.congr fun _ => not_lt.symm

/-- Padding, for a bound such as `n ^ log n` or `2 ^ k`. -/
theorem polyTimeIn_pow_iff {b k : α → ℕ} (hb : PTime enc b) (hk : PTime enc k) :
    PolyTimeIn (fun a => b a ^ k a) f ↔ PTime (paddedBy fun a => b a ^ k a) f :=
  polyTimeIn_iff_ptime (pdec_pow_le hb hk)

/-! ## Closure -/

theorem PolyTime.polyTimeIn (h : PolyTime f) (T : α → ℕ) : PolyTimeIn T f :=
  let ⟨M, c, h⟩ := h
  ⟨M, c, fun a => (h a).mono (Nat.pow_le_pow_left (by omega) c)⟩

theorem PolyTimeIn.mono (h : PolyTimeIn T f) (le : ∃ c, ∀ a, T a ≤ (codeLength a + T' a + 1) ^ c) : PolyTimeIn T' f :=
  let ⟨M, c, h⟩ := h
  let ⟨d, hd⟩ := pbound_paddedBy_iff.1
    (((PTime.paddedBy_self.codeLength.pbound.add (pbound_paddedBy_iff.2 le)).add (.const 1)).pow c)
  ⟨M, d, fun a => (h a).mono (hd a)⟩

theorem PolyTimeIn.of_le (h : PolyTimeIn T f) (le : ∀ a, T a ≤ T' a) : PolyTimeIn T' f :=
  h.mono ⟨1, fun a => by have := le a; rw [pow_one]; omega⟩

theorem PolyTimeIn.polyTime (h : PolyTimeIn T f) (small : PBound enc T) : PolyTime f := (h.ptime .self small).polyTime

/-- Two computations in a row; the second sees both the input and the result of the first. -/
theorem PolyTimeIn.bind {δ : α × γ → Type} [∀ p, Coded (δ p)] {f : α → γ} {g : ∀ p, δ p} {U : α × γ → ℕ}
    (hf : PolyTimeIn T f) (hg : PolyTimeIn U g) (le : ∃ c, ∀ a, U (a, f a) ≤ (codeLength a + T a + 1) ^ c) :
    PolyTimeIn T fun a => g (a, f a) := by
  have value := hf.ptime .paddedBy_self (PTime.paddedBy_bound T).pbound
  obtain ⟨M, c, hM⟩ := hf
  obtain ⟨N, d, hN⟩ := hg
  let both (a : α) (k : ℕ) := (M.result (encode a) k).bind fun y => N.result (true :: (encode a ++ y)) k
  have fast : PTime (enc : α × ℕ → Tree) fun p => both p.1 p.2 := by dsimp only [both]; ptime
  refine polyTimeIn_of_search (R := fun a k => both a k ≠ none) (.ne fast .none)
    ((pbound_paddedBy_iff.2 ⟨c, fun _ => le_rfl⟩).add
      ((((PTime.paddedBy_self.pair value).codeLength.pbound.add (pbound_paddedBy_iff.2 le)).add (.const 1)).pow d))
    (fun a => ?_) (.of_encode (.of_some (fast.restrict.congr fun p => ?_)))
  · exact Option.ne_none_iff_exists'.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, result_eq_some.2 ((hM a).mono (Nat.le_add_right ..)),
      result_eq_some.2 ((hN (a, f a)).mono (Nat.le_add_left ..))⟩⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 p.2
    obtain ⟨y, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hz
    obtain rfl := (result_eq_some.1 h₁).unique (hM _)
    rw [hz, (result_eq_some.1 h₂).unique (hN (p.1.1, f p.1.1))]

/-- A computation followed by one in polynomial time. -/
theorem PolyTimeIn.map {δ : α × γ → Type} [∀ p, Coded (δ p)] {f : α → γ} {g : ∀ p, δ p} (hf : PolyTimeIn T f)
    (hg : PolyTime g) : PolyTimeIn T fun a => g (a, f a) :=
  hf.bind (hg.polyTimeIn fun _ => 0) ⟨0, fun _ => Nat.zero_le _⟩

/-- A computation on an argument that is prepared in polynomial time, with the input kept. -/
theorem PolyTimeIn.keep {x : γ → α} (hf : PolyTimeIn T f) (hx : PolyTime x) :
    PolyTimeIn (fun c => T (x c)) fun c => (c, f (x c)) := by
  obtain ⟨M, d, hM⟩ := hf
  have fast : PTime (enc : γ × ℕ → Tree) fun p => M.result (encode (x p.1)) p.2 :=
    M.ptime_result (hx.ptime.pull Prod.fst PTree.self.fst).encode PTime.self.snd
  refine polyTimeIn_of_search (R := fun c k => M.result (encode (x c)) k ≠ none) (.ne fast .none)
    (((hx.ptime.pull id PTime.paddedBy_self).codeLength.addNat (.paddedBy_bound fun c => T (x c))).succ.pbound.pow d)
    (fun c => Option.ne_none_iff_exists'.2 ⟨_, result_eq_some.2 (hM (x c))⟩)
    (.pair (PTime.self (α := γ × ℕ)).fst.restrict (.of_encode (.of_some (fast.restrict.congr fun p => ?_))))
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 p.2
  rw [hz, (result_eq_some.1 hz).unique (hM _)]

/-! ## The classes E and EXP -/

theorem dtime_subset_dtime {T T' : ℕ → ℕ} (C N : ℕ) (le : ∀ n ≥ N, T n ≤ C * T' n) : DTIME T ⊆ DTIME T' := by
  rintro L ⟨M, c, h⟩
  refine ⟨M, c * C + c * (∑ n ∈ Finset.range N, T n) + c, fun x => (h x).mono ?_⟩
  have : T x.length ≤ C * T' x.length + ∑ n ∈ Finset.range N, T n := by
    rcases le_or_gt N x.length with large | small
    · exact (le _ large).trans (Nat.le_add_right ..)
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 small)).trans (Nat.le_add_left ..)
  have := Nat.mul_le_mul_left c this
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at this ⊢
  omega

/-- Padding for languages: time `(n + T(n)) ^ O(1)`. -/
theorem exists_dtime_iff_pdec {T : ℕ → ℕ} {L : Lang}
    (hT : PDec (enc : List Bool × ℕ → Tree) fun p => T p.1.length ≤ p.2) :
    (∃ c, L ∈ DTIME fun n => (n + T n + 2) ^ c) ↔ PDec (paddedBy fun x : List Bool => T x.length) (· ∈ L) := by
  classical
  have bound := PTime.paddedBy_bound fun x : List Bool => T x.length
  constructor
  · rintro ⟨k, M, c, h⟩
    have out : PTime (paddedBy fun x : List Bool => T x.length) fun x => [decide (x ∈ L)] := ptime_of_outputs .paddedBy_self
      (((PBound.const c).mul (((PTime.paddedBy_self.length.addNat bound).pbound.add (.const 2)).pow k)).add (.const c)) h
    exact (PDec.eq out (.const [true])).congr fun x => by simp
  · intro h
    obtain ⟨t, s, hs, ev⟩ := exists_term_of_search (f := fun x : List Bool => [decide (x ∈ L)])
      (R := fun x k => T x.length = k) (pdec_eq_of_pdec_le (T := fun x : List Bool => T x.length) hT) bound.pbound
      (fun _ => rfl) (PTime.of_paddedBy (f := fun x : List Bool => [decide (x ∈ L)]) (.cons h .nil))
    obtain ⟨M, _, time, _⟩ := t.exists_machine
    obtain ⟨c, hc⟩ := pbound_paddedBy_iff.1
      ((PBound.const 1000).mul (((PTime.paddedBy_self.length.pbound.add hs).add (.const 1)).pow 2))
    refine ⟨c, M, 4 ^ c, fun x => (time _ _ _ (ev x)).mono ((hc x).trans (le_trans ?_ (Nat.le_add_right ..)))⟩
    have : codeLength x ≤ 4 * x.length + 1 := (codeLength_eq x).trans_le (Tree.size_ofBits_le x)
    exact (Nat.pow_le_pow_left (by omega) c).trans_eq (Nat.mul_pow 4 _ c)

theorem mem_E_iff {L : Lang} : L ∈ E ↔ PDec (paddedBy fun x : List Bool => 2 ^ x.length) (· ∈ L) := by
  rw [← exists_dtime_iff_pdec (T := fun n => 2 ^ n) (pdec_pow_le (.const 2) PTime.self.length)]
  refine ⟨fun ⟨c, h⟩ => ⟨c, dtime_subset_dtime 1 0 (fun n _ => ?_) h⟩,
    fun ⟨c, h⟩ => ⟨c, dtime_subset_dtime (3 ^ c) 0 (fun n _ => ?_) h⟩⟩
  · rw [one_mul, pow_mul']
    exact Nat.pow_le_pow_left (by omega) c
  · have : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_mul', ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) c

theorem mem_EXP_iff {L : Lang} : L ∈ EXP ↔ ∃ k, PDec (paddedBy fun x : List Bool => 2 ^ x.length ^ k) (· ∈ L) := by
  have iff (k : ℕ) := exists_dtime_iff_pdec (L := L) (T := fun n => 2 ^ n ^ k)
    (pdec_pow_le (k := fun x : List Bool => x.length ^ k) (.const 2) (PTime.self.length.powConst k))
  simp only [← iff]
  refine ⟨fun ⟨k, h⟩ => ⟨k, 1, dtime_subset_dtime 1 0 (fun n _ => by simp only [pow_one]; omega) h⟩,
    fun ⟨k, c, h⟩ => ⟨k + 2, dtime_subset_dtime (3 ^ c) (c + 1) (fun n hn => ?_) h⟩⟩
  have h₁ : n < 2 ^ n ^ (k + 1) := lt_of_le_of_lt (Nat.le_self_pow (by omega) n) Nat.lt_two_pow_self
  have h₂ : 2 ^ n ^ k ≤ 2 ^ n ^ (k + 1) := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (by omega))
  calc (n + 2 ^ n ^ k + 2) ^ c ≤ (3 * 2 ^ n ^ (k + 1)) ^ c := Nat.pow_le_pow_left (by omega) c
    _ = 3 ^ c * 2 ^ (n ^ (k + 1) * c) := by rw [Nat.mul_pow, pow_mul]
    _ ≤ 3 ^ c * 2 ^ n ^ (k + 2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))

end Complexity
