import ThresholdCircuits.Geometry.Statements

/-!
# Wires that do not cross are thin

Number the points along a line, and draw the wires as arcs above it. If no two arcs cross, then an interval that wires
leave only through its ends splits into two such intervals. Listing the longer one first, recursively, gives an order in
which logarithmically many ends are open at any time. This replaces the paper's triangulation.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

variable {V : Type} {y : Load V} {P Q R : V → Prop} {k k' Δ : ℕ} {num : V → ℕ}

theorem countP_le_add {α : Type} {s : Multiset α} {p q r : α → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    {_ : DecidablePred r} (h : ∀ a ∈ s, p a → q a ∨ r a) : s.countP p ≤ s.countP q + s.countP r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at h
    have := ih h.2
    simp only [Multiset.countP_cons]
    by_cases pa : p a
    · rcases h.1 pa with h | h <;> rw [ite_eq_left pa, ite_eq_left h] <;> omega
    · rw [ite_eq_right pa]
      omega

open Classical in
/-- The number of wires that leave the set `P`. -/
def cut (y : Load V) (P : V → Prop) : ℕ := y.countP fun e => ¬(P e.1 ↔ P e.2)

theorem cut_congr (h : ∀ v, P v ↔ Q v) : cut y P = cut y Q := congrArg _ (funext fun v => propext (h v))

/-- The points of `P` can be lined up so that at most `k` wires leave each initial part. -/
def Narrow (y : Load V) (k : ℕ) (P : V → Prop) : Prop :=
  ∃ order : V → ℕ, (∀ u v, P u → P v → order u = order v → u = v) ∧ ∀ t, cut y (fun v => P v ∧ order v < t) ≤ k

/-- List `P` first. The wires that leave it stay open while `Q` is listed. -/
theorem Narrow.append [Fintype V] (first : Narrow y k P) (second : Narrow y k' Q) (room : cut y P + k' ≤ k)
    (union : ∀ v, (R v ↔ P v ∨ Q v) ∧ ¬(P v ∧ Q v)) : Narrow y k R := by
  classical
  obtain ⟨o, inj, le⟩ := first
  obtain ⟨o', inj', le'⟩ := second
  obtain ⟨N, hN⟩ : ∃ N, ∀ v, o v < N := ⟨_, fun v => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))⟩
  refine ⟨fun v => if P v then o v else N + o' v, fun u v => ?_, fun t => ?_⟩
  · have := union u; have := union v; have := hN u; have := hN v; have := inj u v; have := inj' u v
    clear le le' union hN inj inj'
    grind
  rcases le_total t N with ht | ht
  · refine (cut_congr fun v => ?_).trans_le (le t)
    have := union v
    clear le le' union hN inj inj'
    grind
  · refine (cut_congr (Q := fun v => P v ∨ Q v ∧ o' v < t - N) fun v => ?_).trans_le
      (le_trans (countP_le_add fun e _ => ?_) ((Nat.add_le_add_left (le' (t - N)) _).trans room))
    · have := union v; have := hN v
      clear le le' union hN inj inj'
      grind
    · exact fun ne => not_and_or.1 fun same => ne (or_congr same.1 same.2)

/-- An interval of fewer than `2 ^ h` points, which wires leave only through its ends, has width `O(Δ h)`. -/
theorem narrow_interval [Fintype V] (inj : num.Injective) (forward : ∀ e ∈ y, num e.1 ≤ num e.2)
    (noncrossing : ∀ e ∈ y, ∀ e' ∈ y, ¬(num e.1 < num e'.1 ∧ num e'.1 < num e.2 ∧ num e.2 < num e'.2))
    (touch : ∀ c, y.countP (fun e => num e.1 = c ∨ num e.2 = c) ≤ Δ) (a b h : ℕ) (lt : a < b) (short : b - a < 2 ^ h)
    (closed : ∀ e ∈ y, a < num e.1 ∧ num e.1 < b ∨ a < num e.2 ∧ num e.2 < b → a ≤ num e.1 ∧ num e.2 ≤ b) :
    Narrow y (2 * Δ * h) fun v => a < num v ∧ num v ≤ b := by
  have boundary {a b : ℕ}
      (closed : ∀ e ∈ y, a < num e.1 ∧ num e.1 < b ∨ a < num e.2 ∧ num e.2 < b → a ≤ num e.1 ∧ num e.2 ≤ b) :
      cut y (fun v => a < num v ∧ num v ≤ b) ≤ 2 * Δ :=
    le_trans (countP_le_add fun e he => by have := closed e he; have := forward e he; dsimp only; omega)
      ((Nat.add_le_add (touch a) (touch b)).trans (by omega))
  induction hn : b - a using Nat.strong_induction_on generalizing a b h with | _ n ih => ?_
  obtain _ | h := h
  · omega
  rcases eq_or_ne b (a + 1) with rfl | long
  · refine ⟨fun _ => 0, fun u v hu hv _ => inj (by omega), fun t => le_trans (countP_le_add fun e _ => ?_)
      ((Nat.add_le_add (touch a) (touch (a + 1))).trans (by rw [Nat.mul_succ]; omega))⟩
    dsimp only
    omega
  -- Split at the last neighbour of `a` before `b`.
  classical
  obtain ⟨c, hc, last⟩ := Finset.exists_max_image
    ((Finset.range b).filter fun c => c = a + 1 ∨ ∃ e ∈ y, num e.1 = a ∧ num e.2 = c) id
    ⟨a + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), .inl rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_range, id] at hc last
  obtain ⟨cb, neighbour⟩ := hc
  have ac := last (a + 1) ⟨by omega, .inl rfl⟩
  have no_jump (e) (he : e ∈ y) : ¬(a < num e.1 ∧ num e.1 < c ∧ c < num e.2) ∧
      (num e.1 = a → num e.2 < b → num e.2 ≤ c) := by
    refine ⟨?_, fun h₁ h₂ => last _ ⟨h₂, .inr ⟨e, he, h₁, rfl⟩⟩⟩
    rcases neighbour with rfl | ⟨e', he', rfl, rfl⟩
    · omega
    · exact noncrossing e' he' e he
  clear neighbour last
  have left (e) (he : e ∈ y) : a < num e.1 ∧ num e.1 < c ∨ a < num e.2 ∧ num e.2 < c → a ≤ num e.1 ∧ num e.2 ≤ c := by
    have := no_jump e he; have := closed e he; omega
  have right (e) (he : e ∈ y) : c < num e.1 ∧ num e.1 < b ∨ c < num e.2 ∧ num e.2 < b → c ≤ num e.1 ∧ num e.2 ≤ b := by
    have := no_jump e he; have := closed e he; have := forward e he; omega
  rcases le_total (b - c) (c - a) with le | le
  · exact (ih _ (by omega) a c (h + 1) ac (by omega) left rfl).append (ih _ (by omega) c b h cb (by omega) right rfl)
      (by have := boundary left; rw [Nat.mul_succ]; omega) fun v => by omega
  · exact (ih _ (by omega) c b (h + 1) cb (by omega) right rfl).append (ih _ (by omega) a c h ac (by omega) left rfl)
      (by have := boundary right; rw [Nat.mul_succ]; omega) fun v => by omega

/-- A noncrossing load with a few more wires is thin. -/
theorem isThin_of_noncrossing [Fintype V] [DecidableEq V] (inj : num.Injective)
    (range : ∀ v, 0 < num v ∧ num v ≤ Fintype.card V) (forward : ∀ e ∈ y, num e.1 ≤ num e.2)
    (noncrossing : ∀ e ∈ y, ∀ e' ∈ y, ¬(num e.1 < num e'.1 ∧ num e'.1 < num e.2 ∧ num e.2 < num e'.2))
    (low : ∀ v, degree y v ≤ Δ) (x : Load V) (room : 2 * Δ * (Nat.log 2 (Fintype.card V) + 1) + x.card ≤ k) :
    IsThin k (y + x) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with zero | pos
  · exact ⟨num, inj, fun t => (Multiset.countP_eq_zero.2 fun e _ _ => by have := range e.1; omega).trans_le k.zero_le⟩
  have touch (c : ℕ) : y.countP (fun e => num e.1 = c ∨ num e.2 = c) ≤ Δ := by
    by_cases hit : ∃ v, num v = c
    · obtain ⟨v, rfl⟩ := hit
      exact le_trans (countP_le_add fun e _ h => h.imp (inj ·) (inj ·)) (low v)
    · exact (Multiset.countP_eq_zero.2 fun e _ h => hit (h.elim (⟨_, ·⟩) (⟨_, ·⟩))).trans_le Δ.zero_le
  obtain ⟨order, inj, le⟩ :=
    narrow_interval inj forward noncrossing touch 0 _ _ pos (Nat.lt_pow_succ_log_self one_lt_two _)
    fun e _ _ => ⟨Nat.zero_le _, (range _).2⟩
  refine ⟨order, fun u v => inj u v (range u) (range v), fun t => le_trans ?_ room⟩
  rw [Multiset.countP_add]
  refine Nat.add_le_add (le_of_eq_of_le ?_ (le t)) (Multiset.countP_le_card ..)
  rw [cut_congr fun v => and_iff_right (range v), cut]
  congr

end ThresholdCircuits.Geometry
