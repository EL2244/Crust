import Vrf.Vole.AesHide.Proof.Held
/-! # A new proof seldom meets the hidden cells of earlier proofs -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal

section Rows
variable {Z H : Type} {V : Z → Type} (g : (z : Z) → V z) (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H))
theorem bits_add_self (x : Bits H) : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _
theorem val_split (n : ℕ) (skip : Option (Idx n)) (x : Idx n → Bits H) (j : Idx (n + 1)) : val g (split T n skip x) j =
    (if some (Fin.init j) = skip then 0 else val g (T n (Fin.init j) (x (Fin.init j)))) + j (Fin.last _) • x (Fin.init j) := by
  simp only [split, val_bind, val_all, val_pure, val_ite]
theorem sum_F2 {M : Type} [AddCommMonoid M] (f : F2 → M) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
theorem move_over {A B a t : Bits H} (h : A + (a + t) = B + a) : A = B + t := by
  rw [← add_zero A, ← bits_add_self (a + t), ← add_assoc, h, add_assoc, ← add_assoc a, bits_add_self, zero_add]
theorem sum_snoc {M : Type} [AddCommMonoid M] {n : ℕ} (f : Idx (n + 1) → M) :
    ∑ j, f j = ∑ p : Idx n, (f (Fin.snoc p 0) + f (Fin.snoc p 1)) := by
  rw [← (Fin.snocEquiv fun _ => F2).sum_comp, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun p _ => sum_F2 _
/-- The sum of the opened leaves whose index differs from the hidden one in bit t. -/
def row (n : ℕ) (hid : Idx n) (sib : Fin (n + 1) → Bits H) (t : Fin (n + 1)) : Bits H :=
  ∑ j with j t ≠ hid t, val g (regrowTree T n hid sib) j
theorem val_regrow_succ (n hid sib) (p : Idx n) (b : F2) : val g (regrowTree T (n + 1) hid sib) (Fin.snoc p b) =
    if p = Fin.init hid then (if b = hid (Fin.last _) then 0 else sib (Fin.last _)) else
      val g (T n p (val g (regrowTree T n (Fin.init hid) (Fin.init sib)) p)) + b • val g (regrowTree T n (Fin.init hid) (Fin.init sib)) p := by
  have e : (Fin.snoc p b : Idx (n + 1)) = hid ↔ p = Fin.init hid ∧ b = hid (Fin.last _) :=
    ⟨fun h => by simp [← h], fun h => by rw [h.1, h.2, Fin.snoc_init_self]⟩
  simp only [regrowTree, val_bind, val_pure, val_split, Fin.init_snoc, Fin.snoc_last, e, Option.some.injEq]
  by_cases h : p = Fin.init hid <;> simp [h]
/-- A row is its own sibling plus a function of the siblings above. -/
theorem row_add : ∀ n hid t (sib sib' : Fin (n + 1) → Bits H), (∀ u < t, sib u = sib' u) →
    row g T n hid sib t + sib t = row g T n hid sib' t + sib' t
  | 0, hid, t, sib, sib', _ => by
    have e (s : Fin 1 → Bits H) : row g T 0 hid s t = s t := by
      obtain rfl := Fin.fin_one_eq_zero t
      rw [row, sum_filter, ← (Equiv.funUnique (Fin 1) F2).symm.sum_comp, sum_F2]
      have a (b : F2) : (Equiv.funUnique (Fin 1) F2).symm b = hid ↔ b = hid 0 :=
        ⟨fun h => by rw [← h]; rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i, h]; rfl⟩
      simp only [regrowTree, val_pure, a]
      rcases (by decide : ∀ b : F2, b = 0 ∨ b = 1) (hid 0) with h | h <;> simp [h]
    rw [e, e, bits_add_self, bits_add_self]
  | n + 1, hid, t, sib, sib', h => by
    cases t using Fin.lastCases with
    | last =>
      have i : Fin.init sib = Fin.init sib' := funext fun u => h _ (Fin.castSucc_lt_last u)
      have e (s : Fin (n + 2) → Bits H) : row g T (n + 1) hid s (Fin.last _) = s (Fin.last _) + ∑ p with p ≠ Fin.init hid,
          (val g (T n p (val g (regrowTree T n (Fin.init hid) (Fin.init s)) p)) +
            (hid (Fin.last _) + 1) • val g (regrowTree T n (Fin.init hid) (Fin.init s)) p) := by
        rw [row, sum_filter, sum_snoc, ← add_sum_erase _ _ (mem_univ (Fin.init hid)), filter_ne']
        simp only [val_regrow_succ, Fin.snoc_last]
        rcases (by decide : ∀ b : F2, b = 0 ∨ b = 1) (hid (Fin.last _)) with c | c
        all_goals
          rw [c]
          refine congrArg₂ _ (by simp) (sum_congr rfl fun p hp => ?_)
          simp [ne_of_mem_erase hp, CharTwo.add_self_eq_zero]
      rw [e, e, i, add_right_comm (sib _), bits_add_self, add_right_comm (sib' _), bits_add_self]
    | cast t =>
      have e (s : Fin (n + 2) → Bits H) : row g T (n + 1) hid s t.castSucc = row g T n (Fin.init hid) (Fin.init s) t := by
        rw [row, row, sum_filter, sum_filter, sum_snoc]
        refine sum_congr rfl fun p _ => ?_
        simp only [val_regrow_succ, Fin.snoc_castSucc]
        by_cases c : p t = hid t.castSucc
        · simp [c, Fin.init]
        · have : p ≠ Fin.init hid := fun a => c (by rw [a]; rfl)
          have c' : p t ≠ Fin.init hid t := c
          simp [c, c', this, ← add_assoc, bits_add_self]
      rw [e, e]
      exact row_add n _ t _ _ fun u hu => h _ (Fin.castSucc_lt_castSucc_iff.2 hu)
end Rows

attribute [local irreducible] List.finRange
theorem mean_shift_group {α A : Type} [Fintype α] [Nonempty α] [AddGroup A] [Fintype A] (f : α → A) (τ : A → α ≃ α)
    (h : ∀ t a, f (τ t a) = f a + t) (y : A) : mean (unif α) (fun a => ind (f a = y)) ≤ 1 / card A := by
  have e (t) : mean (unif α) (fun a => ind (f a = y)) = mean (unif α) fun a => ind (t ∈ ({-f a + y} : Set A)) := by
    rw [← mean_unif_equiv (τ t)]
    exact mean_congr _ fun a _ => ind_congr (by rw [h, Set.mem_singleton_iff, eq_neg_add_iff_add_eq])
  calc _ = mean (unif A) fun t => mean (unif α) fun a => ind (t ∈ ({-f a + y} : Set A)) :=
        (mean_const (unif A) _).symm.trans (mean_congr _ fun t _ => e t)
    _ ≤ _ := by rw [mean_comm]; exact mean_le _ fun a _ => (mean_unif_set _ 1 (by simp)).trans_eq (by simp)
theorem mean_mem_le {α A : Type} (p : PMF α) (f : α → A) {ε : ℝ≥0∞} (h : ∀ y, mean p (fun a => ind (f a = y)) ≤ ε) (T : List A) :
    mean p (fun a => ind (f a ∈ T)) ≤ T.length * ε := by
  induction T with
  | nil => simp
  | cons y T ih =>
    simp only [List.mem_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (mean_ind_or_le _ _ _).trans ((add_le_add (h y) ih).trans_eq (add_comm _ _))
theorem mean_exists_le {α ι : Type} [Fintype ι] (p : PMF α) (E : ι → α → Prop) {ε : ℝ≥0∞} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ ε) :
    mean p (fun a => ind (∃ i, E i a)) ≤ card ι * ε := by
  calc _ ≤ mean p fun a => ∑ i, ind (E i a) :=
        mean_mono _ fun a _ => (ind_mono fun ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans (ind_exists_mem_le univ _)
    _ ≤ _ := by rw [mean_sum, ← nsmul_eq_mul, ← card_univ]; exact sum_le_card_nsmul _ _ _ fun i _ => h i

variable {P : Params} (ω : Ω P) (s : P.St) (w : Bits P.S.Wit)
theorem card_Slot : card (Slot P) = keys P := by
  simp [keys, Fintype.card_sigma, sum_add_distrib, add_assoc, mul_comm]
theorem made_lab (x : Drawn P) (i c e) : (made ω s w x i c).v.lab e =
    ∑ p, P.G.g e p • row (tab ω) (node P (ω.1 (.salt s)) p.1.1) _ (part c p.1.1) (fun t => x.2.1 ⟨p.1.1, t⟩) p.1.2 := by
  obtain ⟨p, o, fix, gb, hd, α, a, pads⟩ := x
  simp only [made, Ops.look, val_bind, val_pure, label]
  funext k
  simp only [LinearMap.funLeft_apply, Finset.sum_apply, Pi.smul_apply, row]
  refine sum_congr rfl fun p _ => congrArg _ ?_
  simp only [corrected, dif_pos p.2, rows, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply,
    smul_zero, add_zero]
  rfl
theorem above_single (o : Open P) (p : P.G.Pos) (y : Blk) (i k) :
    above P.G (o + Pi.single p y) i k = above P.G o i k + if p.1 = i ∧ p.2.val < k then y else 0 := by
  simp only [above, Pi.add_apply, sum_add_distrib]
  congr 1
  obtain ⟨j, t⟩ := p
  by_cases h : j = i
  · subst h
    simp only [Pi.single_apply, Sigma.mk.injEq, heq_eq_eq, true_and, Finset.sum_ite_eq', mem_filter, mem_univ]
  · rw [if_neg fun a => h a.1]
    exact sum_eq_zero fun u _ => Pi.single_eq_of_ne (fun a => h (congrArg Sigma.fst a).symm) _
/-- The shift of one opened seed. -/
def nudge (p : P.G.Pos) (y : Blk) : Open P × P.S.Draws ≃ Open P × P.S.Draws :=
  (Equiv.addRight (Pi.single p y)).prodCongr (.refl _)
theorem nudge_fst (p y) (x : Open P × P.S.Draws) : (nudge p y x).1 = x.1 + Pi.single p y := rfl
theorem made_o (x i c) : (made ω s w x i c).o = x.2.1 := rfl
theorem made_c (x i c) : (made ω s w x i c).c = c := rfl
theorem made_δ (x i c) : (made ω s w x i c).δ = w ∘ .inl := rfl
variable (plan : Plan P) (i : Fin (2 ^ 32)) (c : P.G.Chal)
theorem arg_le (ex : P.G.Exact) (j : Slot P) (y : Blk) :
    mean (unif (Open P × P.S.Draws)) (fun x => ind ((made ω s w (plan, x) i c).arg j = y)) ≤ 1 / 2 ^ 128 := by
  rcases j with p | p | e
  · refine mean_shift _ (nudge ⟨p.1, 0⟩) (fun t x => ?_) y
    simp only [Made.arg, Made.seed, made_o, made_c, made_δ, nudge_fst]
    rw [above_single, if_pos ⟨rfl, Nat.succ_pos _⟩]; abel
  · refine mean_shift _ (nudge ⟨p.1, 0⟩) (fun t x => ?_) y
    simp only [Made.arg, Made.seed, made_o, made_c, made_δ, nudge_fst]
    rw [above_single, if_pos ⟨rfl, Nat.succ_pos _⟩]; abel
  · obtain ⟨p, hp, top⟩ := exists_max_image (univ.filter fun p => P.G.g e.1 p ≠ 0) (fun p => p.1.2.val)
      (by obtain ⟨p, hp⟩ := ne_iff.1 (ex.used e.1); exact ⟨p, by simpa using hp⟩)
    refine mean_shift _ (nudge p.1) (fun t x => ?_) y
    simp only [Made.arg, made_δ]
    rw [made_lab, made_lab, add_right_comm]
    congr 1
    have one : P.G.g e.1 p = 1 := (Vrf.Vole.F2_ne (mem_filter.1 hp).2).trans (zero_add 1)
    have ht : ∑ q, P.G.g e.1 q • (Pi.single p.1 t : Open P) q.1 = t := by
      rw [sum_eq_single p (fun q _ h => by rw [Pi.single_eq_of_ne fun a => h (Subtype.ext a), smul_zero]) (by simp), one]; simp
    refine Eq.trans ?_ (congrArg _ ht)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases z : P.G.g e.1 q = 0
    · simp [z]
    rw [← smul_add]
    congr 1
    have := row_add (tab ω) (node P (ω.1 (.salt s)) q.1.1) _ (part c q.1.1) q.1.2
      (fun u => (x.1 + Pi.single p.1 t : Open P) ⟨q.1.1, u⟩) (fun u => x.1 ⟨q.1.1, u⟩) fun u hu => by
        have l := top q (by simpa using z)
        rw [Pi.add_apply, Pi.single_eq_of_ne, add_zero]
        intro a
        have : u.val = p.1.2.val := congrArg (fun y : P.G.Pos => y.2.val) a
        have : u.val < q.1.2.val := hu
        omega
    exact move_over this
theorem node_le (p : P.G.Inner) (y : Blk) :
    mean (unif (Open P × P.S.Draws)) (fun x => ind ((made ω s w (plan, x) i c).node p = y)) ≤ 1 / 2 ^ 128 := by
  refine mean_shift _ (nudge ⟨p.1, p.2.succ⟩) (fun t x => ?_) y
  simp only [Made.node, Made.seed, leanHidden, made_o, made_c, made_δ, nudge_fst]
  rw [above_single, if_neg fun a => lt_irrefl _ a.2, add_zero, Pi.add_apply, Pi.single_eq_same]; abel
/-- Two proofs share a key with the argument, or with the answer at an inner node. -/
def Meets (m m' : Made P) : Prop :=
  (∃ j j', m.key j = m'.key j' ∧ m.arg j = m'.arg j') ∨ ∃ p p', m.key (.inl p) = m'.key (.inl p') ∧ m.node p = m'.node p'
/-- What the users of the key k hold in its slot. -/
def heldAt {β : Type} (l : List (Made P)) (k : Blk) (f : Made P → Slot P → β) : List β :=
  l.filterMap fun m => if h : ∃ j, m.key j = k then some (f m h.choose) else none
theorem length_heldAt {β : Type} (l : List (Made P)) (k : Blk) (f : Made P → Slot P → β) : (heldAt l k f).length = users l k := by
  induction l with
  | nil => rfl
  | cons m l ih => by_cases h : ∃ j, m.key j = k <;> simp_all [heldAt, users]
theorem mem_heldAt {β : Type} {l : List (Made P)} {m} (hm : m ∈ l) (inj : Injective m.key) (j) (f : Made P → Slot P → β) :
    f m j ∈ heldAt l (m.key j) f :=
  List.mem_filterMap.2 ⟨m, hm, by rw [dif_pos ⟨j, rfl⟩, inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', m.key j' = m.key j))]⟩
theorem meet_le (ex : P.G.Exact) {ν : ℕ} {l : List (Made P)} (few : ¬ Crowded ν l) (inj : ∀ m ∈ l, Injective m.key) :
    mean (unif (Open P × P.S.Draws)) (fun x => ind (∃ m' ∈ l, Meets (made ω s w (plan, x) i c) m')) ≤ 2 * ν * keys P / 2 ^ 128 := by
  let κ (j : Slot P) := ω.2.2 (ω.1 (.salt s)) (num (addr P j))
  have len {β : Type} (k) (f : Made P → Slot P → β) : ((heldAt l k f).length : ℝ≥0∞) * (1 / 2 ^ 128) ≤ ν * (1 / 2 ^ 128) :=
    mul_le_mul_left (by rw [length_heldAt]; exact Nat.cast_le.2 (not_lt.1 fun c => few ⟨k, c⟩)) _
  have a := mean_exists_le (unif (Open P × P.S.Draws)) (fun j x => (made ω s w (plan, x) i c).arg j ∈ heldAt l (κ j) Made.arg)
    fun j => (mean_mem_le _ _ (arg_le ω s w plan i c ex j) _).trans (len ..)
  have b := mean_exists_le (unif (Open P × P.S.Draws))
    (fun p x => (made ω s w (plan, x) i c).node p ∈ heldAt l (κ (.inl p)) fun m => m.ans 0)
    fun p => (mean_mem_le _ _ (node_le ω s w plan i c p) _).trans (len ..)
  refine ((mean_ind_mono _ fun x _ => ?_).trans (mean_ind_or_le _ _ _)).trans ((add_le_add a b).trans ?_)
  · rintro ⟨m', hm, ⟨j, j', k, e⟩ | ⟨p, p', k, e⟩⟩
    · exact .inl ⟨j, by rw [e, show κ j = m'.key j' from (made_key ..).symm.trans k]; exact mem_heldAt hm (inj _ hm) j' _⟩
    · exact .inr ⟨p, by
        rw [e, show κ (.inl p) = m'.key (.inl p') from (made_key ..).symm.trans k]
        exact mem_heldAt hm (inj _ hm) (.inl p') fun m => m.ans 0⟩
  · have : card P.G.Inner ≤ keys P := card_Slot (P := P) ▸ Fintype.card_le_of_injective (Sum.inl : _ → Slot P) Sum.inl_injective
    rw [card_Slot]
    calc _ ≤ keys P * (ν * (1 / 2 ^ 128 : ℝ≥0∞)) + keys P * (ν * (1 / 2 ^ 128)) := by gcongr
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
/-- The message α has seldom been hashed before. -/
theorem alpha_le (D : Log (V P)) : mean (unif (Open P × P.S.Draws))
    (fun x => ind (∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.2.2.2.2.1 β))) ≤ D.length / 2 ^ 256 := by
  let f : (Σ z, V P z) → Fin 4 → P.G.K := fun e => match e.1 with | .inl (.second _ α _) => α | _ => 0
  have k : card P.G.K = 2 ^ 128 := (Fintype.card_congr P.toK.toEquiv).symm.trans card_Blk
  have := mean_mem_le (unif (Open P × P.S.Draws)) (fun x => (x.2.2.2.2.1 : Fin 4 → P.G.K)) (mean_shift_group _
    (fun t => (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <|
      (Equiv.addRight t).prodCongr (.refl _)) fun _ _ => rfl) (D.map f)
  refine (mean_ind_mono _ fun x _ ⟨e, he, h, β, a⟩ => List.mem_map.2 ⟨e, he, by simp only [f, a]⟩).trans (this.trans ?_)
  rw [List.length_map, Fintype.card_fun, k, Fintype.card_fin, mul_one_div]
  gcongr
  norm_num
end Vrf.Vole.Cipher
