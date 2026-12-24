import Vrf.Symmetric.AesMode.Proof.Record
/-! # The chance of a right guess on a fixed hash, away from collisions of hash values -/
noncomputable section
namespace Vrf.Symmetric.AesMode.Setting
open Classical Common Vrf.Core Function Vrf.Tape Finset
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {C : Setting} (g : C.PK × C.In → C.A × C.X) (pk : C.PK) (ω : C.Tp)

/-- A guess at an input that had not been requested is right, and the input is requested later. -/
def Won (l : Rec C.Rep) : Prop := ∃ x y l', ⟨.inr (.act (.inr (x, y))), ()⟩ :: l' <:+ l ∧ ¬ asked l' x ∧ asked l x ∧
  val g pk ω x = y
/-- Two requested inputs have one hash value. -/
def Twin (l : Rec C.Rep) : Prop := ∃ x x', x ≠ x' ∧ asked l x ∧ asked l x' ∧ g (pk, x) = g (pk, x')
/-- Three requested inputs with different hash values share a cipher key. -/
def Triple (l : Rec C.Rep) : Prop := ∃ x : Fin 3 → C.In, (∀ i, asked l (x i)) ∧ (∀ i, (g (pk, x i)).1 = (g (pk, x 0)).1) ∧
  Injective fun i => (g (pk, x i)).2
def Ok (u : ℕ) (l : Rec C.Rep) : Prop := (∀ a, load (Vs g pk l) a ≤ 2) ∧ (Qs l).length ≤ u
/-- The call tests the clean key, or guesses the value at an unknown entry. -/
def Bad (u : ℕ) (l : Rec C.Rep) (x : C.Msg) : Prop := Ok g pk u l ∧ match x with
  | .inr (.act (.inr z)) => (∀ e ∈ known (Qs l).toFinset (Vs g pk l) ω.1, e.1 = .inl (g (pk, z.1)).1 → e.2.1 ≠ (g (pk, z.1)).2 + ω.1) ∧
      ω.2 (.inl (g (pk, z.1)).1) ((g (pk, z.1)).2 + ω.1) = z.2 + ω.1
  | x => Clean (Qs l).toFinset (Vs g pk l) ω.1 ∧ ω.1 ∈ tests g pk l x
variable {g pk ω}
theorem mem_Vs {l : Rec C.Rep} {v} (f : Fits (host g pk ω) l) : v ∈ Vs g pk l ↔
    (∃ x, asked l x ∧ v = (.inl (g (pk, x)).1, (g (pk, x)).2, val g pk ω x)) ∨ v ∈ pub pk := by
  simp only [Vs, List.mem_toFinset, List.mem_append, List.mem_filterMap]
  refine or_congr_left ⟨fun ⟨e, he, k⟩ => ?_, fun ⟨x, ⟨r, hr⟩, k⟩ => ⟨_, hr, ?_⟩⟩
  · have := (fits_all g pk ω).1 f e he
    obtain ⟨c | (x | a | p), r⟩ := e <;> cases k
    exact ⟨x, ⟨r, he⟩, by rw [show r = _ from this]; rfl⟩
  · rw [k, show r = _ from (fits_all g pk ω).1 f _ hr]; rfl
theorem load_le {l : Rec C.Rep} (f : Fits (host g pk ω) l) (t : ¬ Triple g pk l) (a) : load (Vs g pk l) a ≤ 2 := by
  by_contra h
  obtain ⟨v₀, h₀, v₁, h₁, v₂, h₂, n₁, n₂, n₃⟩ := two_lt_card.1 (not_le.1 h)
  rcases a with a | a
  · have k {v} (hv : v ∈ (Vs g pk l).filter (·.1 = .inl a)) :
        ∃ x, asked l x ∧ (g (pk, x)).1 = a ∧ v = (.inl a, (g (pk, x)).2, at' ω (.inl a) (g (pk, x)).2) := by
      obtain ⟨hv, e⟩ := mem_filter.1 hv
      rcases (mem_Vs f).1 hv with ⟨x, hx, rfl⟩ | hv
      · obtain rfl := Sum.inl.inj e; exact ⟨x, hx, rfl, rfl⟩
      · simp only [pub, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> cases e
    obtain ⟨x₀, a₀, b₀, rfl⟩ := k h₀; obtain ⟨x₁, a₁, b₁, rfl⟩ := k h₁; obtain ⟨x₂, a₂, b₂, rfl⟩ := k h₂
    refine t ⟨![x₀, x₁, x₂], fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> simp [*], fun i j e => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · refine h ((card_le_card (t := (pub pk).toFinset) fun v hv => ?_).trans (List.toFinset_card_le _))
    obtain ⟨hv, e⟩ := mem_filter.1 hv
    rcases (mem_Vs f).1 hv with ⟨x, hx, rfl⟩ | hv
    · cases e
    · exact List.mem_toFinset.2 hv
theorem Ok.mono {u} {l l' : Rec C.Rep} (h : Ok g pk u l) (s : l' <:+ l) : Ok g pk u l' :=
  ⟨fun a => (load_mono (Vs_mono g pk s) a).trans (h.1 a), (s.sublist.filterMap _).length_le.trans h.2⟩
theorem Ok.pairs {u} {l : Rec C.Rep} (h : Ok g pk u l) : 2 * ∑ e ∈ (Qs l).toFinset, load (Vs g pk l) e.1 ≤ 4 * u + 2 := by
  have := (sum_le_card_nsmul (Qs l).toFinset _ 2 fun e _ => h.1 e.1).trans
    (Nat.mul_le_mul_right 2 ((List.toFinset_card_le _).trans h.2))
  omega
theorem Ok.spent {u n} {l : Rec C.Rep} (h : Ok g pk u l) (c : l.countP (C.guesses ·.1) ≤ n) : spent g pk l ≤ 2 * u + n := by
  have := List.sum_le_card_nsmul ((Qs l).map fun q => load (Vs g pk l) q.1) 2 fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact h.1 _
  have := h.2
  simp only [List.length_map, smul_eq_mul] at *
  unfold Setting.spent; omega
/-- On a record that some tape fits, the tapes that fit are those that agree with the entries. -/
theorem on_record {l : Rec C.Rep} (P : C.Tp → Prop) (c : ℝ≥0∞)
    (h : mean (unif C.X) (fun k => mean (unif _) fun E => ind (Agree (known (Qs l).toFinset (Vs g pk l) k) E ∧ P (k, E))) ≤
      c * mean (unif C.X) fun k => mean (unif _) fun E => ind (Agree (known (Qs l).toFinset (Vs g pk l) k) E)) :
    mean (unif C.Tp) (fun ω => ind (keyOf ω pk.1 = pk.2 ∧ Fits (host g pk ω) l) * ind (P ω)) ≤
      c * mean (unif C.Tp) fun ω => ind (keyOf ω pk.1 = pk.2 ∧ Fits (host g pk ω) l) := by
  simp only [fits_iff, ← ind_and, mean_unif_prod]
  by_cases p : ∀ e ∈ l, plain g e
  · simpa only [eq_true p, true_and] using h
  · simp [eq_false p, ind_neg]
theorem bad_share {u} (hN : 4 * u + 2 < Fintype.card C.X) (l : Rec C.Rep) (x : C.Msg) :
    mean (unif C.Tp) (fun ω => ind (keyOf ω pk.1 = pk.2 ∧ Fits (host g pk ω) l) * ind (Bad g pk ω u l x)) ≤
      cost g pk l x * ((Fintype.card C.X - (4 * u + 2) : ℕ) : ℝ≥0∞)⁻¹ *
        mean (unif C.Tp) fun ω => ind (keyOf ω pk.1 = pk.2 ∧ Fits (host g pk ω) l) := by
  by_cases ok : Ok g pk u l
  swap
  · exact mean_le _ fun ω _ => by rw [ind_neg (p := Bad ..) fun h => ok h.1, mul_zero]; exact zero_le
  refine on_record (Bad g pk · u l x) _ ?_
  have keys := (share_keys _ _ (tests g pk l x) ok.pairs hN).trans
    (mul_le_mul_left (mul_le_mul_left (Nat.cast_le.2 (tests_le g pk l x)) _) _)
  rcases x with c | (x | (a | z) | p)
  · exact le_trans (mean_mono _ fun k _ => mean_mono _ fun E _ => ind_mono fun h => ⟨h.1, h.2.2⟩) keys
  · exact le_trans (mean_mono _ fun k _ => mean_mono _ fun E _ => ind_mono fun h => ⟨h.1, h.2.2⟩) keys
  · exact a.elim
  · rw [cost, Nat.cast_one, one_mul, ← mean_mul]
    refine mean_mono _ fun k _ => ?_
    by_cases n : ∀ e ∈ known (Qs l).toFinset (Vs g pk l) k, e.1 = .inl (g (pk, z.1)).1 → e.2.1 ≠ (g (pk, z.1)).2 + k
    · refine le_trans (mean_mono _ fun E _ => ind_mono fun h => ⟨h.1, h.2.2.2⟩)
        (share_value _ (.inl (g (pk, z.1)).1, (g (pk, z.1)).2 + k, z.2 + k) n ((load_known_le ..).trans ?_))
      have := (card_filter_le (Qs l).toFinset (·.1 = .inl (g (pk, z.1)).1)).trans ((List.toFinset_card_le _).trans ok.2)
      have := ok.1 (.inl (g (pk, z.1)).1)
      dsimp only [load] at *; omega
    · exact mean_le _ fun E _ => (ind_neg fun h => n h.2.2.1).le.trans zero_le
  · exact p.elim
theorem count_le {Q α : Type} {R : Q → Type} {o : Q → Bool} {h : Host R} {p : Prog Q R α} {n} (hp : Law.Calls o p n) :
    ∀ r ∈ (run h p []).support, r.2.countP (o ·.1) ≤ n := fun r hr => by
  have := lawWith_grows (μ := fun l : Rec R => ((l.countP (o ·.1) : ℕ) : ℕ∞)) (k := 1) (fun x l r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    cases e : o x <;> simp [e]) hp [] r hr
  simpa using this
theorem Qs_le (l : Rec C.Rep) : (Qs l).length ≤ l.countP (C.ciphers ·.1) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨(⟨a, _ | _, u⟩ | z) | c, r⟩ := e <;> rw [List.countP_cons]
    · exact Nat.succ_le_succ ih
    · exact Nat.succ_le_succ ih
    · exact ih
    · exact ih
/-- A win comes from a bad call, or from a clean key in the list. -/
theorem win_cases {u n} {l : Rec C.Rep} {w : List C.X} (k : keyOf ω pk.1 = pk.2) (f : Fits (host g pk ω) l) (ok : Ok g pk u l)
    (c : l.countP (C.guesses ·.1) ≤ n) (win : ω.1 ∈ w ∨ Won g pk ω l) (tw : ¬ Twin g pk l) :
    Ever (fun l x => Bad g pk ω u l x ∧ spent g pk l + cost g pk l x ≤ 2 * u + n) 0 l ∨
      (Ok g pk u l ∧ Clean (Qs l).toFinset (Vs g pk l) ω.1 ∧ ω.1 ∈ w.toFinset) := by
  have up {e l'} (s : e :: l' <:+ l) : Ok g pk u l' ∧ spent g pk l' + cost g pk l' e.1 ≤ 2 * u + n :=
    ⟨ok.mono ((List.suffix_cons _ _).trans s), (pay g pk l' e.1 e.2).trans ((spent_mono g pk s).trans (ok.spent c))⟩
  by_cases cl : Clean (Qs l).toFinset (Vs g pk l) ω.1
  swap
  · obtain ⟨e, l', s, r⟩ := first_touch g pk ω k f cl
    refine .inl (ever_iff.2 ⟨e, l', s, ⟨(up s).1, ?_⟩, (up s).2⟩)
    obtain ⟨c | (x | (a | z) | p), _⟩ := e
    · exact r
    · exact r
    · exact a.elim
    · exact (notMem_empty _ r.2).elim
    · exact p.elim
  rcases win with win | ⟨x, y, l', s, fr, later, e⟩
  · exact .inr ⟨ok, cl, List.mem_toFinset.2 win⟩
  have s' := (List.suffix_cons _ _).trans s
  have f' : Fits (host g pk ω) l' := (fits_all ..).2 fun e he => (fits_all ..).1 f e (s'.subset he)
  refine .inl (ever_iff.2 ⟨_, l', s, ⟨(up s).1, fun q hq k t => ?_, (at_iff ..).1 e.symm⟩, (up s).2⟩)
  rcases mem_union.1 hq with hq | hq
  · exact cl q (List.mem_toFinset.2 ((s'.sublist.filterMap _).subset (List.mem_toFinset.1 hq))) _
      ((mem_Vs f).2 (.inl ⟨x, later, rfl⟩)) k t
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
    rcases (mem_Vs f').1 hv with ⟨x', ⟨r, hr⟩, rfl⟩ | hv
    · exact tw ⟨x', x, fun e => fr ⟨r, e ▸ hr⟩, ⟨r, s'.subset hr⟩, later, Prod.ext (Sum.inl.inj k) (add_right_cancel t)⟩
    · simp only [pub, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> cases k
theorem mean_parts {Ω Y : Type} [Fintype Y] (μ : PMF Ω) (k : Ω → Y) (F : Ω → Y → ℝ≥0∞) :
    mean μ (fun ω => F ω (k ω)) = ∑ y, mean μ fun ω => ind (k ω = y) * F ω y := by
  rw [← mean_sum]
  refine mean_congr _ fun ω _ => ?_
  rw [sum_eq_single (k ω) (fun y _ e => by rw [ind_neg e.symm, zero_mul]) (by simp), ind_pos rfl, one_mul]
theorem win_le (g : C.PK × C.In → C.A × C.X) (s : C.Seed) {p : C.PK → Prog C.Msg C.Rep (List C.X)} {u n m}
    (hN : 4 * u + 2 < Fintype.card C.X) (hu : ∀ pk, Law.Calls C.ciphers (p pk) u) (hn : ∀ pk, Law.Calls C.guesses (p pk) n)
    (hm : ∀ pk, Leaves (·.length ≤ m) (p pk)) :
    mean (unif C.Tp) (fun ω => mean (run (host g (s, keyOf ω s) ω) (p (s, keyOf ω s)) []) fun r =>
      ind ((ω.1 ∈ r.1 ∨ Won g (s, keyOf ω s) ω r.2) ∧ ¬ Twin g (s, keyOf ω s) r.2 ∧ ¬ Triple g (s, keyOf ω s) r.2)) ≤
      (2 * u + n + m : ℕ) * ((Fintype.card C.X - (4 * u + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  set ε := ((Fintype.card C.X - (4 * u + 2) : ℕ) : ℝ≥0∞)⁻¹
  rw [mean_parts _ (keyOf · s) fun ω y => mean (run (host g (s, y) ω) (p (s, y)) []) fun r =>
      ind ((ω.1 ∈ r.1 ∨ Won g (s, y) ω r.2) ∧ ¬ Twin g (s, y) r.2 ∧ ¬ Triple g (s, y) r.2),
    ← mean_const (unif C.Tp) (_ * ε), mean_parts _ (keyOf · s) fun _ _ => _ * ε]
  refine sum_le_sum fun y _ => ?_
  have a := cost_from (unif C.Tp) (host g (s, y)) (keyOf · s = y) (Bad g (s, y) · u) (cost g (s, y)) (spent g (s, y)) ε
    (2 * u + n) (pay g _) (bad_share (pk := (s, y)) hN) (p (s, y)) []
  have b := views (unif C.Tp) (unif C.Tp) (host g (s, y)) (host g (s, y))
    (fun ω r => ind (keyOf ω s = y) * ind (r.1.length ≤ m ∧ Ok g (s, y) u r.2 ∧
      Clean (Qs r.2).toFinset (Vs g (s, y) r.2) ω.1 ∧ ω.1 ∈ r.1.toFinset))
    (fun ω _ => ind (keyOf ω s = y) * (m * ε)) (p (s, y)) fun w l _ => by
      have sw (ω) (z : ℝ≥0∞) : ind (Fits (host g (s, y) ω) l) * (ind (keyOf ω s = y) * z) =
          ind (keyOf ω s = y ∧ Fits (host g (s, y) ω) l) * z := by rw [ind_and]; ring
      simp only [sw]
      rw [mean_mul_const, mul_comm _ (_ * ε)]
      by_cases ok : w.length ≤ m ∧ Ok g (s, y) u l
      · refine on_record (pk := (s, y)) _ _ (le_trans (mean_mono _ fun k _ => mean_mono _ fun E _ =>
          ind_mono fun h => ⟨h.1, h.2.2.2⟩) ((share_keys _ _ w.toFinset ok.2.pairs hN).trans ?_))
        gcongr; exact (List.toFinset_card_le _).trans ok.1
      · exact mean_le _ fun ω _ => by rw [ind_neg (p := _ ∧ _ ∧ _) fun h => ok ⟨h.1, h.2.1⟩, mul_zero]; exact zero_le
  simp only [Fits, and_true, mean_mul, mean_const, List.length_nil] at a b
  refine le_trans (le_trans (mean_mono _ fun ω _ => ?_) (mean_add _ _ _).le) ((add_le_add a b).trans ?_)
  · rw [← mul_add, ← mean_add]
    by_cases k : keyOf ω s = y
    · refine mul_le_mul_right (mean_mono _ fun r hr => le_trans (ind_mono fun h => ?_) (ind_or_le _ _)) _
      have f := (mem_run hr trivial).2
      exact (win_cases (pk := (s, y)) k f ⟨load_le f h.2.2, (Qs_le _).trans (count_le (hu _) r hr)⟩ (count_le (hn _) r hr) h.1 h.2.1).imp_right
        fun c => ⟨lawWith_leaves (hm _) _ r hr, c⟩
    · simp [ind_neg k]
  · simp only [mean_mul_const]
    rw [mul_comm _ (mean _ _), ← mul_add, ← add_mul, ← Nat.cast_add]
    gcongr; omega
end Vrf.Symmetric.AesMode.Setting
