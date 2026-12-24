import Vrf.Hash.Walk.Proof.Secrecy
/-! Public indices fail. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Function Vrf.Core Vrf.Tape
open scoped ENNReal
variable {X Msg : Type} {s : Shape} (e : Point s.k (Key s) Msg ↪ X) (target : Msg) {n : ℕ} (other : Fin n ↪ Msg)
theorem aims_limits {Q} (hQ : n = 0 ∨ s.k ≤ Q) : Limits s e (s.k * (n + 1) + 1) Q (aims s e target other) := fun pk => by
  have key (o : Call e → Bool) (a b : ℕ) (h₁ : ∀ x, (o (.inl x)).toNat ≤ a) (h₂ : Fin n → ∀ c, (o (.inr (.inl c))).toNat ≤ b)
      (h₃ : ∀ c, o (.inr (.inr c)) = false) : Law.Calls o (aims s e target other pk) (s.k * (a + (n * a + b)) + a) := by
    let C := Cost.calls (owner s e).Tests o
    have H (p) : C.le (call (R := (owner s e).Tests) (.inl (e p))) a := ⟨h₁ _, fun _ => trivial⟩
    refine C.bind (C.each fun j => C.bind (C.map _ (H _)) fun _ => C.bind (C.each fun _ => C.map _ (H _)) fun _ => ?_) fun _ =>
      C.bind (b := 0) (H _) fun _ => C.map _ ⟨by simp [h₃], fun _ => trivial⟩
    split
    · next ha => exact C.map _ ⟨h₂ ha.choose _, fun _ => trivial⟩
    · trivial
  refine ⟨Law.calls_mono (key _ 1 0 (fun _ => le_rfl) (fun _ _ => le_rfl) fun _ => rfl) (le_of_eq (by ring)), ?_⟩
  rcases hQ with rfl | hQ
  · exact Law.calls_mono (key _ 0 0 (fun _ => le_rfl) Fin.elim0 fun _ => rfl) (by simp)
  · exact Law.calls_mono (key _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) fun _ => rfl) (by simpa)

/-- A run that hashes, and asks for proofs of other inputs. -/
def Quiet (l : Record e) : Prop := ∀ x ∈ l, (∃ y, x.1 = .inl y) ∨ ∃ m, m ≠ target ∧ x.1 = .inr (.inl (.act (.prove 0 m ())))
def quiet (h : Host (owner s e).Tests) : Sim (Prog (Call e) (owner s e).Tests) Id where
  rel p a := ∀ l, Quiet e target l → ∃ l', Quiet e target l' ∧ run h p l = .pure (a, l')
  pure _ l q := ⟨l, q, rfl⟩
  bind := fun {_ _ p a f _} u v l q => by
    obtain ⟨l', q', u⟩ := u l q
    obtain ⟨l'', q'', v⟩ := v a l' q'
    exact ⟨l'', q'', by rw [run, lawWith_seq, show lawWith _ p l = _ from u, PMF.pure_bind]; exact v⟩
theorem Quiet.fresh {l : Record e} (q : Quiet e target l) : asked e l = ∅ ∧ System.Fresh (log e l) (0, target) := by
  have : asked e l = ∅ ∧ ∀ c ∈ log e l, ∃ m, m ≠ target ∧ c.1 = .act (.prove 0 m ()) := by
    induction l with
    | nil => exact ⟨rfl, nofun⟩
    | cons x l ih =>
      have ih := ih fun y hy => q y (List.mem_cons_of_mem _ hy)
      obtain ⟨x, r⟩ := x
      rcases q _ List.mem_cons_self with ⟨y, rfl⟩ | ⟨m, hm, rfl⟩
      exacts [ih, ⟨ih.1, fun c hc => (List.mem_cons.1 hc).elim (fun a => ⟨m, hm, a ▸ rfl⟩) (ih.2 c)⟩]
  have act {a u} (h : (a, u) ∈ System.acts (log e l)) : ∃ m, m ≠ target ∧ a = .prove 0 m () := by
    obtain ⟨⟨c, r⟩, hc, h⟩ := List.mem_filterMap.1 h
    obtain ⟨m, hm, rfl⟩ := this.2 _ hc
    cases h; exact ⟨m, hm, rfl⟩
  refine ⟨this.1, ?_, fun r h => by obtain ⟨_, -, a⟩ := this.2 _ h; cases a⟩
  rintro ⟨l', u, ⟨l'', v, -⟩ | ⟨m, a, v, rfl | h⟩⟩
  · obtain ⟨_, -, a⟩ := act (u.subset (v.subset List.mem_cons_self)); cases a
  · obtain ⟨_, hm, a⟩ := act (u.subset v); cases a; exact hm rfl
  · exact h

variable (ω : World s X Msg)
def found (j : Fin s.k) : Half := if ∃ a, ω.idx (other a) j = ω.idx target j then ω.met target j else 0
theorem run_aims (hs : ¬ s.hides ∨ s.h = 0) (ht : target ∉ Set.range other) (U b) :
    mean (run (real e ω U b) (aims s e target other fun _ => ω.pk e) []) (verdict e) =
      ind ((if b then ω.O target else U (0, target)) = ω.H e (.output (ω.pk e) target (found target other ω))) := by
  let S := quiet e target (real e ω U b)
  have one (x : Call e) (r) (hr : ∀ l, real e ω U b l x = r) (hx : ∀ l, Quiet e target l → Quiet e target (⟨x, r⟩ :: l)) :
      S.rel (call (R := (owner s e).Tests) x) r := fun l q => ⟨_, hx l q, by rw [call, run_ask, hr]; rfl⟩
  have H (p) : S.rel (call (R := (owner s e).Tests) (.inl (e p))) (ω.H e p) :=
    one _ _ (fun _ => rfl) fun l q x hx => (List.mem_cons.1 hx).elim (fun a => .inl ⟨e p, a ▸ rfl⟩) (q x)
  have idx (m j) : indexI s (ω.H e) (ω.pk e) m j 0 = ω.idx m j := by
    rcases hs with hs | hs
    · rw [← ω.index_eq e]; simp only [indexI, index, hs, Bool.false_eq_true, if_false]
    · have (i : s.Idx) : (i : ℕ) = 0 := by have := i.2; simp only [hs] at this; omega
      exact Fin.ext ((this _).trans (this _).symm)
  have all : S.rel (each s.k fun j => do
      let i ← index s (fun p => call (R := (owner s e).Tests) (.inl (e p))) (ω.pk e) target j 0
      let l ← each n fun a => index s (fun p => call (R := (owner s e).Tests) (.inl (e p))) (ω.pk e) (other a) j 0
      if ha : ∃ a, l a = i then
        (fun r => r.1.elim 0 fun π => (π j).1) <$> call (R := (owner s e).Tests) (.inr (.inl (.act (.prove 0 (other ha.choose) ()))))
      else pure 0) (found target other ω) := by
    rw [← each_id (found target other ω)]
    refine S.each fun j l q => ?_
    obtain ⟨l₁, q₁, u₁⟩ := sim_index s S H (ω.pk e) target j 0 l q
    obtain ⟨l₂, q₂, u₂⟩ := (S.each fun a => sim_index s S H (ω.pk e) (other a) j 0) l₁ q₁
    simp only [each_id, show ∀ m, index (M := Id) s (ω.H e) (ω.pk e) m j 0 = _ from (idx · j)] at u₁ u₂
    simp only [run, lawWith_seq] at u₁ u₂ ⊢
    rw [u₁, PMF.pure_bind, u₂, PMF.pure_bind]
    simp only [found]
    by_cases ha : ∃ a, ω.idx (other a) j = ω.idx target j
    · rw [dif_pos ha, if_pos ha]
      obtain ⟨l₃, q₃, u₃⟩ := S.map (fun r => r.1.elim 0 fun π => (π j).1) (one (.inr (.inl (.act (.prove 0 (other ha.choose) ()))))
        (some (ω.proof e (other ha.choose)), ()) (fun _ => rfl) fun l q x hx => (List.mem_cons.1 hx).elim
          (fun a => .inr ⟨other ha.choose, fun b => ht ⟨_, b⟩, a ▸ rfl⟩) (q x)) l₂ q₂
      exact ⟨l₃, q₃, u₃.trans (congrArg (fun z => PMF.pure (z, l₃))
        (show ω.met (other ha.choose) j = ω.met target j by simp only [World.met, ha.choose_spec]))⟩
    · rw [dif_neg ha, if_neg ha]; exact ⟨l₂, q₂, rfl⟩
  obtain ⟨l₁, q₁, u₁⟩ := all [] nofun
  obtain ⟨l₂, q₂, u₂⟩ := H (.output (ω.pk e) target (found target other ω)) l₁ q₁
  simp only [run, aims, lawWith_seq] at u₁ u₂ ⊢
  rw [u₁, PMF.pure_bind, u₂, PMF.pure_bind]
  rw [lawWith_map, lawWith_call, PMF.pure_map, mean_pure]
  refine ind_congr ⟨fun a => Option.some.inj a.1, fun a => ⟨congrArg some a, fun c hc => ?_⟩⟩
  have := q₂.fresh
  obtain rfl : c = (0, target) := by simpa [asked, this.1] using hc
  exact this.2

theorem mean_miss [Fintype Msg] (ht : target ∉ Set.range other) (j : Fin s.k) :
    mean (unif (Fin s.k × Msg → Node)) (fun I => ind (∀ a, pos s.h (I (j, other a)) ≠ pos s.h (I (j, target)))) =
      ((2 ^ s.h - 1 : ℕ) / (2 ^ s.h : ℕ)) ^ n := by
  have inj : Injective fun a => (j, other a) := fun _ _ h => other.injective (Prod.mk.inj h).2
  rw [mean_program (fun _ _ a => (j, other a)) (fun _ a => (j, other a)) (fun _ _ => inj) fun _ _ => rfl]
  simp only [show ∀ v I a, extend _ v I (j, other a) = v a from fun v I a => inj.extend_apply v I a,
    show ∀ v I, extend (fun a => (j, other a)) v I (j, target) = I (j, target) from fun v I =>
      extend_apply' _ _ _ fun ⟨a, h⟩ => ht ⟨a, (Prod.mk.inj h).2⟩]
  refine (congrArg _ (funext fun I => ?_)).trans (mean_const ..)
  rw [← mean_misses n (pos s.h (I (j, target))), ← mean_comp (pos_unif s j.pos)]; rfl

theorem aims_no [Fintype X] [Fintype Msg] (hs : ¬ s.hides ∨ s.h = 0) (ht : target ∉ Set.range other) :
    (rom X).Pr (((owner s e).test (μ e) false).run (aims s e target other) ()) ≤ 1 / 2 ^ 256 := by
  have no : (rom X).law (((owner s e).test (μ e) false).run (aims s e target other) ()) True ≤ (2 ^ 256)⁻¹ := by
    rw [test_eq]; simp only [run_aims e target other _ hs ht]
    unfold whole; iterate 7 refine mean_le _ fun _ _ => ?_
    rw [mean_update (0, target)]
    simp only [Bool.false_eq_true, if_false, update_self, mean_const, mean_ind_eq, unif_apply]
    simp; norm_num
  simpa [Env.Pr] using ENNReal.toReal_mono (by simp) no
theorem aims_wins [Finite X] (hs : ¬ s.hides ∨ s.h = 0) (ht : target ∉ Set.range other) :
    1 - s.k * (1 - 1 / 2 ^ s.h) ^ n - 1 / 2 ^ 256 ≤ advantage s e (aims s e target other) := by
  refine le_trans ?_ (le_abs_self _)
  have := Fintype.ofFinite X
  have := finiteMsg e
  let c : ℝ≥0∞ := s.k * ((2 ^ s.h - 1 : ℕ) / (2 ^ s.h : ℕ)) ^ n
  have yes : 1 ≤ (rom X).law (((owner s e).test (μ e) true).run (aims s e target other) ()) True + c := by
    rw [test_eq]
    refine le_trans ?_ (add_le_add_right (whole_index e (F := fun ω _ => ind (∃ j ∈ Finset.univ, ∀ a, ω.idx (other a) j ≠ ω.idx target j))
      fun ω U => (mean_ind_exists_le ..).trans_eq ?_) _)
    · rw [← whole_add]
      refine le_trans (by simp [whole]) (whole_mono e (F := fun _ _ => 1) fun ω U => ?_)
      rw [run_aims e target other ω hs ht]
      by_cases h : ∃ j ∈ Finset.univ, ∀ a, ω.idx (other a) j ≠ ω.idx target j
      · rw [ind_pos h]; exact le_add_self
      · rw [show found target other ω = ω.met target from funext fun j => if_pos (by simpa using fun a => h ⟨j, Finset.mem_univ _, a⟩)]
        exact (ind_pos (ω.hash_pt e (.inr (.inr target))).symm).ge.trans le_self_add
    · simp only [World.idx, mean_miss target other ht]; simp [c]
  have hc : c.toReal = s.k * (1 - 1 / 2 ^ s.h) ^ n := by
    simp only [c, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_pred (Nat.two_pow_pos _)]
    congr 2; push_cast; field_simp
  have a := toReal_le_add (PMF.apply_ne_top _ _) (by simp only [c]; finiteness) yes
  rw [hc, ENNReal.toReal_one] at a
  exact (sub_le_sub (sub_le_iff_le_add.2 a) (aims_no e target other hs ht) : _)
theorem publicFails : PublicFails := fun _ _ _ _ e target _ other hs ht =>
  ⟨aims_limits e target other (.inr le_rfl), aims_wins e target other (.inl hs) ht⟩
end Vrf.Hash.Walk
