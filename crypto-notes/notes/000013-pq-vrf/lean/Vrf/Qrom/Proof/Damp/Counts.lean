import Vrf.Qrom.Proof.Damp.Base
/-! # The grid, the finder's counts, and its chances on fixed tables -/
noncomputable section
namespace Vrf.Qrom.Damp
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture Quantum.Phases
open Quantum.Textbook (M M_op M_shift pr pr_nonneg measure_keeps)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem log_nonneg (d : ℕ) : 0 ≤ Real.log d := Real.log_natCast_nonneg d
theorem cells {d J : ℕ} (hJ : Real.log d ≤ J) : J * (Real.log d / J) = Real.log d := by
  rcases J.eq_zero_or_pos with rfl | p
  · simpa using le_antisymm (log_nonneg d) (by simpa using hJ)
  · field_simp
theorem grid_holds : Grid := by
  intro d J hJ
  have l := log_nonneg d
  have s : 0 ≤ Real.log d / J := by positivity
  have t : ∑' j : Bool ⊕ Fin J, Sum.elim (fun _ => 1) (fun _ => ENNReal.ofReal (Real.log d / J)) j = .ofReal (2 + Real.log d) := by
    rw [tsum_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast J, ← ENNReal.ofReal_mul J.cast_nonneg, cells hJ, ENNReal.ofReal_add zero_le_two l]; simp
  refine ⟨fun b => ?_, fun j => ?_⟩ <;> rw [grid, PMF.normalize_apply, t, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  · simp
  · rw [Sum.elim_inr, ENNReal.toReal_ofReal s]; rfl

variable {h : Bool → (x : Q) → σ → Prog G RG (R x × σ)} {o : Q → Bool}
theorem caps_damp {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s b, ok f → ok' (Prod.fst <$> f.serve (h b) s)) (s) : (damp h o p t s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    refine caps_after_none fun r => ?_
    split_ifs
    · refine caps_after_none fun r' => ?_
      split_ifs
      · exact ih r.1 (ht.2 r.1) r.2
      · trivial
    · exact ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨Unrolled.widen_keeps apart ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨by convert turn_keeps h0 h1, fun _ => ⟨fun xb => hok _ s xb.2 (ht.1 xb.1), ht.2.1, ht.2.2.1, by convert turn_keeps h0 h1,
      fun _ => ⟨Weak.trial_keeps le_rfl zero_le_one _, fun i => ?_⟩⟩⟩
    match i with
    | 0 => exact ih ht.2.2.2 s
    | 1 => exact ⟨measure_keeps, fun _ => caps_after_none fun _ => trivial⟩
theorem plain_any {a mark : G → Bool} : ∀ {f : Prog G RG β} {k}, Law.Plain a f k → Law.Calls mark f k
  | .ret _, _, _ => trivial
  | .draw .., _, u => u.elim
  | .ask x _, k, u => ⟨by have := u.2.1; cases mark x <;> simp; omega,
      fun r => Law.calls_mono (plain_any (u.2.2 r)) (by cases mark x <;> simp)⟩
theorem host_calls {a mark : G → Bool} {k} (hp : ∀ b, Law.Pointwise o a k (h b)) (b x s) (ox : o x) : Law.Calls mark (h b x s) k := by
  obtain ⟨f, u, e⟩ := hp b x s ox
  rw [e, Law.map_eq]; exact calls_bind_add (b := 0) (plain_any u) fun _ => trivial
theorem plain_off {a mark : G → Bool} (off : ∀ y, mark y → ¬ a y) : ∀ {f : Prog G RG β} {k}, Law.Plain a f k → Law.Calls mark f 0
  | .ret _, _, _ => trivial
  | .draw .., _, u => u.elim
  | .ask x _, k, u => ⟨by simp [Bool.eq_false_iff.2 fun m => off x m u.1], fun r => by simpa using plain_off off (u.2.2 r)⟩
theorem host_off {a mark : G → Bool} {k} (off : ∀ y, mark y → ¬ a y) (hp : ∀ b, Law.Pointwise o a k (h b)) (b x s) (ox : o x) :
    Law.Calls mark (h b x s) 0 := by
  obtain ⟨f, u, e⟩ := hp b x s ox
  rw [e, Law.map_eq]; exact calls_bind_add (b := 0) (plain_off off u) fun _ => trivial
theorem calls_pick {mark : G → Bool} {k} (hp : ∀ b x s, o x → Law.Calls mark (h b x s) k) (s) :
    ∀ L : List Q, (∀ x ∈ L, o x) → Law.Calls mark (pick h s L) (2 * k * L.length)
  | [], _ => trivial
  | x :: L, hL => by
    have ox := hL x (by simp)
    refine Law.calls_mono (calls_bind_add (hp false x s ox) fun r => calls_bind_add (b := 2 * k * L.length)
      (hp true x s ox) fun r' => ?_) (by simp only [List.length_cons]; ring_nf; omega)
    split_ifs
    · exact calls_pick hp s L fun y hy => hL y (by simp [hy])
    · trivial
theorem points_length (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (n) :
    ((Finset.univ.filter fun z => (Fintype.equivFin (twin S).Basis z).castSucc = n).toList.flatMap (points l f)).length ≤ l.card := by
  have c : (Finset.univ.filter fun z => (Fintype.equivFin (twin S).Basis z).castSucc = n).toList.length ≤ 1 := by
    rw [Finset.length_toList, Finset.card_le_one]
    intro a ha b hb
    exact (Fintype.equivFin _).injective (Fin.castSucc_injective _ ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm))
  generalize Finset.toList _ = L at c
  match L, c with
  | [], _ => simp
  | [z], _ => simpa [points] using (List.length_filterMap_le _ _).trans (Finset.length_toList l).le
theorem calls_after {mark : G → Bool} {p : Prog G RG α} {f : α → Prog G RG σ} {k : α → Tree S G RG β} {N c : ℕ}
    (u : Law.Calls mark (p.bind f) N) (v : ∀ r m, Law.Calls mark (f r) m → Law.Calls mark (k r).skel (m + c)) :
    Law.Calls mark (after p k).skel (N + c) := by
  rw [skel_after]
  exact Law.calls_bind.2 (((Law.calls_bind.1 u).add c).imp fun r _ ⟨j, w, e⟩ => e ▸ v r j w)
theorem calls_damp' {mark : G → Bool} {k} (hp : ∀ b x s, o x → Law.Calls mark (h b x s) k) {c : Q → Bool}
    (oc : k = 0 ∨ ∀ x, o x → c x) (p : ℝ)
    {t : Tree S Q R α} {q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (s) {N} (u : Law.Calls mark (t.skel.serve (h false) s) N) :
    Law.Calls mark (damp h o p t s).skel (N + k * n + 2 * k * q) := by
  induction t generalizing s q d n N with
  | ret a => trivial
  | draw ω f ih => exact fun b hb => ih b (ht b hb) s (u b hb)
  | ask x f ih =>
    rw [damp, add_assoc]
    refine calls_after u fun r m v => ?_
    rw [← add_assoc]
    split_ifs with ox
    · have n1 : k + k * (n - (c x).toNat) ≤ k * n := by
        rcases oc with rfl | oc
        · simp
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by simpa [oc x ox] using ht.1)
          simp [oc x ox, mul_add, add_comm]
      rw [skel_after]
      refine Law.calls_mono (calls_bind_add (b := m + k * (n - (c x).toNat) + 2 * k * q) (hp true x s ox) fun r' => ?_) (by omega)
      split_ifs
      · exact ih r.1 (ht.2 r.1) r.2 v
      · trivial
    · exact Law.calls_mono (ih r.1 (ht.2 r.1) r.2 v) (by gcongr; omega)
  | act m op f ih => exact fun i hi => ih i (ht.2 i) s (u i hi)
  | layer l f t ih =>
    intro _ _ _ _ i _
    match i with
    | 0 => exact Law.calls_mono (ih ht.2.2.2 s u) (by gcongr; omega)
    | 1 =>
      intro j _
      refine (congrArg (Law.Calls mark · _) (skel_after _ _)).mpr ?_
      exact Law.calls_mono (calls_bind_add (b := 0) (calls_pick hp s _ (marked ht.1 _)) fun _ => trivial)
        (le_add_left (Nat.mul_le_mul_left _ ((points_length l f j).trans ht.2.1)))
theorem calls_damp {a mark : G → Bool} {k} (hp : ∀ b, Law.Pointwise o a k (h b)) {c : Q → Bool} (oc : ∀ x, o x → c x) (p : ℝ)
    {t : Tree S Q R α} {q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (s) {N} (u : Law.Calls mark (t.skel.serve (h false) s) N) :
    Law.Calls mark (damp h o p t s).skel (N + k * n + 2 * k * q) := calls_damp' (host_calls hp) (.inr oc) p ht s u

variable {I I' Q' α' : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ} {g' : Host L}
/-- The two hosts. -/
abbrev hosts (L : Layer I R α I' R' α') (g' : Host L) : Bool → Host L := fun b => if b then g' else L.host
theorem pointwise (hp : Law.Pointwise o (Sum.elim a fun _ => true) k L.host) (tw : Twin L g' o a k) (b : Bool) :
    Law.Pointwise o (Sum.elim a fun _ => true) k (hosts L g' b) := by cases b; exacts [hp, tw.1]
theorem mass_start (u : mass A.start = 1) : mass (copy false A.start) = 1 := (Unrolled.mass_beside apart _ _).trans u
theorem meets (F : A.Meets c (Law.Plain o · 1) q d n) (hp : Law.Pointwise o (Sum.elim a fun _ => true) k L.host) (tw : Twin L g' o a k)
    (D J) : (finder L A g' o D J).Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 :=
  ⟨mass_start F.1, fun _ _ _ => caps_after_none fun y => caps_damp (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) (F.2 y.1)
    (fun f s b u => served (pointwise hp tw b) f s u) y.2⟩
theorem counts : Counts := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h D J tw
  refine ⟨meets F.counts F.pointwise tw D J, fun oc mark N u j _ => ?_⟩
  rw [add_assoc]
  refine calls_after (S := twin A.S) u fun y m v => ?_
  rw [← add_assoc]; exact calls_damp (pointwise F.pointwise tw) oc _ (F.counts.2 y.1) y.2 v
theorem messages : Messages := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h D J mark N tw off u j _
  refine calls_after (S := twin A.S) (c := 0) u fun y m v => ?_
  simpa using calls_damp' (host_off off (pointwise F.pointwise tw)) (.inl rfl) _ (F.counts.2 y.1) y.2 v
theorem tables (F : Sits L E A o c a k q d n) (tw : Twin L g' o a k) (g) :
    Tables (S := A.S) (tab E g) (sure E g) (hosts L g') o where
  sure b x s e ox := by
    obtain ⟨f, u, ef⟩ := pointwise F.pointwise tw b x s ox
    obtain ⟨r, er⟩ := lawWith_plain (still_tab E F.still g) u e
    exact ⟨r, by rw [ef, lawWith_map, er, PMF.pure_map]⟩
  same := tw.2
  value f f' e u := by simp only [sure, u]
/-- The finder's chances on tables, from the runs at the passes of the grid. -/
theorem at_finder (F : Sits L E A o c a k q d n) (tw : Twin L g' o a k) (D J) (w : Bool → ℝ≥0∞) (g e) :
    Term.at E ⟨(finder L A g' o D J).shadow i, finds w⟩ g e = ∑' r, first L E i g e r * ∑ j, grid D J j *
      (w false * run (tab E g) (sure E g) (hosts L g') L.last (1 - 2 * Real.sigmoid (odds D J j)) stopped (A.tree r.1.1) r.1.2 A.start r.2 +
        w true * (.ofReal (1 - (1 - 2 * Real.sigmoid (odds D J j)) ^ 2) *
          wt (tab E g) (sure E g) (hosts L g') (1 - 2 * Real.sigmoid (odds D J j)) (A.tree r.1.1) r.1.2 A.start r.2)) := by
  refine (at_shadow E F.still ((meets F.counts F.pointwise tw D J).2 i) (mass_start F.counts.1) _ g e).trans ?_
  rw [wsum_fin]
  refine (fm_draw _ _ _ _ _ _ _).trans ((tsum_fintype _).trans (Finset.sum_congr rfl fun j _ => ?_))
  rw [wsum_mul]
  exact congrArg _ ((fm_after _ _ _ _ _ _ _).trans (tsum_congr fun r => congrArg _ (fm_damp L.last (tables F tw g)
    (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) w (F.counts.2 r.1.1) _ _ _)))
end Vrf.Qrom.Damp
