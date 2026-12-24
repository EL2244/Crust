import Vrf.Hash.KeyGen.Proof.Game
/-! # The attacker's chance, and its calls -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Core Vrf.Bounds Function
open scoped ENNReal
variable {P D α β : Type} {Y : P → Type} {S : Scheme P Y} {x : ℕ → S.In} {a : S.Aux} {ν : (x : P) → PMF (Y x)}
  {M : ℕ} [NeZero M] {shows : S.In → S.In → Prop} {C : Finset (Cand S)} {hC : C.Nonempty} {i : ℕ} {T T' : Table P Y}
  {Q K E v σ : ℕ} {dig : (x : P) → Y x → D} {t : Cand S} {ε : ℝ≥0∞} {N : ℕ}

omit [NeZero M] in
theorem Good.fresh {z : St S shows} (g : Good x a t K E v M i z T) (h : ∀ j < i, x j ≠ x i ∧ ¬ shows (x j) (x i)) :
    System.Fresh (S := owner S shows) z.2.2.2 ((0 : Fin 1), x i) := by
  have key : ∀ u ∈ System.acts (S := owner S shows) z.2.2.2, ∃ j < i, u.1 = .prove (0 : Fin 1) (x j) a := fun u hu => by
    obtain ⟨e, he, k⟩ := List.mem_filterMap.1 hu
    obtain ⟨j, hj, r, rfl⟩ := g.log e he
    exact ⟨j, hj, by cases k; rfl⟩
  refine ⟨fun ⟨l, hl, o⟩ => ?_, fun r hr => ?_⟩
  · rcases o with ⟨l', k, -⟩ | ⟨y, b, k, o⟩
    · obtain ⟨j, -, e⟩ := key _ (hl.subset (k.subset List.mem_cons_self)); cases e
    · obtain ⟨j, hj, e⟩ := key _ (hl.subset k); cases e
      exact o.elim (h j hj).1 (h j hj).2
  · obtain ⟨j, -, r, e⟩ := g.log _ hr; cases e
omit [NeZero M] in
theorem last_le {z : St S shows} (g : Good x a t K E v M i z T) (h : ∀ j < i, x j ≠ x i ∧ ¬ shows (x j) (x i)) (o : Option S.Out) :
    ex ν ((owner S shows).predicts 1 (o.toList.map (((0 : Fin 1), x i), ·)) z.2) T' (fun b _ => ind ¬b) ≤
      ex ν (guess S x t i) T' fun y _ => ind ¬(y ≠ none ∧ o = y) := by
  cases o with
  | none => exact (ind_le_one _).trans ((ex_const _).ge.trans (ex_mono fun y _ _ => (ind_pos fun c => c.1 c.2.symm).ge))
  | some o =>
    show ex ν ((_ <$> S.eval (z.2.1 (0 : Fin 1)) (z.2.2.1 (0 : Fin 1)).1 (x i)) >>= fun u => pure (u ∨ False)) T' _ ≤ _
    rw [g.pub, g.first, ex_bind, ex_map]
    exact ex_mono fun y _ _ => ind_mono fun n c => n (.inl ⟨g.fresh h, c.2.symm⟩)
theorem lose_eq [NeZero Q] (F : Prop → Table P Y → ℝ≥0∞) :
    ex ν (((owner S shows).game ((owner S shows).predicts 1)).run (attacker S x a ν M shows C hC Q) ()) T F =
    ex ν (noted S.keygen) T fun t T₀ => mean (unif (Fin Q)) fun i => ex ν (served S x a ν M shows C hC t i) T₀ fun z U =>
      ex ν (predict S x M z.1.1 i z.1.2) U fun r U' =>
        ex ν ((owner S shows).predicts 1 (r.2.1.toList.map (((0 : Fin 1), x i), ·)) z.2) U' F := by
  refine Eq.trans ?_ (ex_noted (F := fun k T₀ => mean (unif (Fin Q)) fun i => ex ν (served S x a ν M shows C hC (k, fun _ => none) i) T₀
    fun z U => ex ν (predict S x M z.1.1 i z.1.2) U fun r U' =>
      ex ν ((owner S shows).predicts 1 (r.2.1.toList.map (((0 : Fin 1), x i), ·)) z.2) U' F)).symm
  have e (k : S.PK × S.SK) : (Fin.cons k Fin.elim0 : Fin 1 → _) = fun _ => k := funext fun i => by fin_cases i; rfl
  simp only [Quantum.Code.run, System.game, ex_bind, ex_map, each, ex_pure, e]
  refine ex_congr fun k T₀ _ => congrArg (mean _) (funext fun i => ?_)
  show ex ν (Prog.serve _ (Prog.bind (learn S x a ν M shows C hC k.1 i) _) _) _ _ = _
  rw [Prog.serve_bind, ← Prog.bind_eq, ex_bind]
  refine ex_congr fun z U _ => ?_
  rw [Prog.bind_eq, Prog.serve_bind, serve_left, ← Prog.bind_eq, ex_bind, ex_map]
  rfl
theorem lose_le [NeZero Q] (hc : Complete S x a Q) (hb : CollisionBound S dig) (hn : Counts S a K E v) (hs : Sees S C σ)
    (hf : ∀ j i, j < i → i < Q → x j ≠ x i ∧ ¬ shows (x j) (x i)) (hε : Far ν dig ε)
    (hN : K + Q * (M * E + (E + v)) + ((Q + 1) * E + v) ≤ N) (h2 : N * (N * ε) ≤ 1 / 2) :
    ex ν (((owner S shows).game ((owner S shows).predicts 1)).run (attacker S x a ν M shows C hC Q) ()) (fun _ => none)
      (fun b _ => ind ¬b) ≤ .ofReal (σ * Real.log 2) / Q + (K + Q * E : ℕ) / M + 3 * (N * (N * ε)) := by
  rw [lose_eq]
  set c := Q * (M * E + (E + v))
  have Q0 : (Q : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne Q
  refine (ex_mono (G := fun _ T₀ => ind (Collides dig T₀) + (.ofReal (σ * Real.log 2) / Q + (K + Q * E : ℕ) / M +
    2 * (N * (N * ε)) + c * (N * ε))) fun t T₀ r => ?_).trans ?_
  · have s : (dom T₀).encard ≤ K := by simpa [dom_none] using r.size hn.1.noted ∅
    have l : Le t.2 T₀ := Reach.noted_le (a := t.1) r
    have ht : Real t := Reach.noted_self (a := t.1) r
    obtain ⟨H, f⟩ := exists_fits ν t.2
    have := rounds_le (M := M) (shows := shows) (C := C) (hC := hC) (κ := ind (Collides dig T₀) + c * (N * ε)) hc hb hn hε ht
      (mul_le_mul_left (by exact_mod_cast (le_add_self.trans hN)) _) h2 hN l s (fun i hi =>
        ex_coll hε ((asks_served hn).mono (Nat.mul_le_mul_right _ hi)) ((add_le_add_left s _).trans (by
          exact_mod_cast le_self_add.trans hN))) Q le_rfl
    refine (mean_mono (g' := fun i : Fin Q => ex ν (served S x a ν M shows C hC t i) T₀ (wrong x ν M t i)) _ fun i _ =>
      ex_mono fun z U g => ex_mono fun r U' _ => last_le (reach_served hn l s g) (fun j hj => hf j i hj i.2) _).trans ?_
    rw [mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range
      (fun i => ex ν (served S x a ν M shows C hC t i) T₀ (wrong x ν M t i))]
    refine (ENNReal.div_le_div_right ((le_self_add.trans this).trans
      (add_le_add_left (nl_uniform C hC (hs.1 H t (Reach.can ht f)) hs.2) _)) _).trans (le_of_eq ?_)
    rw [ENNReal.add_div, mul_comm (Q : ℝ≥0∞), ENNReal.mul_div_cancel_right Q0 (by simp)]; ring
  · rw [ex_add_const]
    have := ex_coll (T := fun _ => none) (W := N) hε hn.1.noted (by
      rw [dom_none, Set.encard_empty, zero_add]; exact_mod_cast le_self_add.trans (le_self_add.trans hN))
    rw [ind_neg (by rintro ⟨_, _, _, _, -, e, -⟩; cases e), zero_add] at this
    have k : (K : ℝ≥0∞) * (N * ε) + c * (N * ε) ≤ N * (N * ε) := by
      rw [← add_mul]; exact mul_le_mul_left (by exact_mod_cast le_self_add.trans hN) _
    calc _ ≤ (K * (N * ε) + c * (N * ε)) + (.ofReal (σ * Real.log 2) / Q + (K + Q * E : ℕ) / M + 2 * (N * (N * ε))) :=
          (add_le_add_left this _).trans (le_of_eq (by ring))
      _ ≤ _ := (add_le_add_left k _).trans (le_of_eq (by ring))

theorem calls_left {Q' : Type} {R' : Q' → Type} {p : Prog P Y α} {n} (h : Asks p n) :
    (left (R' := R') p).Calls Sum.isLeft n ∧ (left (R' := R') p).Calls Sum.isRight 0 := by
  have h1 := Prog.Calls.via (g := fun z => call (R := Two Y R') (.inl z)) (k := 1) (o' := Sum.isLeft) (fun z => .call_one _) h
  have h2 := Prog.Calls.via (g := fun z => call (R := Two Y R') (.inl z)) (k := 0) (o' := Sum.isRight)
    (fun z => .call_zero rfl _) h
  rw [one_mul] at h1; rw [zero_mul] at h2; exact ⟨h1, h2⟩
theorem calls_learn (hn : Counts S a K E v) (pk) (i : ℕ) : (learn S x a ν M shows C hC pk i).Calls Sum.isLeft (i * (M * E + v)) ∧
    (learn S x a ν M shows C hC pk i).Calls Sum.isRight i := by
  induction i with
  | zero => exact ⟨trivial, trivial⟩
  | succ i ih =>
    refine ⟨ih.1.bind_le (b := M * E + (0 + (v + 0))) (fun s => (calls_left (asks_predict hn.guess)).1.bind fun r =>
      Prog.Calls.bind (a := 0) ⟨le_rfl, fun _ => trivial⟩ fun π => (calls_left (asks_check hn ..)).1.bind fun _ => trivial)
      (by rw [Nat.succ_mul]; omega), ih.2.bind_le (b := 0 + (1 + (0 + 0))) (fun s => (calls_left (asks_predict hn.guess)).2.bind
      fun r => Prog.Calls.bind (a := 1) ⟨le_rfl, fun _ => trivial⟩ fun π => (calls_left (asks_check hn ..)).2.bind fun _ => trivial)
      le_rfl⟩
end Vrf.Hash.KeyGen
