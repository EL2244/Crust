import Vrf.Transparency.Proof.Cascade.Foretold
/-! # The simulator of the cascade -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
open scoped ENNReal
variable {Q J α β σ τ : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}
  (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK) (sk : Fin N → S.SK)

/-! ## Counts -/
theorem calls_tell {o : _ → Bool} {w : ℕ} (st : ∀ a j u, Law.Calls (o ∘ .inl) (step asked tag k a j u) w)
    (t : ∀ e y, (o (.inr (.tell e y))).toNat ≤ w) (l) : Law.Calls o (tell asked tag k l) (w * N * l.length) := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    refine Hop.calls_le (calls_left.2 (calls_chain tag k st _ _ _)) (fun _ => Hop.calls_add (Hop.calls_call _ (t ..)) fun _ => ih) ?_
    have : w * (r.2.1 + 1) ≤ w * N := Nat.mul_le_mul_left w r.2.1.2
    rw [List.length_cons, mul_add _ _ 1, ← add_assoc, mul_one, add_comm (_ * _ * _)]; exact Nat.add_le_add_right this _
abbrev writes : ((Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J) ⊕ Extra (Cell S J) (Fin N × S.In) S.In → Bool := fun | .inl (.inl _) => false | _ => true
theorem calls_mid (p : Prog (Calls S N J) (Reply S N) α) (n m : ℕ) (t : Desk S.In N × List S.In)
    (hn : Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) p n) (hm : Law.Calls (· matches .hash _) p m) :
    Law.Calls writes (p.serve (mid asked tag k) t) (m + (n * (2 * N) + N * t.1.secret.length + (N - 1 - t.1.gen) * (t.2.length + n))) := by
  have st a j u : Law.Calls (writes ∘ .inl) (step asked tag k a j u) 1 :=
    ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩⟩
  have split (l : List (S.In × Fin N × S.In)) (P : _ → Prop) [DecidablePred P] : N * (l.filter (P ·)).length + N * (l.filter (¬ P ·)).length = N * l.length := by
    rw [← mul_add, List.length_eq_length_filter_add (l := l) (P ·)]; simp
  have tl l : Law.Calls writes (tell asked tag k l) (N * l.length) := by simpa using calls_tell tag k st (fun _ _ => le_rfl) l
  induction p generalizing n m t with
  | ret a => trivial
  | draw l p ih => exact fun x h => ih x _ _ t (hn x h) (hm x h)
  | ask c p ih =>
    have ih r t := ih r _ _ t (hn.2 r) (hm.2 r)
    have stay r := Law.calls_mono (ih r t) (show _ ≤ m + (n * (2 * N) + N * t.1.secret.length + (N - 1 - t.1.gen) * (t.2.length + n)) by
      gcongr <;> exact Nat.sub_le ..)
    have ch a x (j : ℕ) := calls_left (R' := Extra.Reply (Z := Cell S J) (E := Fin N × S.In) (Y := S.In)).2 (calls_chain tag k st a x j)
    have lt := t.1.gen.2
    have m1 := hm.1
    have n1 := hn.1
    change Law.Calls writes (mid asked tag k c t >>= _) _
    rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [mid, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero] at ih m1 n1 ⊢
    · exact ⟨Nat.zero_le _, fun r => ih r t⟩
    · exact ⟨m1.trans le_self_add, fun r => Law.calls_mono (ih r t) (by simp only [Bool.toNat_true]; omega)⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      split_ifs
      · exact stay _
      · rw [bind_map_left]
        refine Hop.calls_le (ch ..) (fun l => by
          simpa only [List.length_append, List.length_singleton] using ih (some (last x l)) ({ t.1 with named := x :: t.1.named }, t.2 ++ [last x l])) ?_
        simp only [Nat.add_sub_cancel, add_assoc, add_comm 1 n, add_mul]; omega
      · simp only [LawfulMonad.bind_assoc, bind_map_left]
        refine Hop.calls_le (ch ..) (fun _ => Hop.calls_add (Hop.calls_one _) fun y => by
          simpa only [List.length_append, List.length_singleton, List.length_cons] using
            ih (some y) ({ t.1 with named := x :: t.1.named, secret := (x, t.1.gen, y) :: t.1.secret }, t.2 ++ [y])) ?_
        simp only [Nat.add_sub_cancel, add_assoc, add_comm 1 n, add_mul, mul_add N, List.length_nil, zero_add]; omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      simp only [LawfulMonad.bind_assoc, bind_map_left]
      refine Hop.calls_le (tl _) (fun _ => Hop.calls_add (ch ..) fun _ => ih ..) ?_
      have := split t.1.secret (·.1 = x)
      have : (N - 1 - t.1.gen) * (t.2.length + n) ≤ (N - 1 - t.1.gen) * (t.2.length + (n + 1)) := by gcongr; omega
      simp only [Nat.add_sub_cancel, add_mul, ne_eq] at *; omega
    · split
      swap; · exact stay _
      rename_i h
      rw [bind_map_left]
      obtain ⟨c, l⟩ := calls_all tag k st (some a) ⟨_, h⟩ t.2
      refine calls_then (calls_left.2 c) (leaves_left l) (fun r e => by
        simpa only [List.length_map, e] using ih (some r) ({ t.1 with gen := ⟨_, h⟩, looked := [] }, r.map (·.1))) ?_
      obtain ⟨e, he⟩ : ∃ e, N - 1 - t.1.gen = e + 1 ∧ N - 1 - (t.1.gen + 1) = e := ⟨_, by omega, rfl⟩
      simp only [he.1, he.2, add_mul, mul_add, one_mul]; omega
    · split
      swap; · exact stay _
      simp only [LawfulMonad.bind_assoc, bind_map_left]
      refine Hop.calls_le (tl _) (fun _ => Hop.calls_add (n := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => ih ..) ?_
      have := split t.1.secret (·.2.1 = j)
      simp only [ne_eq] at *; omega
    · exact stay _

/-! ## The flag of the common server, read at the attacker's calls -/
abbrev feign := under (logged (asked := asked) (N := N) (J := J) μ g) (feigned asked tag μ k)
theorem flagged_free {p : Prog _ (Mid S N asked J) α} (h : Law.Calls (· matches .inr (.guess _)) p 0) (v w) :
    lawWith (flagged tag μ g k sk) p (v, w) = (lawWith (feign tag μ g k) p v).map fun r => (r.1, r.2, w) := by
  induction p generalizing v with
  | ret a => symm; exact PMF.pure_map ..
  | draw d p ih => exact (bind_congr_support _ fun b m => ih b (h b m) v).trans (PMF.map_bind ..).symm
  | ask c p ih =>
    have : ¬ Hits g k sk v.2.1 c := by
      rcases c with c | z | e | ⟨e, y⟩
      exacts [id, absurd h.1 (Nat.not_succ_le_zero 0), id, id]
    simp only [lawWith, flagged, this, or_false, PMF.bind_map, PMF.map_bind, comp_def]
    exact congrArg _ (funext fun r => ih r.1 (Law.calls_mono (h.2 r.1) (Nat.sub_le ..)) r.2)
theorem mid_free (c : Calls S N J) (h : ∀ z, c ≠ .hash z) (t) : Law.Calls (· matches .inr (.guess _)) (mid asked tag k c t) 0 := by
  have l {α : Type} (p : Prog _ (Below S N asked J) α) : Law.Calls (· matches .inr (.guess _))
      (left (R' := Extra.Reply (Z := Cell S J) (E := Fin N × S.In) (Y := S.In)) p) 0 := calls_left.2 (Many.calls_off (fun _ => rfl) _ _)
  have tl l : Law.Calls (· matches .inr (.guess _)) (tell asked tag k l) 0 := by
    simpa using calls_tell tag k (w := 0) (fun _ _ _ => Many.calls_off (fun _ => rfl) _ _) (fun _ _ => le_rfl) l
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [mid]
  all_goals try split_ifs
  on_goal 2 => exact absurd rfl (h z)
  all_goals first | trivial | exact Law.calls_map.2 (l _) | exact Hop.calls_add (m := 0) (tl _) fun _ => Law.calls_map.2 (l _) |
    exact Hop.calls_add (m := 0) (l _) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem flag_eq (p : Prog (Calls S N J) (Reply S N) α) (t set s P) :
    mean (lawWith (under (flagged (asked := asked) tag μ g k sk) (mid asked tag k)) p (t, (set, s, P), False)) (fun r => ind r.2.2.2) =
      mean (lawWith (ro fun _ => μ) (p.serve (flags g k sk (midHost tag μ g k)) ((t, set), s, fun _ => False)) P)
        fun r => ind (∃ j, r.1.2.2.2 j) := by
  rw [mean_lawWith_serve]
  rw [show False = ∃ _ : Fin N, False by simp only [exists_false]]
  refine (congrArg (mean · _) (lawWith_abs (fun u : (((Desk S.In N × List S.In) × _) × _ × (Fin N → Prop)) × _ =>
    (u.1.1.1, (u.1.1.2, u.1.2.1, u.2), ∃ j, u.1.2.2 j)) ?_ p (((t, set), s, fun _ => False), P)).symm).trans ((mean_map ..).trans (by simp only [exists_false]; rfl))
  rintro c ⟨⟨⟨t, set⟩, s, w⟩, P⟩
  by_cases q : ∃ z, c = .hash z
  · obtain ⟨z, rfl⟩ := q
    simp only [under, flags, nest, mid, flagged, Hits, lawWith_map, serve_map, serve_call, lawWith_call, lawWith_serve, PMF.map_comp, Call.hash.injEq,
      exists_eq_left', comp_def, exists_or]
    rfl
  have n (z) : c ≠ .hash z := fun e => q ⟨z, e⟩
  simp only [under, flags, nest, flagged_free tag μ g k sk (mid_free tag k c n t), lawWith_map, serve_map, lawWith_serve, PMF.map_comp, n,
    false_and, exists_false, or_false]
  rfl

/-! ## Both worlds at given keys -/
variable [NeZero N] (plain' : ∀ pk k x, NoDraw (S.eval pk k x)) (A : Attacker S N J)
abbrev simRun (p : Prog (Calls S N J) (Reply S N) α) (s : (Keys S N asked).State) := lawWith (logged μ g) (Prod.fst <$>
  (Prod.fst <$> p.serve leaks ⟨0, [], [], [], []⟩).serve (simulator asked tag μ k) ([], fun _ => none)) (s, fun _ => none)
/-- The chance of the flag of generation `j`, from given keys. -/
def toldAt (y : (Fin N → S.PK) × (Fin N → S.SK × S.SK)) (j : Fin N) : ℝ≥0∞ := mean (lawWith (ro fun _ => μ)
  ((((A y.1).serve leaks ⟨0, [], [], [], []⟩).serve (telling asked tag μ y.1) ([], fun _ => none)).serve (marked g y.1 fun j => (y.2 j).1)
    ((y.1, y.2, []), fun _ => False)) fun _ => none) fun r => ind (r.1.2.2 j)
include plain' in
theorem sim_at_keys {γ : ℝ≥0∞} (hγ : ∀ y, μ y ≤ γ) {h n : ℕ} (hh : Law.Calls (· matches .hash _) (A k) h)
    (hn : Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) (A k) n) (sk : Fin N → S.SK × S.SK) (ψ : Prop → Prop) :
    mean (lawWith (world tag μ g k (Keys S N asked).bare.host false) (run asked tag k false (plain A)) ((k, sk), fun _ => none))
      (fun r => ind (ψ r.1.1)) ≤ mean (simRun (asked := asked) tag μ g k (A k) (k, sk, [])) (fun r => ind (ψ r.1)) +
      ind (¬ Injective fun j => tag j (k j)) + ∑ j, toldAt (asked := asked) tag μ g A (k, sk) j + (h + 3 * n * N).choose 2 * γ := by
  by_cases inj : Injective fun j => tag j (k j)
  swap; · exact (mean_ind_le_one _ _).trans ((ind_pos inj).ge.trans (le_add_right (le_add_right le_add_self)))
  have held : Held k (fun j => (sk j).1) (bare ((k, sk, []) : (Keys S N asked).State)) := ⟨rfl, fun _ => rfl⟩
  let p := (A k).serve (mid asked tag k) (⟨0, [], [], [], []⟩, [])
  refine (real_le tag μ g k plain' A ψ _).trans ((shadow_abs tag μ g plain' p (u := (((k, sk, []), fun _ => none, []), False, False)) held
    fun r => ind (ψ r.1)).le.trans ((until_won tag μ g plain' p (φ := fun r => ind (ψ r.1)) (fun _ => ind_le_one _) held).trans (add_le_add ?_ ?_)))
  · rw [mean_add, add_right_comm]
    refine le_add_right (add_le_add ?_ ?_)
    · refine le_of_eq_of_le ?_ (le_simulated tag μ g k (A k) ψ _)
      rw [← mean_lawWith_serve (ψ := fun r => ind (ψ r.1.1)), ← lawWith_abs (h := flagged tag μ g k _) Prod.fst
        (fun c v => (PMF.map_comp ..).trans (PMF.map_id _)) p ((fun _ => none, (k, sk, []), fun _ => none), False), mean_map]
    · exact ((mean_lawWith_serve ..).trans (flag_eq ..)).trans_le
        (flags_le tag μ g k _ (A k) (v := (⟨0, [], [], [], []⟩, [], fun _ => none)) ⟨rfl, rfl, rfl, fun _ => id⟩)
  · refine le_trans (mean_mono _ fun r m => ind_mono fun d i => ?_) (shadow_birthday tag μ g hγ
      (Law.calls_mono (calls_mid tag k _ n h _ hn hh) ?_) _)
    · have f (e) : Fresh (S := Keys S N asked) [] e := ⟨fun ⟨_, s, o⟩ => by obtain rfl := List.suffix_nil.1 s; simp at o, by simp⟩
      exact ((lawWith_serve_inv (sound_mid plain' inj) _ ⟨held, fun _ h => absurd rfl h, fun e _ => f e, fun e _ n => absurd (f e) n,
        by simp, by simp, by simp, by simp, by simp⟩ r m).secret i).1 d
    · have : (N - 1 - (0 : Fin N)) * n ≤ n * N := by rw [mul_comm]; gcongr; omega
      simp only [List.length_nil, mul_zero, add_zero, zero_add]
      rw [show 3 * n * N = n * (2 * N) + n * N by ring]; omega

/-! ## The games -/
theorem fixed_simulated (win : (Keys S N asked).Goal α) (P : (Fin N → S.PK) → Prog (Calls S N J) (Reply S N) α) :
    fixed g (((Keys S N asked).game win).run (simulated asked tag μ P) ()) True = mean (fixed g (start (asked := asked))) fun y =>
      mean (simRun (asked := asked) tag μ g y.1 (P y.1) (y.1, y.2, [])) fun r => fixed g (win r.1 r.2.1) True := by
  rw [show ((Keys S N asked).game win).run (simulated asked tag μ P) () = start (asked := asked) >>= fun y =>
    (simulated asked tag μ P y.1).serve (Keys S N asked).host (y.1, y.2, []) >>= fun r => win r.1 r.2 from bind_map_left ..]
  simp only [fixed_seq, ← mean_ind_true, mean_bind, simulated, aside, fixed_aside_serve]
include plain' in
theorem told_le (total : ∀ pk k x, Leaves (· ≠ none) (S.eval pk k x)) (t) : mean (fixed g (start (asked := asked))) (toldAt (asked := asked) tag μ g A · t) ≤
    fixed g (((One S asked).guessing.game (One S asked).foretells).run (foreteller asked tag μ A t) ()) True := by
  have law := congrArg (mean · (toldAt (asked := asked) tag μ g A · t)) (Many.seat_law (U := users S N asked) t g pure)
  simp only [bind_pure, fixed_seq, mean_bind, fixed_pure, mean_pure] at law
  rw [show ((One S asked).guessing.game (One S asked).foretells).run (foreteller asked tag μ A t) () = (One S asked).start >>= fun y =>
    (foreteller asked tag μ A t y.1).serve (One S asked).guessing.host (y.1, y.2, []) >>= fun r => (One S asked).foretells r.1 r.2 from bind_map_left ..]
  simp only [fixed_seq, ← mean_ind_true, mean_bind, foreteller, serve_seq]
  refine law.ge.trans (mean_mono _ fun y _ => ?_)
  erw [Many.serve_left (f := call) (fun _ _ => rfl), via_self, Scheme.seat, Functor.map_map]
  conv_rhs => rw [fixed_map, mean_map]
  refine mean_mono _ fun z _ => ?_
  have := marked_le μ g plain' total t (u := (y.1, y.2, [])) (((A (update z.1 t (y.1 0))).serve leaks ⟨0, [], [], [], []⟩).serve
    (telling asked tag μ (update z.1 t (y.1 0))) ([], fun _ => none)) (z.2 t) ⟨rfl, fun _ => rfl⟩ (Many.seated (U := users S N asked) t y z).2.symm
  rw [(Many.seated (U := users S N asked) t y z).1] at this
  simp only [mean_ind_true]; exact this
omit [NeZero N] in
theorem pr_le_sum_add {ι : Type} [Fintype ι] {E : Env Q R} (hE : Quantum.Tabled E fun _ => true) (p : Prog Q R Prop) (p' : ι → Prog Q R Prop)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ g, fixed g p True ≤ ∑ i, fixed g (p' i) True + .ofReal e) : E.Pr p ≤ ∑ i, E.Pr (p' i) + e := by
  have := linear Finset.univ (fun i : Option ι => i.elim 1 fun _ => -1) (fun i => i.elim p p') e hE fun g => by
    have fin (p : Prog Q R Prop) := PMF.apply_ne_top (fixed g p) True
    have := toReal_le_add_ofReal (ENNReal.sum_ne_top.2 fun _ _ => fin _) he (h g)
    rw [ENNReal.toReal_sum fun _ _ => fin _] at this
    simp only [Fintype.sum_option, Option.elim, fixed_pr, one_mul, neg_one_mul, Finset.sum_neg_distrib]; linarith
  simp only [Fintype.sum_option, Option.elim, one_mul, neg_one_mul, Finset.sum_neg_distrib] at this; linarith

theorem simulated_proof : Simulated := by
  intro Q J R S N _ asked tag μ A E γ h n hE ev sp hh hn
  have plain' pk k x := (ev pk k x).1
  have γ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (sp μ.support_nonempty.some)
  have hγ y : μ y ≤ .ofReal γ := (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) γ0).2 (sp y)
  let T := Keys S N asked
  let P := T.bare.run (fun k => Prod.fst <$> play asked tag μ false (plain A) false k) ()
  let I (ψ : Prop → Prop) := (T.game fun a _ => pure (ψ a)).run (simulated asked tag μ A) ()
  let W (t : Fin N) := ((One S asked).guessing.game (One S asked).foretells).run (foreteller asked tag μ A t) ()
  let C := (fun y => ¬ Injective fun j => tag j (y.1 j)) <$> T.start
  have side (ψ : Prop → Prop) : E.Pr (ψ <$> P) ≤ E.Pr (I ψ) + E.Pr C + ∑ t, E.Pr (W t) + (h + 3 * n * N) ^ 2 / 2 * γ := by
    refine (pr_le_sum_add hE _ (Sum.elim ![I ψ, C] W) (e := (h + 3 * n * N) ^ 2 / 2 * γ) (by positivity) fun g => ?_).trans_eq
      (by simp [Fintype.sum_sum_type])
    have c : fixed g C True = mean (fixed g (start (asked := asked))) fun y => ind (¬ Injective fun j => tag j (y.1 j)) :=
      (mean_ind_true _).symm.trans ((congrArg (mean · ind) (fixed_map ..)).trans (mean_map ..))
    have p : fixed g (ψ <$> P) True = mean (fixed g (start (asked := asked))) fun y => mean (lawWith (world tag μ g y.1 T.bare.host false)
        (run asked tag y.1 false (plain A)) (y, fun _ => none)) fun r => ind (ψ r.1.1) := by
      rw [show P = start (asked := asked) >>= fun y => (Prod.fst <$> play asked tag μ false (plain A) false y.1).serve T.bare.host y >>=
        fun r => pure r.1 from bind_map_left ..]
      simp only [fixed_map, fixed_seq, ← mean_ind_true, mean_map, mean_bind, fixed_pure, mean_pure, play]
      refine mean_congr _ fun y _ => ?_
      erw [serve_map, fixed_map, mean_map]
      exact fixed_play tag μ g y.1 _ false _ y fun r : (Prop × _) × _ => ind (ψ r.1.1)
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine le_trans ?_ (add_le_add_left (add_le_add_right (Finset.sum_le_sum fun t _ =>
      told_le tag μ g plain' A (fun pk k x => (ev pk k x).2) t) _) _)
    rw [p, c, fixed_simulated, ← mean_sum, ← mean_add, ← mean_add, ← mean_add_const]
    refine mean_mono _ fun y _ => (sim_at_keys tag μ g y.1 plain' A hγ (hh _) (hn _) y.2 ψ).trans (add_le_add (add_le_add (add_le_add
      (mean_congr _ fun r _ => ?_).le le_rfl) le_rfl) ?_)
    · rw [fixed_pure, ← mean_ind_true, mean_pure]
    · rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [Nat.cast_choose_two]; push_cast
      have : (0 : ℝ) ≤ h + 3 * n * N := by positivity
      nlinarith
  have s₀ := side id
  have s₁ := side Not
  have e : E.Pr (I Not) = 1 - E.Pr (I id) := by
    rw [← Env.pr_not]; simp only [I, Quantum.Code.run, System.game, _root_.map_bind, map_pure, id]
  rw [id_map] at s₀
  rw [Env.pr_not, e] at s₁
  rw [realIsChance _ _ (Keys S N asked) E (simulated asked tag μ A), abs_sub_le_iff]
  change (E.Pr P - E.Pr (I id) ≤ ∑ t, E.Pr (W t) + _ + E.Pr C) ∧ E.Pr (I id) - E.Pr P ≤ ∑ t, E.Pr (W t) + _ + E.Pr C
  constructor <;> linarith
end Vrf.Transparency.Cascade
