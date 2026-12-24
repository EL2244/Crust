import Vrf.Symmetric.AesSum.Proof.Pseudo
/-! # The quantum bound: the bound, its numbers and the lift -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x}

def found (A : C.values.Player Prop) (n : ℕ) : Prog C.Call C.Ans (C.X × List ((C.PK × C.In) × C.X × C.X)) :=
  sample (unif C.PK) >>= fun pk => left (C.base pk.1) >>= fun c => (c, ·) <$> (finder n pk).run (fun _ => A pk) ()
def shapes (t n : ℕ) (r : C.X × List ((C.PK × C.In) × C.X × C.X)) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ind (Picks (Cycle (t := k) r.1 (r.1 + C.one)) r.2) + ind (Picks (Tree (t := t)) r.2)
theorem sim_le_fixed {A : C.values.Player Prop} {t n : ℕ} (hn : ∀ pk, Law.Calls C.requests (A pk) n)
    (hN : 2 * t * (2 * (n + 1)) < Fintype.card C.X) (φ : Prop → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1) :
    mean (fixed G ((C.sim.game fun _ => unif C.X).run A ())) φ ≤ mean (fixed G (ideal (C.teller.run A ()))) φ +
      mean (fixed G (found A n)) (shapes t n) + ((t * (n + 1) : ℕ) / Fintype.card C.X + (1 - C.share t n)) := by
  rw [fixed_sim]
  simp only [fixed_ideal, fixed_teller, found, Hop.fixed_bind, fixed_sample, fixed_root, Hop.fixed_map, fixed_finder,
    PMF.pure_bind, mean_bind, mean_map]
  rw [mean_comm (unif (Equiv.Perm C.X)), mean_unif_prod, mean_unif_prod (α := C.Seed), ← mean_add, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  have a := good_key (G := G) hN s φ fun pk => (A pk).via (strip G)
  have b := clash_le (G := G) (t * (n + 1)) s fun pk => (A pk).via (strip G)
  generalize hx : mean (unif (C.X × C.X)) (fun y => mean (lawWith memo ((A (s, y)).via (strip G)) [])
    fun u => ind (Good G t n (s, y) u.2) * φ u.1) = x at a
  have x1 : x ≤ 1 := hx ▸ mean_le_one _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (h1 _)
  have c : x ≤ C.share t n * x + (1 - C.share t n) :=
    calc x = 1 * x := (one_mul x).symm
      _ ≤ (C.share t n + (1 - C.share t n)) * x := mul_le_mul_left le_add_tsub _
      _ ≤ _ := by rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right' x1) _
  have k {p s r B D : ℝ≥0∞} (hp : x ≤ p + D) (hr : r ≤ B) : x + s + r ≤ p + s + (B + D) :=
    (add_le_add (add_le_add_left hp _) hr).trans (le_of_eq (by ring))
  refine le_trans ?_ (k (c.trans (add_le_add_left a _)) b)
  rw [← hx, ← mean_add, ← mean_add]
  refine mean_mono _ fun y _ => ?_
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun u hu => ?_
  obtain ⟨nd, len⟩ := memo_inv (calls_strip (hn _)) u hu
  by_cases g : Good G t n (s, y) u.2
  · rw [ind_pos g, one_mul]; exact le_self_add.trans le_self_add
  · rw [List.take_of_length_le len, add_assoc]
    exact ((h1 _).trans (not_good nd len g)).trans le_add_self
theorem shapes_le (sel : Select.Tuples) {A : C.values.Player Prop} {q d h n t : ℕ} (M : C.Meets A q d h n) (t1 : 1 ≤ t)
    (hW : 2 * work q d (h + n + 1) * (C.N + 2) < C.N ^ 2) : mean (C.world.law (found A n)) (shapes t n) ≤
      .ofReal (C.cycles (work q d (h + n + 1))) + .ofReal (C.trees t (work q d (h + n + 1))) := by
  have W0 : 0 ≤ work q d (h + n + 1) := sq_nonneg _
  have one {k} (S : C.X → (Fin k → C.X × C.X) → Prop) {ρ : ℝ} (hρ) (k0 : 0 < k) := picks_quantum sel C.τ C.tab (unif C.PK)
    (fun pk => C.plain.2 pk.1) (fun pk => finder_counted n pk (M.counted pk)) (fun pk G l hl e he => by
      rw [fixed_finder] at hl
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hl
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 he; rfl) S (ρ := ρ) hρ k0
  unfold shapes
  rw [mean_add, mean_sum]
  refine add_le_add (le_trans (Finset.sum_le_sum fun k _ => ?_) (cycles_sum W0 hW n)) ?_
  · refine (one (fun c => Cycle (t := k) c (c + C.one)) (fun c => cycle_rare _ _ k) k.succ_pos).trans (le_of_eq ?_)
    rw [Nat.cast_add, ENNReal.ofReal_mul (pow_nonneg W0 _)]
  · refine (one (fun _ => Tree) (fun _ => tree_rare t) t1).trans (le_of_eq (congrArg _ ?_))
    rw [Nat.cast_add, trees, mul_left_comm, ← mul_pow]; congr 2; ring
/-- From the terms as extended numbers to the bound. -/
theorem terms_le {W : ℝ} {n t : ℕ} (hN : 2 * t * (2 * n + 2) < Fintype.card C.X) (hW : 2 * W ^ 2 * (C.N + 2) < C.N ^ 2)
    (E : Prop → Prop) {p p' : Prog C.Call C.Ans Prop} (h : mean (C.world.law p) (fun a => ind (E a)) ≤
      mean (C.world.law p') (fun a => ind (E a)) + (.ofReal (C.cycles (W ^ 2)) + .ofReal (C.trees t (W ^ 2))) +
        ((t * (n + 1) : ℕ) / Fintype.card C.X + (1 - C.share t n))) :
    C.world.Pr (E <$> p) ≤ C.world.Pr (E <$> p') + (C.cycles (W ^ 2) + C.trees t (W ^ 2) + C.forest t n) := by
  have N0 : 0 < C.N := by exact_mod_cast Fintype.card_pos
  have c0 : 0 ≤ C.cycles (W ^ 2) := by
    have : 2 * W ^ 2 * (C.N + 2) / C.N ^ 2 < 1 := (div_lt_one (by positivity)).2 hW
    exact div_nonneg (by positivity) (by linarith)
  have t0 : 0 ≤ C.trees t (W ^ 2) := by unfold trees; positivity
  have d0 : 0 < 1 - 2 * t * (2 * n + 2) / C.N := sub_pos.2 ((div_lt_one N0).2 (by exact_mod_cast hN))
  have e0 : 0 ≤ t * (n + 1) * ((2 * n + 2) / C.N) ^ 2 / (1 - 2 * t * (2 * n + 2) / C.N) := by positivity
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold forest; positivity) ?_
  rw [← mean_ind_true, ← mean_ind_true, Env.law_map, Env.law_map, mean_map, mean_map]
  refine h.trans ((add_assoc _ _ _).le.trans (add_le_add_right ?_ _))
  rw [ENNReal.ofReal_add (add_nonneg c0 t0) (by unfold forest; positivity), ENNReal.ofReal_add c0 t0, forest,
    ENNReal.ofReal_add (by positivity) e0]
  refine add_le_add le_rfl (add_le_add (le_of_eq ?_) ?_)
  · rw [ENNReal.ofReal_div_of_pos N0, ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (t * (n + 1))]; push_cast; rfl
  · rw [tsub_le_iff_left, share, ← ENNReal.ofReal_one]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
    push_cast; ring
theorem sim_le (sel : Select.Tuples) {A : C.values.Player Prop} {q d h n t : ℕ} (M : C.Meets A q d h n) (t1 : 1 ≤ t)
    (hN : 2 * t * (2 * n + 2) < Fintype.card C.X) (hW : 2 * work q d (h + n + 1) * (C.N + 2) < C.N ^ 2) (E : Prop → Prop) :
    C.world.Pr (E <$> (C.sim.game fun _ => unif C.X).run A ()) ≤ C.world.Pr (E <$> ideal (C.teller.run A ())) +
      (C.cycles (work q d (h + n + 1)) + C.trees t (work q d (h + n + 1)) + C.forest t n) := by
  have := transfer C.τ C.tab (fun _ => unif (C.X × C.X)) Finset.univ _ (fun a => ind (E a))
    (fun b : Bool => cond b Prop (C.X × List ((C.PK × C.In) × C.X × C.X)))
    (fun | true => ideal (C.teller.run A ()) | false => found A n) (fun | true => fun a => ind (E a) | false => shapes t n) _
    fun ω g => by
      rw [Fintype.sum_bool]; exact sim_le_fixed (G := both (C.tab ω) g) M.ask hN _ fun _ => ind_le_one _
  rw [Fintype.sum_bool] at this
  exact terms_le hN hW E (this.trans (add_le_add_left (add_le_add_right (shapes_le sel M t1 hW) _) _))
end Setting
open Setting

theorem pseudorandom_of (sel : Select.Tuples) : Pseudorandom := by
  intro C A q d h n t M t1 W hN hW
  have a := sim_le sel M t1 hN hW id
  have b := sim_le sel M t1 hN hW Not
  rw [Env.pr_not, Env.pr_not] at b
  rw [id_map, id_map] at a
  have r : C.values.real C.world A = C.world.Pr (real (C.teller.run A ())) := by
    refine congrArg ENNReal.toReal (le_antisymm ?_ ?_) <;> rw [← mean_ind_true, ← mean_ind_true] <;>
      exact (transfer_one _ _ _ _ _ _ _ 0 fun ω g => by rw [fixed_bare, add_zero]).trans (add_zero _).le
  rw [System.Sim.delta, r, prp_eq, abs_le]
  constructor
  · linarith [neg_abs_le (C.world.Pr (real (C.teller.run A ())) - C.world.Pr (ideal (C.teller.run A ())))]
  · linarith [le_abs_self (C.world.Pr (real (C.teller.run A ())) - C.world.Pr (ideal (C.teller.run A ())))]
theorem terms128 {C : Setting} (N : C.N = 2 ^ 128) {n : ℕ} (hn : n ≤ 2 ^ 64) {W : ℝ} (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 128 / 16) :
    C.cycles W + C.trees 192 W + C.forest 192 n ≤ 3 * W / 2 ^ 128 + 251 / 2 ^ 62 := by
  have n1 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have c : C.cycles W ≤ 3 * W / 2 ^ 128 :=
    (cycles_le (b := 0.5) W0 (by rw [N, div_le_iff₀ (by norm_num)]; linarith) (by norm_num)).trans (by rw [N]; norm_num; linarith)
  have t : C.trees 192 W ≤ 1 / 2 ^ 64 := by
    have : 8 * W / C.N ≤ 1 / 2 := by rw [N, div_le_iff₀ (by norm_num)]; linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [N]; positivity) this 192) (by rw [N]; positivity)).trans ?_
    rw [N]; norm_num
  have f : C.forest 192 n ≤ 250 / 2 ^ 62 := by
    have a : (192 : ℕ) * (n + 1 : ℝ) * ((2 * n + 2) / C.N) ^ 2 / (1 - 2 * (192 : ℕ) * (2 * n + 2) / C.N) ≤
        192 * (2 ^ 64 + 1) * ((2 * 2 ^ 64 + 2) / 2 ^ 128) ^ 2 / 0.999 := by
      rw [N]; push_cast
      gcongr
      rw [le_sub_comm, div_le_iff₀ (by norm_num)]; linarith
    have b : (192 : ℕ) * (n + 1 : ℝ) / C.N ≤ 192 * (2 ^ 64 + 1) / 2 ^ 128 := by rw [N]; push_cast; gcongr
    exact (add_le_add b a).trans (by norm_num)
  linarith
theorem pseudorandom128_of (P : Pseudorandom) : Pseudorandom128 := by
  intro C A q d h n M hN hn W hW
  have N : C.N = 2 ^ 128 := by rw [Setting.N, hN]; norm_num
  have := P C A q d h n 192 M (by norm_num) (by rw [hN]; omega) (by rw [N]; linarith)
  linarith [terms128 (W := W) N hn (sq_nonneg _) hW]

theorem spends_of_calls {Q β : Type} {R : Q → Type} {o : Q → Bool} {P : β → Prop} (hP : ∀ b, P b) (p : Prog Q R β) (m)
    (hp : Law.Calls o p m) : Law.Spends o p m fun b _ => P b := by
  induction p generalizing m with
  | ret a => exact hP a
  | draw d k ih => exact fun b hb => ih b m (hp b hb)
  | ask x k ih => exact ⟨hp.1, fun r => ih r _ (hp.2 r)⟩
theorem tellerLifts : TellerLifts := by
  intro C A q d c n j caps hn hb
  refine ⟨⟨fun pk => (counting.1 _ _ _ _ A _ _ _ _ _ caps).1 pk _ _ (by rintro (x | x) h; exacts [rfl, nomatch h])
    (by rintro ((x | x) | x) h; exacts [(nomatch h), rfl, nomatch h]), hn⟩, ?_, ?_, ?_⟩
  · rintro (x | x | a | p) s m
    exacts [⟨call (Sum.inl x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, (nomatch m), a.elim, p.elim]
  · have own (p : Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop) (n s) (hp : Law.Calls C.requests p n) :
        Law.Own Sum.isLeft Sum.isLeft C.teller.host p s n := by
      induction p generalizing n s with
      | ret a => trivial
      | draw d k ih => exact fun b hb => ih b n s (hp b hb)
      | ask c k ih =>
        rcases c with z | x | a | p
        exacts [fun r => ih r _ s (by have := hp.2 r; cases z <;> exact this),
          ⟨hp.1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ih _ _ s (hp.2 _)⟩⟩⟩, a.elim, p.elim]
    have := (Quantum.Lift.lift.2.2.2.2.1 _ _ _ _ _ _ _ _ A C.teller Sum.isLeft Sum.isLeft q d c j n 0 (fun _ => ?_)
      fun _ _ => trivial).1 1 caps (by
        rintro (x | x) s m
        exacts [⟨C.up x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, nomatch m])
    · exact ⟨C.teller, fun _ _ => rfl, by have a := this.1; rwa [add_zero, one_mul] at a, this.2⟩
    · exact spends_of_calls (fun y => own _ _ _ (hn _)) _ _ fun s _ => calls_map (calls_pair (P := C.box) (b := 0) (calls_low (hb s)).2.2.2
        fun _ => ⟨le_rfl, fun _ => trivial⟩) _
  · refine Hop.calls_le (n := 0 + 2 * 1) (m := 2 * n + 0) (fun s _ => calls_map (calls_pair (P := C.box) (calls_low (hb s)).1
      fun _ => ⟨le_rfl, fun _ => trivial⟩) _) (fun y => Hop.calls_add (calls_serve_one ?_ (hn _) _) fun _ => trivial) (by omega)
    rintro ((x | x) | x | a | p) s
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, a.elim, p.elim]
end Vrf.Symmetric.AesSum
