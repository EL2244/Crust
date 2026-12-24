import Vrf.Symmetric.AesSum.Proof.ManyGame
/-! # The quantum bound for many users -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {m : ℕ}

def idealAll (D : Prog _ (C.Boxes m) Prop) : Prog C.Call C.Ans Prop :=
  sample (unif (Fin m → Equiv.Perm C.X)) >>= fun π => D.via fun | .inl y => call y | .inr x => pure (π x.1 x.2)
def realAll (D : Prog _ (C.Boxes m) Prop) : Prog C.Call C.Ans Prop :=
  sample (unif (Fin m → C.K)) >>= fun k => D.via fun | .inl y => call y | .inr x => C.aes (k x.1) x.2
theorem prps_eq (D) : C.prps m D = C.world.Pr (realAll D) - C.world.Pr (idealAll D) := by
  unfold prps realAll idealAll
  congr 3 <;> funext k <;> congr 1 <;> funext x <;> cases x <;> rfl
theorem fixed_realAll (D) : fixed G (realAll D) =
    (unif (Fin m → C.K)).bind fun k => fixed (withAll G fun u => C.cipher G (k u)) D :=
  congrArg _ (funext fun k => fixed_via (by rintro (y | x); exacts [rfl, C.fixed_aes G _ _]) D)
theorem fixed_idealAll (D) : fixed G (idealAll D) = (unif (Fin m → Equiv.Perm C.X)).bind fun π => fixed (withAll G fun u => π u) D :=
  congrArg _ (funext fun π => fixed_via (by rintro (y | x) <;> rfl) D)
def foundAll (A : (C.crowd m).Player Prop) (n : ℕ) := sample (unif (Fin m → C.PK)) >>= fun pk => (finderAll n pk).run (fun _ => A pk) ()
theorem sims_le_fixed {A : (C.crowd (m + 1)).Player Prop} {t n : ℕ} (hn : ∀ pk, Law.Calls C.requests (A pk) n) (t1 : 1 ≤ t)
    (hN : 2 * t * (2 * (n + m + 1)) < Fintype.card C.X) (φ : Prop → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1) :
    mean (fixed G (((C.sims _).game fun _ => unif C.X).run A ())) φ ≤ mean (fixed G (idealAll ((C.tellers _).run A ()))) φ +
      mean (fixed G (foundAll A n)) (C.shapesAll t n) + ((t * (n + (m + 1)) : ℕ) / Fintype.card C.X + (1 - C.share t (n + m))) := by
  have split (F : (Fin (m + 1) → C.PK) → ℝ≥0∞) : mean (unif _) F =
      mean (unif (Fin (m + 1) → C.Seed)) fun s => mean (unif (Fin (m + 1) → C.X × C.X)) fun y => F fun u => (s u, y u) := by
    rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow _ _ _).symm, mean_unif_prod]; rfl
  rw [fixed_sims]
  simp only [fixed_idealAll, fixed_tellers, foundAll, Hop.fixed_bind, fixed_sample, fixed_finderAll, mean_bind, mean_map]
  rw [mean_comm (unif (Fin (m + 1) → Equiv.Perm C.X)), split, split, ← mean_add, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  have a := goodAll_key (G := G) hN s φ fun pk => (A pk).via (strip G)
  have b := clashAll_le (G := G) (B := t * (n + (m + 1))) (by nlinarith) s fun pk => (A pk).via (strip G)
  generalize hx : mean (unif (Fin (m + 1) → C.X × C.X)) (fun y => mean (lawWith (memo (C := C.owned _))
    ((A fun u => (s u, y u)).via (strip G)) []) fun r => ind (GoodAll G t n (fun u => (s u, y u)) r.2) * φ r.1) = x at a
  have x1 : x ≤ 1 := hx ▸ mean_le_one _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (h1 _)
  have c : x ≤ C.share t (n + m) * x + (1 - C.share t (n + m)) :=
    calc x = 1 * x := (one_mul x).symm
      _ ≤ (C.share t (n + m) + (1 - C.share t (n + m))) * x := mul_le_mul_left le_add_tsub _
      _ ≤ _ := by rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right' x1) _
  have k {p s r B D : ℝ≥0∞} (hp : x ≤ p + D) (hr : r ≤ B) : x + s + r ≤ p + s + (B + D) :=
    (add_le_add (add_le_add_left hp _) hr).trans (le_of_eq (by ring))
  refine le_trans ?_ (k (c.trans (add_le_add_left a _)) b)
  rw [← hx, ← mean_add, ← mean_add]
  refine mean_mono _ fun y _ => ?_
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨nd, len⟩ := memo_inv (C := C.owned _) (n := n) (by
    have := calls_strip (G := G) (hn fun u => (s u, y u))
    convert this using 2 with c; cases c <;> rfl) r hr
  by_cases g : GoodAll G t n (fun u => (s u, y u)) r.2
  · rw [ind_pos g, one_mul]; exact le_self_add.trans le_self_add
  · rw [List.take_of_length_le len, add_assoc]
    exact ((h1 _).trans (not_goodAll nd len g)).trans le_add_self
theorem shapesAll_le (sel : Select.Tuples) {A : (C.crowd m).Player Prop} {q d h n t : ℕ} (M : C.MeetsAll m A q d h n) (t1 : 1 ≤ t)
    (hW : 2 * work q d (h + n + 1) * (C.N + 2) < C.N ^ 2) : mean (C.world.law (foundAll A n)) (C.shapesAll t n) ≤
      .ofReal (C.cycles (work q d (h + n + 1))) + .ofReal (C.trees t (work q d (h + n + 1))) := by
  have W0 : 0 ≤ work q d (h + n + 1) := sq_nonneg _
  have one {k} (S : (Fin k → C.X × C.X) → Prop) {ρ : ℝ} (hρ) (k0 : 0 < k) := picks_shift sel C.τ C.tab (unif (Fin m → C.PK))
    (fun pk => finderAll_counted n pk (M.counted pk)) (fun ω z => shift (Hop.eval (C.tab ω) (C.base z.1.1))) (fun pk ω g l hl e he => by
      rw [fixed_finderAll] at hl
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hl
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 he
      refine congrArg (shift · _) ?_
      unfold root
      generalize C.base _ = p
      induction p with
      | ret a => rfl
      | draw d k ih => exact ih _
      | ask x k ih => exact ih _) S (ρ := ρ) hρ k0
  unfold shapesAll
  rw [mean_add, mean_sum]
  refine add_le_add (le_trans (Finset.sum_le_sum fun k _ => ?_) (cycles_sum W0 hW n)) ?_
  · refine (one (Cycle (t := k) 0 C.one) (cycle_rare _ _ k) k.succ_pos).trans (le_of_eq ?_)
    rw [Nat.cast_add, ENNReal.ofReal_mul (pow_nonneg W0 _)]
  · refine (one Tree (tree_rare t) t1).trans (le_of_eq (congrArg _ ?_))
    rw [Nat.cast_add, trees, mul_left_comm, ← mul_pow]; congr 2; ring
theorem sims_le (sel : Select.Tuples) {A : (C.crowd (m + 1)).Player Prop} {q d h n t : ℕ} (M : C.MeetsAll _ A q d h n) (t1 : 1 ≤ t)
    (hN : 2 * t * (2 * (n + m) + 2) < Fintype.card C.X) (hW : 2 * work q d (h + n + 1) * (C.N + 2) < C.N ^ 2) (E : Prop → Prop) :
    C.world.Pr (E <$> ((C.sims _).game fun _ => unif C.X).run A ()) ≤ C.world.Pr (E <$> idealAll ((C.tellers _).run A ())) +
      (C.cycles (work q d (h + n + 1)) + C.trees t (work q d (h + n + 1)) + C.forest t (n + m)) := by
  have := transfer C.τ C.tab (fun _ => unif (C.X × C.X)) Finset.univ _ (fun a => ind (E a))
    (fun b : Bool => cond b Prop (List ((C.PK × C.In) × C.X × C.X)))
    (fun | true => idealAll ((C.tellers _).run A ()) | false => foundAll A n) (fun | true => fun a => ind (E a) | false => C.shapesAll t n) _
    fun ω g => by
      rw [Fintype.sum_bool]; exact sims_le_fixed (G := both (C.tab ω) g) M.ask t1 hN _ fun _ => ind_le_one _
  rw [Fintype.sum_bool] at this
  exact terms_le hN hW E (this.trans (add_le_add_left (add_le_add_right (shapesAll_le sel M t1 hW) _) _))
end Setting
open Setting

theorem manyUsers_of (sel : Select.Tuples) : ManyUsers ∧ ManyUsers128 := by
  have P : ManyUsers := by
    intro C m A q d h n t M t1 W hN hW
    have a := sims_le sel M t1 hN hW id
    have b := sims_le sel M t1 hN hW Not
    rw [Env.pr_not, Env.pr_not] at b
    rw [id_map, id_map] at a
    have r : (C.crowd _).real C.world A = C.world.Pr (realAll ((C.tellers _).run A ())) := by
      refine congrArg ENNReal.toReal (le_antisymm ?_ ?_) <;> rw [← mean_ind_true, ← mean_ind_true] <;>
        exact (transfer_one _ _ _ _ _ _ _ 0 fun ω g => by rw [fixed_crowd, fixed_realAll, add_zero]).trans (add_zero _).le
    rw [System.Sim.delta, r, prps_eq, abs_le]
    generalize C.world.Pr (realAll _) = x, C.world.Pr (idealAll _) = y at *
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [le_abs_self (x - y)]⟩
  refine ⟨P, fun C m A q d h n M hN hn => ?_⟩
  intro W hW
  have N : C.N = 2 ^ 128 := by rw [Setting.N, hN]; norm_num
  have := P C m A q d h n 192 M (by norm_num) (by rw [hN]; omega) (by rw [N]; linarith)
  linarith [terms128 (W := W) N hn (sq_nonneg _) hW]
theorem tellersLift : TellersLift := by
  intro C m A q d c n j caps hn hb
  have low {o : C.Call ⊕ Fin m × C.X → Bool} {k} (ho : ∀ x, (o (.inl (.inl x))).toNat ≤ k) {p : Prog C.Q C.R C.X} {j}
      (h : Law.Calls (fun _ => true) p j) : Law.Calls o ((left p).via (C.ups m)) (k * j) := by
    induction p generalizing j with
    | ret a => trivial
    | draw d f ih => exact fun b hb => ih b (h b hb)
    | ask x f ih =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j from h.1)
      exact ⟨(ho x).trans (Nat.le_mul_of_pos_right _ j.succ_pos), fun r => calls_mono (ih r (j := j) (h.2 r)) (by
        have := ho x; rw [Nat.mul_succ]; omega)⟩
  refine ⟨⟨fun pk => (counting.1 _ _ _ _ A _ _ _ _ _ caps).1 pk _ _ (by rintro (x | x) h; exacts [rfl, nomatch h])
    (by rintro ((x | x) | x) h; exacts [(nomatch h), rfl, nomatch h]), hn⟩, ?_, ?_, ?_⟩
  · rintro (x | x | a | p) s m
    exacts [⟨call (Sum.inl x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, (nomatch m), a.elim, p.elim]
  · have own (p : C.Crowd m Prop) (n s) (hp : Law.Calls (C.requests (S := C.crowd m)) p n) :
        Law.Own Sum.isLeft Sum.isLeft (C.tellers m).host p s n := by
      induction p generalizing n s with
      | ret a => trivial
      | draw d k ih => exact fun b hb => ih b n s (hp b hb)
      | ask c k ih =>
        rcases c with z | x | a | p
        exacts [fun r => ih r _ s (by have := hp.2 r; cases z <;> exact this),
          ⟨hp.1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ih _ _ s (hp.2 _)⟩⟩⟩, a.elim, p.elim]
    have := (Quantum.Lift.lift.2.2.2.2.1 _ _ _ _ _ _ _ _ A (C.tellers m) Sum.isLeft Sum.isLeft q d c (m * j) n 0 (fun _ => ?_)
      fun _ _ => trivial).1 1 caps (by
        rintro (x | x) s h
        exacts [⟨C.ups m x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, nomatch h])
    · exact ⟨C.tellers m, fun _ _ => rfl, by have a := this.1; rwa [add_zero, one_mul] at a, this.2⟩
    · exact spends_of_calls (fun y => own _ _ _ (hn _)) _ _ fun s _ => calls_map (calls_each fun u => Hop.calls_le (m := 0)
        (low (k := 1) (fun _ => le_rfl) (hb (s u))) (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (by omega)) _
  · refine Hop.calls_le (n := m * 2) (m := 2 * n + 0) (fun s _ => calls_map (calls_each fun u => Hop.calls_le (m := 2)
      (low (k := 0) (fun _ => le_rfl) (hb (s u))) (fun _ => by exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (by omega)) _)
      (fun y => Hop.calls_add (calls_serve_one ?_ (hn _) _) fun _ => trivial) (by omega)
    rintro ((x | x) | x | a | p) s
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, a.elim, p.elim]
end Vrf.Symmetric.AesSum
