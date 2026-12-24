import Proofs.RomNiceTables
import Proofs.RomRules
/-! The bound. -/
open Classical
namespace PrimeDesign
variable {α : Type} {c : Cfg}
theorem cnt_mono {P Q : W → Prop} (h1 : ∀ w, P w → Q w) : cnt P ≤ cnt Q := by
  unfold cnt; exact Finset.card_le_card fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, h1 _ hi.2⟩
theorem cnt_or (P Q : W → Prop) : cnt (fun w => P w ∨ Q w) ≤ cnt P + cnt Q := by
  unfold cnt; exact le_trans (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_union] at hi ⊢; exact hi.2.imp (⟨hi.1, ·⟩) (⟨hi.1, ·⟩)) (Finset.card_union_le _ _)
theorem cnt_le (P : W → Prop) : cnt P ≤ 2 ^ 256 := by unfold cnt; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
theorem cnt_mem (l : List W) : cnt (· ∈ l) ≤ l.length := by
  unfold cnt
  refine le_trans (Finset.card_le_card_of_injOn num (fun i hi => ?_) fun i hi j hj e => ?_) (List.toFinset_card_le l)
  · simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hi ⊢; exact hi.2
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj; exact num_inj hi.1 hj.1 e
theorem cnt_of {P : W → Prop} {n : ℕ} (h1 : ∀ w, P w → cnt P ≤ n) : cnt P ≤ n := by
  by_cases e : ∃ w, P w
  · exact e.elim h1
  · exact (cnt_mono (Q := (· ∈ [])) fun w hw => absurd ⟨w, hw⟩ e).trans ((cnt_mem []).trans (Nat.zero_le _))
theorem cnt_lucky {tb : Tb} (N : Nice c tb) (hc : c.Ok) {u : Call} (hu : u.2.length + tb.ins.length < 2 ^ 256) : cnt (Lucky c tb u) ≤ 4 * c.room * 2 ^ 64 := by
  refine cnt_of fun w ⟨k, l, r, o, hw⟩ => ?_
  have ⟨_, L, R, _, _, _, el, er, np, l1, l2⟩ := o
  have z1 : 0 ∉ l := el ▸ parts_nz L
  have z2 : 0 ∉ r := er ▸ parts_nz R
  refine le_trans (b := 2 * c.room * 2 ^ 64) ?_ (by omega)
  rcases hw with ⟨rfl, -⟩ | ⟨a, rfl, ha, d, -⟩
  · refine le_trans (cnt_mono (Q := DeadA c l r) ?_) (coinA z1 z2 np l1 l2)
    rintro w ⟨k', l', r', o', ⟨e, h1⟩ | ⟨_, e, _⟩⟩
    · cases e; obtain ⟨rfl, rfl⟩ := o.uniq N hc (by simp only at hu; omega) o'; exact h1
    · cases e
  · refine le_trans (cnt_mono ?_) (Nat.le_of_not_lt d)
    rintro w ⟨k', l', r', o', ⟨e, _⟩ | ⟨a', e, ha', _, h1⟩⟩
    · cases e
    · cases e; cases (N.inj ha ha').1
      have : k.length ≤ tb.ins.length := by
        obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
        simp only [Tb.ins, List.flatMap_append, List.flatMap_cons, List.length_append]; omega
      obtain ⟨rfl, rfl⟩ := o.uniq N hc (by omega) o'; exact h1
theorem cnt_bad {tb : Tb} (N : Nice c tb) (hc : c.Ok) {u : Call} (hu : tb.lookup u = none) :
    cnt (fun w => ¬ Nice c ((u, w) :: tb)) ≤ tb.length + (u.2.length + tb.ins.length) + 1 + 4 * c.room * 2 ^ 64 := by
  by_cases big : u.2.length + tb.ins.length < 2 ^ 256
  · refine le_trans (cnt_mono (Q := fun w => w ∈ 0 :: (tb.map (·.2) ++ (u.2 ++ tb.ins)) ∨ Lucky c tb u w) fun w hw => ?_)
      ((cnt_or _ _).trans (Nat.add_le_add ((cnt_mem _).trans_eq (by simp)) (cnt_lucky N hc big)))
    exact byContradiction fun e => hw ⟨N, hu, fun x => e (.inl x), fun x => e (.inr x)⟩
  · exact (cnt_le _).trans (by omega)
theorem avg_le {M : ℕ} (hM : 0 < M) {f : ℕ → ℝ} {P : ℕ → Prop} {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h1 : ∀ i, f i ≤ 1) (h2 : ∀ i, ¬ P i → f i ≤ x)
    (h3 : ((Finset.range M).filter P).card ≤ n) : (∑ i ∈ Finset.range M, f i) / M ≤ x + n / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : ∑ i ∈ Finset.range M, f i ≤ ∑ i ∈ Finset.range M, (x + if P i then 1 else 0) := Finset.sum_le_sum fun i _ => by
    split
    · linarith [h1 i]
    · linarith [h2 i ‹_›]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_boole, nsmul_eq_mul] at this
  have h3 : (((Finset.range M).filter P).card : ℝ) ≤ n := by exact_mod_cast h3
  rw [div_le_iff₀ hM', add_mul, div_mul_cancel₀ _ hM'.ne']
  linarith
theorem two256 : ((2 ^ 256 : ℕ) : ℝ) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
theorem chance_le_one (bad : Env → α → Prop) (p : Pg α) : ∀ tb, p.chance bad tb ≤ 1 := by
  induction p with
  | done a => intro tb; simp only [Pg.chance]; split <;> norm_num
  | fail => intro tb; simp [Pg.chance]
  | ask u k ih =>
    intro tb; rw [Pg.chance]; split
    · exact ih _ _
    · have := avg_le (M := 2 ^ 256) (Nat.two_pow_pos _) (P := fun _ => False) (n := 0) zero_le_one (fun i => ih (num i) ((u, num i) :: tb)) (fun i _ => ih _ _)
        (by rw [Finset.filter_false]; rfl)
      rwa [two256, Nat.cast_zero, zero_div, add_zero] at this
  | sig _ _ _ _ k ih => exact ih
  | say _ _ k ih => exact ih
theorem chance_le (hc : c.Ok) (bad : Env → α → Prop) (K : ℕ) (p : Pg α) : ∀ (tb : Tb) q n, p.Short q n → Nice c tb →
    tb.length + q + (tb.ins.length + n) + 4 * c.room * 2 ^ 64 ≤ K →
    (∀ m a, Nice c (m ++ tb) → Ok (lazy (m ++ tb)) (InTb (m ++ tb)) p a → ¬ bad (lazy (m ++ tb)) a) → p.chance bad tb ≤ q * (K / 2 ^ 256) := by
  induction p with
  | done a => intro tb q n _ N _ h1; rw [Pg.chance, ite_eq_right (show ¬ bad (lazy tb) a from h1 [] a N (ok_done.mpr rfl))]; positivity
  | fail => intro tb q n _ _ _ _; rw [Pg.chance]; positivity
  | sig _ _ _ _ k ih => exact fun tb q n s N b h1 => ih tb q n s N b fun m a N' o => h1 m a N' (ok_sig.mpr ⟨rfl, nofun, o⟩)
  | say _ _ k ih => exact fun tb q n s N b h1 => ih tb q n s N b fun m a N' o => h1 m a N' (ok_say.mpr ⟨nofun, o⟩)
  | ask u k ih =>
    rintro tb q n ⟨s1, s2, s3⟩ N b h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero s1.ne'
    have up : ∀ (t : Tb) w a, Nice c t → (u, w) ∈ t → Ok (lazy t) (InTb t) (k w) a → Ok (lazy t) (InTb t) (.ask u k) a := fun t w a N' hm o =>
      (ok_bind (p := h u.1 u.2) (f := k)).mpr ⟨w, ok_h.mpr ⟨fun v e => ⟨w, by cases e; exact hm⟩, N'.val hm⟩, o⟩
    have pos : (0 : ℝ) ≤ K / 2 ^ 256 := by positivity
    rw [Pg.chance, Nat.cast_succ, add_mul, one_mul]; split
    · rename_i w hw
      have := ih w tb q _ (s3 w) N (by omega) fun m a N' o => h1 m a N' (up _ w a N' (List.mem_append_right _ (look_mem hw)) o)
      linarith
    · rename_i hw
      have := avg_le (M := 2 ^ 256) (Nat.two_pow_pos _) (P := fun i => ¬ Nice c ((u, num i) :: tb)) (n := K) (x := q * (K / 2 ^ 256)) (by positivity)
        (fun i => chance_le_one bad (k (num i)) ((u, num i) :: tb)) (fun i hi => ih _ _ q _ (s3 _) (not_not.mp hi)
          (by simp only [Tb.ins, List.flatMap_cons, List.length_append, List.length_cons] at b ⊢; omega) fun m a N' o => by
            have := h1 (m ++ [(u, num i)]) a
            rw [List.append_assoc] at this
            exact this N' (up _ _ a N' (by simp) o))
        (le_trans (by convert cnt_bad N hc hw using 1; unfold cnt; congr) (by omega))
      rwa [two256] at this
theorem rare {hist : Cfg → Hist} (S : ∀ c, SyH c (hist c)) : Rare hist := by
  intro c A q n hc w p s
  refine (chance_le hc _ (q + n + 1 + 4 * c.room * 2 ^ 64) p [] q n s trivial (by simp [Tb.ins]) fun m x N o => ?_).trans_eq ?_
  · simp only [p, ok_bind, ok_pure] at o
    obtain ⟨_, _, r, o, rfl⟩ := o
    rintro (⟨u, hu, e⟩ | ⟨l, l', hl, np⟩)
    · obtain ⟨v, hv⟩ := o.2 _ hu _ rfl
      rcases e with e | ⟨y, hy, ne, e⟩
      · exact N.good.nz u ⟨_, _, rfl, hv⟩ e
      · obtain ⟨v', hv'⟩ := o.2 _ hy _ rfl
        exact ne (N.good.inj _ _ ⟨_, _, rfl, hv⟩ ⟨_, _, rfl, hv'⟩ e)
    · obtain ⟨ctx, L, R, ⟨rfl, _⟩, rfl, o'⟩ := (sy_world (S c) _ _ _ _).out _ _ _ hl
      exact np (N.same (o'.mono o.2))
  · push_cast
    rw [show (2 : ℝ) ^ 256 = 2 ^ 192 * 2 ^ 64 by rw [← pow_add]]
    generalize h1 : (2 : ℝ) ^ 192 = y
    have : y ≠ 0 := h1 ▸ by positivity
    field_simp
    norm_num
theorem widest (hist : Cfg → Hist) : Widest hist := fun c E acc bs D N r h1 => by
  obtain ⟨h2, h3⟩ := le_world _ acc bs D N E r h1
  exact ⟨(vf_wide _ h2).1, (vf_wide _ h2).2.trans h3⟩
end PrimeDesign
