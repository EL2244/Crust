import Proofs.SafeRareJoined
import LedgerSpec.SyncStale
/-! NfOnly, Scarce. -/
open Classical
namespace PrimeDesign
theorem nfOnly_of {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) : NfOnly hist := fun c E acc bs D N r hc hw hx => by
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => Classical.or_iff_not_imp_left.mpr fun n3 x hx' a ha so b hb hit => ?_
  obtain ⟨Bk, P, X⟩ := ctx_of (h1 c hc) (step_ok c _ hc) (good_of n1 n2) (ok_self hw) hx
  obtain ⟨g, hg, rfl⟩ := X.page hb
  obtain ⟨_, m, e1⟩ := List.mem_map.mp ((((funds_ok c _ _ _ _ _ _ X).named x hx').2.2 g hg).mp hit)
  obtain ⟨y, hy, hs, rfl⟩ := mem_spent.mp m
  replace e1 : y.o = x.o := e1
  obtain ⟨w, hw⟩ := AuthorityProofs.zip_mem' (l := g.b.eff.rks) (by have := (X.pf hg).rks.len; omega) hy
  have ow : Owns r a g (false, w) := .inl ⟨_, hw, hs, e1 ▸ ha, rfl⟩
  obtain ⟨l, h3, _, h4⟩ := AuthorityProofs.lists X n3 hg a _ ow
  obtain ⟨p, hp, h5, h6, rfl⟩ := AuthorityProofs.consent so h4
  obtain ⟨u, hu, h7, _⟩ := (AuthorityProofs.pr X hp).all.right _ (h3 _ ow)
  have nf : u.role ≠ .fee := fun e => by cases h7.kind.mpr e
  have := h7.has X.good (X.pf hg)
  rw [if_neg nf] at this
  obtain ⟨a1, a2⟩ := this _ hw rfl
  have us : u.role = .spend := of_decide_eq_true (a1.symm.trans hs)
  rw [if_pos (decide_eq_true us)] at a2
  exact ⟨p, hp, h5, h6, u, hu, us, a2.symm.trans e1⟩
def N0 : Tb → Prop
  | [] => True
  | x :: tb => tb.lookup x.1 = none ∧ x.2 ∉ 0 :: tb.map (·.2) ∧ N0 tb
theorem N0.look : ∀ {tb : Tb} {u w}, N0 tb → (u, w) ∈ tb → tb.lookup u = some w
  | (v, y) :: tb, u, w, N, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e; simp [List.lookup]
    · have := N0.look N.2.2 hm
      have ne : u ≠ v := fun e => by have h0 : tb.lookup v = none := N.1; rw [← e, this] at h0; cases h0
      rw [List.lookup_cons, beq_false_of_ne ne]; exact this
theorem N0.val {tb : Tb} {u w} (N : N0 tb) (h1 : (u, w) ∈ tb) : (lazy tb).H u = w := by simp [lazy, N.look h1]
theorem N0.inj {tb : Tb} {u v : Call} {w : W} (N : N0 tb) (h1 : (u, w) ∈ tb) (h2 : (v, w) ∈ tb) : u = v ∧ w ≠ 0 := by
  induction tb with
  | nil => cases h1
  | cons x tb ih =>
    obtain ⟨_, n2, n3⟩ := N
    have out : ∀ {y : Call}, x.2 = w → (y, w) ∉ tb := fun e m => n2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, m, e.symm⟩))
    rcases List.mem_cons.mp h1 with e | h3 <;> rcases List.mem_cons.mp h2 with e' | h4
    · exact ⟨congrArg Prod.fst (e.trans e'.symm), fun z => n2 (List.mem_cons.mpr (.inl ((congrArg Prod.snd e).symm.trans z)))⟩
    · exact absurd h4 (out (congrArg Prod.snd e).symm)
    · exact absurd h3 (out (congrArg Prod.snd e').symm)
    · exact ih n3 h3 h4
def In0 {α : Type} (p : Pg α) (t : Tb) : Prop := ∀ vf u, .call u ∈ p.log ⟨(lazy t).H, vf⟩ → ∃ w, (u, w) ∈ t
theorem whole_le {α : Type} (bad : Env → Unit → Prop) (K : ℕ) (p : Pg α) : ∀ (tb : Tb) q n, p.Short q n → N0 tb → tb.length + q ≤ K →
    (∀ m, N0 (m ++ tb) → In0 p (m ++ tb) → ¬ bad (lazy (m ++ tb)) ()) → p.whole.chance bad tb ≤ q * (K / 2 ^ 256) := by
  induction p with
  | done a => intro tb q n _ N _ h1; show Pg.chance bad (.done ()) tb ≤ _; rw [Pg.chance, ite_eq_right (show ¬ bad (lazy tb) () from h1 [] N nofun)]; positivity
  | fail => intro tb q n _ N _ h1; show Pg.chance bad (.done ()) tb ≤ _; rw [Pg.chance, ite_eq_right (show ¬ bad (lazy tb) () from h1 [] N nofun)]; positivity
  | sig _ _ _ _ k ih =>
    refine fun tb q n s N b h1 => ih tb q n s N b fun m N' o => h1 m N' fun vf u hu => o vf u ?_
    simp only [Pg.log] at hu; split at hu
    · exact (List.mem_cons.mp hu).resolve_left nofun
    · cases hu
  | say _ _ k ih => exact fun tb q n s N b h1 => ih tb q n s N b fun m N' o => h1 m N' fun vf u hu => o vf u ((List.mem_cons.mp hu).resolve_left nofun)
  | ask u k ih =>
    rintro tb q n ⟨s1, s2, s3⟩ N b h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero s1.ne'
    have up : ∀ (t : Tb) w, N0 t → (u, w) ∈ t → In0 (k w) t → In0 (.ask u k) t := fun t w N' hm o vf v hv => by
      rcases List.mem_cons.mp hv with e | hv
      · cases e; exact ⟨w, hm⟩
      · exact o vf v (N'.val hm ▸ hv)
    have pos : (0 : ℝ) ≤ K / 2 ^ 256 := by positivity
    rw [Pg.whole, Pg.chance, Nat.cast_succ, add_mul, one_mul]; split
    · rename_i w hw
      have := ih w tb q _ (s3 w) N (by omega) fun m N' o => h1 m N' (up _ w N' (List.mem_append_right _ (look_mem hw)) o)
      linarith
    · rename_i hw
      have cb : cnt (fun w => ¬ N0 ((u, w) :: tb)) ≤ K := (cnt_mono fun w h => Classical.byContradiction fun n => h ⟨hw, n, N⟩).trans
        ((cnt_mem (0 :: tb.map (·.2))).trans (by rw [List.length_cons, List.length_map]; omega))
      have := avg_le (M := 2 ^ 256) (Nat.two_pow_pos _) (P := fun i => ¬ N0 ((u, num i) :: tb)) (n := K) (x := q * (K / 2 ^ 256)) (by positivity)
        (fun i => chance_le_one bad (k (num i)).whole ((u, num i) :: tb)) (fun i hi => ih _ _ q _ (s3 _) (not_not.mp hi)
          (by rw [List.length_cons]; omega) fun m N' o => by
            have := h1 (m ++ [(u, num i)])
            rw [List.append_assoc] at this
            exact this N' (up _ _ N' (by simp) o))
        (by convert cb using 1; unfold cnt; congr)
      rwa [two256] at this
theorem scarce : Scarce := fun α p q n s => by
  refine (whole_le _ (q + n + 1) p [] q n s trivial (by simp; omega) fun m N o => ?_).trans_eq (by push_cast; ring)
  rintro ⟨vf, u, hu, e⟩
  obtain ⟨v, hv⟩ := o vf u hu
  rcases e with e | ⟨y, hy, ne, e⟩
  · exact (N.inj hv hv).2 ((N.val hv).symm.trans e)
  · obtain ⟨v', hv'⟩ := o vf y hy
    rw [N.val hv, N.val hv'] at e
    exact ne (N.inj hv (e ▸ hv')).1
end PrimeDesign
