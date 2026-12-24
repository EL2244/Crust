import Vrf.Ring.Proof.Com
/-! # Committing with the labeller that reads no calls -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
open scoped ENNReal
variable {W₀ : Ideal.World} {A B K α : Type}

/-- The labels do not change what the attacker sees. -/
theorem comRun_fst {W : Ideal.World} {V : Type} {F : Fn W K A V} (L L' : Labeller F) (ω) (p : Prog _ _ α) (s s')
    (φ : α → ℝ≥0∞) : mean (lawWith (comRun L ω) p s) (fun r => φ r.1) = mean (lawWith (comRun L' ω) p s') fun r => φ r.1 := by
  induction p generalizing s s' with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b s s'
  | ask x k ih => cases x <;> simp only [lawWith, comRun, PMF.pure_bind] <;> exact ih _ _ _
theorem comRun_fits {W : Ideal.World} {V : Type} {F : Fn W K A V} (ω) (p : Prog _ _ α) :
    ∀ r ∈ (lawWith (comRun (anyLabeller F) ω) p ([], fun _ => none)).support,
      ∀ c u, r.2.2 c = some u → u = (anyLabeller F).label ω [] c.1 c.2 := by
  refine lawWith_inv (Inv := fun s : Seen W K A V => ∀ c u, s.2 c = some u → u = (anyLabeller F).label ω [] c.1 c.2)
    (fun x s hs r hr => ?_) p fun _ _ h => nomatch h
  cases x <;> rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · exact hs
  · rename_i d
    intro c u
    simp only [Labeller.present]
    split
    · exact hs c u
    · by_cases e : c = d
      · subst e; simp only [update_self]; rintro ⟨⟩; rfl
      · simp only [update_of_ne e]; exact hs c u

variable [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (i o : K →+ B)
/-- A listed pair fits a key whose entry was never asked for. -/
def Unasked (H : A → B) (n : ℕ) (l : List ((A × B) × K)) (T : Entries Unit B) (P : Equiv.Perm B) : Prop :=
  l.length ≤ n ∧ ∃ c ∈ l, ∃ k, New T ((), .inl (H c.1.1 + i k)) ∧ P (H c.1.1 + i k) = c.1.2 - o k

theorem unasked_post (H : A → B) (n : ℕ) (l) {T : Entries Unit B} (hT : Valid T) {q : ℕ} (hq : T.length ≤ q) :
    mean ((Lazy.perm B).post T) (fun P => ind (Unasked i o H n l T P))
      ≤ ((n * Fintype.card K : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ) := by
  by_cases hl : l.length ≤ n
  swap
  · exact (mean_le _ fun P _ => (ind_neg fun h => hl h.1).le).trans zero_le
  have one (x y : B) : mean ((Lazy.perm B).post T) (fun P => ind (New T ((), .inl x) ∧ P x = y))
      ≤ ((Fintype.card B - q : ℕ) : ℝ≥0∞)⁻¹ := by
    by_cases h : New T ((), .inl x)
    swap
    · exact (mean_le _ fun P _ => (ind_neg fun e => h e.1).le).trans zero_le
    refine (mean_ind_mono _ fun _ _ e => e.2).trans (((Lazy.perm B).step (.inl x) T hT fun b _ => ind (b = y)).le.trans ?_)
    simp only [mean_const, mean_ind_eq]
    exact (new_mass_le hT h y).trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.sub_le_sub_left ((keyed_le _ _).trans hq) _)))
  refine (mean_ind_mono _ (E' := fun P => ∃ d ∈ l.toFinset ×ˢ (Finset.univ : Finset K),
    New T ((), .inl (H d.1.1.1 + i d.2)) ∧ P (H d.1.1.1 + i d.2) = d.1.1.2 - o d.2)
    fun P _ ⟨_, c, hc, k, h⟩ => ⟨(c, k), by simp [hc], h⟩).trans ((mean_ind_exists_le _ _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun d _ => one _ _).trans ?_
  rw [nsmul_eq_mul, div_eq_mul_inv, Finset.card_product, Finset.card_univ]
  gcongr
  exact (List.toFinset_card_le l).trans hl

theorem unasked_le (p : ComProg W₀ A B (List ((A × B) × K))) {q : ℕ} (hp : p.Calls countedOr q) (H : A → B) (ω₀ : W₀.Ω)
    (n : ℕ) : mean (Ideal.World.perm B).μ (fun P => mean (lawWith (Lazy.beside (readPerm P) fun c lab T =>
      .pure ((), presentTo i o H c lab T)) (p.via (rename H ω₀)) (fun _ => none, []))
        fun r => ind (Unasked i o H n r.1 r.2.2 P)) ≤ ((n * Fintype.card K : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ) := by
  have j := (Lazy.perm B).joint_beside (R := fun _ => Unit) (fun c lab T => .pure ((), presentTo i o H c lab T))
    (p.via (rename H ω₀)) (fun _ => none) valid_nil fun r P => ind (Unasked i o H n r.1 r.2.2 P)
  rw [perm_post_nil] at j
  refine j.le.trans (mean_le _ fun r hr => unasked_post i o H n _ ?_ ?_)
  · exact lawWith_inv ((Lazy.perm B).ok_beside _) _ valid_nil r hr
  · have := lawWith_grows (o := fun _ => true) (k := 1) (μ := fun u : _ × Entries Unit B => (u.2.length : ℕ∞)) ?_
      (Prog.Calls.via (rename_calls H ω₀) hp).law _ r hr
    · simpa using this
    · rintro (z | c) u r hr <;> obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
        simp
      · simp

theorem comAny_fixed_le (hi : Injective i) (B' : ComAdv (ideal W₀ A B) K A B) {c n q : ℕ} (hc : B'.Calls countedOr c)
    (hn : Leaves (·.length ≤ n) B') (hq : c + n ≤ q) (H : A → B) (ω₀ : W₀.Ω) :
    mean (Ideal.World.perm B).μ (fun P => mean (lawWith (comRun (anyLabeller (mode i o)) ((H, P), ω₀)) B' ([], fun _ => none))
      fun r => ind (Wins (mode i o) ((H, P), ω₀) r.1 r.2.2))
      ≤ q * (((q * Nat.card o.ker : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ))
        + ((n * Fintype.card K : ℕ) : ℝ≥0∞) / (Fintype.card B - q : ℕ) := by
  have hp : (B'.bind fun l => (fun _ => l) <$> evalAll i H l).Calls countedOr q :=
    (calls_bind_leaves hc hn fun l hl => ((evalAll_calls i H l).mono hl).map).mono hq
  refine .trans (mean_mono _ fun P _ => ?_) ((mean_add ..).le.trans
    (add_le_add (not_good_le i o hi _ hp H ω₀) (unasked_le i o _ hp H ω₀ n)))
  let E (l : List ((A × B) × K)) := ∃ c ∈ l, P (H c.1.1 + i c.2) + o c.2 = c.1.2 ∧ ∃ k, k ≠ c.2 ∧ P (H c.1.1 + i k) + o k = c.1.2
  refine (mean_ind_mono _ (E' := fun r => E r.1) fun r hr ⟨c, hc, hv, u, hu, hne⟩ => ⟨c, hc, hv, by
    have ex : ∃ k, (mode (W₀ := W₀) i o k c.1.1).val ((H, P), ω₀) = c.1.2 := ⟨_, hv⟩
    obtain rfl : u = some ex.choose := (comRun_fits _ _ r hr _ u hu).trans (dif_pos ex)
    exact ⟨ex.choose, fun e => hne (congrArg _ e), ex.choose_spec⟩⟩).trans ?_
  rw [comRun_fst _ (tableLabeller i o) _ _ _ ([], fun _ => none) fun l => ind (E l), ← mean_add, ← run_rename, mean_map,
    lawWith_bind, mean_bind]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨log, h1, -, h3⟩ := evalAll_run i (tableLabeller i o) ((H, P), ω₀) H r.1 r.2
  rw [lawWith_map, h1, mean_map, mean_pure]
  refine .trans (ind_mono fun ⟨c, hc, hv, k, hk, hv'⟩ => ?_) (ind_or_le _ _)
  have e1 := (mem_entries (W₀ := W₀) ((H, P), ω₀) log _ _).2 ⟨.inl (h3 c hc), eq_sub_iff_add_eq.2 hv⟩
  by_cases h : New (entries P log) ((), .inl (H c.1.1 + i k))
  · exact .inr ⟨lawWith_leaves hn _ r hr, c, hc, k, h, eq_sub_iff_add_eq.2 hv'⟩
  · obtain ⟨b, hb⟩ := not_forall.1 h
    have hb := not_not.1 hb
    obtain rfl : c.1.2 - o k = b :=
      (eq_sub_iff_add_eq.2 hv').symm.trans ((mem_entries (W₀ := W₀) ((H, P), ω₀) log _ _).1 hb).2
    exact .inl fun g => hk (sub_eq_zero.1 (g.1 _ _ (k - c.2) e1 (by simpa [sub_sub, entry] using hb)))

theorem idealComAny : IdealComAny := fun W₀ A B K _ _ _ _ _ i o hi B' c n q hc hn hq => by
  have hN : (1 : ℝ) ≤ Nat.card o.ker := Nat.one_le_cast.2 Nat.card_pos
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  by_cases h : 2 * q ≤ Fintype.card B
  · have hq' : q < Fintype.card B := by have : 0 < Fintype.card B := Fintype.card_pos; omega
    have h2 : (2 * q : ℝ) ≤ Fintype.card B := by exact_mod_cast h
    have top (a : ℕ) : (a : ℝ≥0∞) / (Fintype.card B - q : ℕ) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 (by omega))
    have half (a : ℕ) : ((a : ℝ≥0∞) / (Fintype.card B - q : ℕ)).toReal ≤ 2 * a / Fintype.card B := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hq'.le,
        div_le_div_iff₀ (by linarith) hB]
      have : (0 : ℝ) ≤ a := by positivity
      nlinarith
    rw [com_eq, mean_prod']
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (top (q * Nat.card o.ker)),
      top (n * Fintype.card K)⟩)
      (mean_le _ fun ω₀ _ => ?_)).trans ?_
    · rw [mean_prod]; exact mean_le _ fun H _ => comAny_fixed_le i o hi B' hc hn hq H ω₀
    · rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (top _)) (top _), ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
      refine add_le_add ((mul_le_mul_of_nonneg_left (half _) (by positivity)).trans (le_of_eq ?_)) ((half _).trans (le_of_eq ?_))
        <;> push_cast <;> ring
  · have h2 : (Fintype.card B : ℝ) ≤ 2 * q := by exact_mod_cast (not_le.1 h).le
    have h1 : (1 : ℝ) ≤ q := by have : 0 < Fintype.card B := Fintype.card_pos; exact_mod_cast (by omega : 1 ≤ q)
    refine (com_le_one _ _).trans (le_add_of_le_of_nonneg ((one_le_div hB).2 (h2.trans ?_)) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * q ^ 2)]

theorem idealComAnyAscon : IdealComAnyAscon := fun W₀ A B K _ _ _ _ _ i o hB hK hi hk B' c n q hc hn hq => by
  refine (idealComAny W₀ A _ _ i o hi B' c n q hc hn hq).trans (le_of_eq ?_)
  rw [hk, hB, hK]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ 320 = 2 ^ 33 * 2 ^ 128 * 2 ^ 159 by rw [← pow_add, ← pow_add],
    show (2 : ℝ) ^ 287 = 2 ^ 128 * 2 ^ 159 by rw [← pow_add], show (2 : ℝ) ^ 160 = 2 ^ 32 * 2 ^ 128 by rw [← pow_add]]
  have h1 : (2 : ℝ) ^ 128 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ 159 ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 128 = x at *
  generalize (2 : ℝ) ^ 159 = y at *
  field_simp
end Vrf.Ring
