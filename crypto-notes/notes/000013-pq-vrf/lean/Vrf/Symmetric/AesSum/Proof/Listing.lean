import Vrf.Symmetric.AesSum.Proof.Game
import Vrf.Symmetric.AesSum.Proof.Pick
import Vrf.Symmetric.AesSum.Proof.Shapes
/-! # Theorem 4 -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Tape
open scoped ENNReal
namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {α : Type}

/-- Sends the listed values as guesses, and then requests the chosen input. -/
def finish (x : C.In) : List C.X → Prog (C.Call ⊕ C.Sys.Ask) (Two C.Ans C.Sys.Reply) Unit
  | [] => .ask (.inr (.output x)) fun _ => .ret ()
  | v :: l => .ask (.inr (.act (.inr (x, v)))) fun _ => finish x l
def whole (A : C.Sys.Player C.Word) : C.Sys.Player C.Word := fun pk => A pk >>= fun w => (fun _ => w) <$> finish w.2.1 w.2.2
theorem finish_calls (x : C.In) (l : List C.X) : Law.Calls C.hashes (finish x l) 0 ∧ Law.Calls C.requests (finish x l) 1 ∧
    Law.Calls C.guesses (finish x l) l.length := by
  induction l with
  | nil => exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
  | cons v l ih => exact ⟨⟨le_rfl, fun _ => ih.1⟩, ⟨Nat.zero_le _, fun _ => ih.2.1⟩, ⟨Nat.le_add_left _ _, fun _ => ih.2.2⟩⟩
theorem early_mono {l l' : C.Sys.Log} (s : l <:+ l') : C.Early l → C.Early l' :=
  fun ⟨x, y, m, a, b, c⟩ => ⟨x, y, m, a.trans s, b, s.subset c⟩
theorem run_finish (pk f) (x : C.In) (vs : List C.X) (l : C.Sys.Log) :
    ∃ l', run (C.answers G pk f) ((finish x vs).via (strip G)) l = .pure ((), l') ∧ l <:+ l' ∧
      ⟨.output x, some (C.val G f pk x)⟩ ∈ l' ∧ (System.Fresh l x ∧ C.val G f pk x ∈ vs → C.Early l') := by
  induction vs generalizing l with
  | nil => exact ⟨_, run_ask _ _ (fun _ => .ret ()) _, List.suffix_cons _ _, List.mem_cons_self, by simp⟩
  | cons v vs ih =>
    obtain ⟨l', e, s, o, h⟩ := ih (⟨.act (.inr (x, v)), ()⟩ :: l)
    refine ⟨l', (run_ask _ _ (fun _ => (finish x vs).via (strip G)) _).trans e, (List.suffix_cons _ _).trans s, o,
      fun ⟨fr, m⟩ => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · exact ⟨x, v, l, s, fr, m ▸ o⟩
    · exact h ⟨⟨fun ⟨_, _, e⟩ => e, fun r e => (List.mem_cons.1 e).elim (fun e => by cases e) (fr.2 r)⟩, m⟩
theorem hit_le (A : C.Sys.Player C.Word) (s f) : mean (C.play G A s f) (fun u => ind (C.Hit G s f u)) ≤
    mean (C.play G (whole A) s f) fun u => ind (C.Early u.2) := by
  simp only [play, whole, Hop.via_bind, run, mean_lawWith_seq]
  refine mean_mono _ fun u _ => ?_
  obtain ⟨l', e, sf, -, h⟩ := run_finish (G := G) (s, C.keyOf G s f) f u.1.2.1 u.1.2.2 u.2
  rw [Prog.map_eq, ← Prog.bind_eq, Hop.via_bind, mean_lawWith_seq, show lawWith _ _ _ = _ from e, mean_pure]
  exact le_trans (by exact ind_mono fun k => k.elim h (early_mono sf)) (mean_pure _ _).ge

theorem fits_le (s : C.Seed) : mean (unif (Equiv.Perm C.X)) (fun π => ind (∃ k, C.keyOf G s (C.cipher G k) = C.keyOf G s π)) ≤
    Fintype.card C.K * ((Fintype.card C.X).descFactorial 2 : ℝ≥0∞)⁻¹ := by
  have ne : C.root G s ≠ C.root G s + C.one := by simpa using C.step
  refine (mean_mono _ fun π _ => ind_mono fun ⟨k, h⟩ => ⟨k, Finset.mem_univ _, h⟩).trans
    ((mean_ind_exists_le Finset.univ _ fun k (π : Equiv.Perm C.X) => C.keyOf G s (C.cipher G k) = C.keyOf G s π).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.card_pair ne]
  refine le_trans (mean_mono _ fun π _ => ind_mono fun h => ?_) (perm_agree _ (C.cipher G k))
  simpa [keyOf, eq_comm] using h

/-- The game on a permutation, which lists the hashes of inputs. -/
def walk (π : Equiv.Perm C.X) : (x : C.Call ⊕ C.Sys.Ask) → C.PK × C.Sys.Log →
    Prog C.Call C.Ans (Two C.Ans C.Sys.Reply x × C.PK × C.Sys.Log)
  | .inl x, s => (·, s) <$> call x
  | .inr (.output x), s => (fun v => (some v, s.1, ⟨.output x, some v⟩ :: s.2)) <$> C.value call (fun u => pure (π u)) s.1 x
  | .inr (.act (.inr g)), s => pure ((), s.1, ⟨.act (.inr g), ()⟩ :: s.2)
  | .inr (.act (.inl a)), _ => a.elim
  | .inr (.peek p), _ => p.elim
def start : Prog C.Q C.R (Equiv.Perm C.X × C.Seed × C.X) := do
  let π ← sample (unif _); let s ← sample (unif _); pure (π, s, ← C.base s)
def walked (A : C.Sys.Player α) (b : Equiv.Perm C.X × C.Seed × C.X) : Prog C.Call C.Ans (α × C.PK × C.Sys.Log) :=
  (A (b.2.1, b.1 b.2.2, b.1 (b.2.2 + C.one))).serve (walk b.1) ((b.2.1, b.1 b.2.2, b.1 (b.2.2 + C.one)), [])
def noted (A : C.Sys.Player α) := left start >>= fun b => (b, ·) <$> (walked A b).serve note []
theorem walked_calls {A : C.Sys.Player α} {h n} (hh : ∀ pk, Law.Calls C.hashes (A pk) h)
    (hn : ∀ pk, Law.Calls C.requests (A pk) n) (b) : Law.Calls Sum.isRight (walked A b) (h + n) := by
  have := calls_serve (c := Sum.isRight) (k₁ := 1) (k₂ := 1) (h := walk b.1) (by
    rintro ((x | x) | x | (a | g) | p) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact a.elim
    · trivial
    · exact p.elim) (hh (b.2.1, b.1 b.2.2, b.1 (b.2.2 + C.one))) (hn _) ((b.2.1, b.1 b.2.2, b.1 (b.2.2 + C.one)), [])
  rwa [one_mul, one_mul] at this
theorem fixed_start : fixed G (left start) =
    (unif (Equiv.Perm C.X)).bind fun π => (unif C.Seed).bind fun s => .pure (π, s, C.root G s) := by
  have := C.fixed_root G
  simp only [left] at this
  simp only [start, left, Hop.via_bind, Hop.fixed_bind, this, PMF.pure_bind]
  simp only [sample, Prog.via, fixed, PMF.bind_pure]
  rfl
/-- A spanned edge shows as a cycle among the listed hashes. -/
theorem spanned_le {A : C.Sys.Player α} {n} (hn : ∀ pk, Law.Calls C.requests (A pk) n) (π : Equiv.Perm C.X) (s : C.Seed) :
    mean (C.play G A s π) (fun u => ind (C.Spanned G (s, C.keyOf G s π) u.2)) ≤ ∑ t ∈ Finset.range (n + 1),
      mean (fixed G ((walked A (π, s, C.root G s)).serve note [])) fun r =>
        ind (Picks (Cycle (t := t) (C.root G s) (C.root G s + C.one)) r.2) := by
  have e : fixed G (walked A (π, s, C.root G s)) = (C.play G A s π).map fun u => (u.1, (s, C.keyOf G s π), u.2) :=
    fixed_serve (fun l => ((s, C.keyOf G s π), l)) (fun _ _ => rfl) (by
      rintro (x | (a | g) | p) l
      · rfl
      · exact a.elim
      · rfl
      · exact p.elim) _ []
  have e'' := congrArg (mean · fun r => ind (C.Spanned G (s, C.keyOf G s π) r.2.2 ∧ (C.asked r.2.2).length ≤ n)) ((fst_note G _ []).trans e)
  simp only [mean_map] at e''
  refine (mean_mono _ fun u hu => ind_mono fun h => ⟨h, asked_le (calls_strip (hn _)) u hu⟩).trans (e''.ge.trans ?_)
  rw [← mean_sum]
  refine mean_mono _ fun r hr => le_trans (ind_mono fun ⟨⟨x, l', sf, new, old, j⟩, len⟩ => ?_) (ind_exists_mem_le _ _)
  rw [fixed_note] at hr
  have inv := lawWith_serve_inv (k := walk π) (Inv := fun u (m : List ((C.PK × C.In) × C.X × C.X)) =>
    u.1 = (s, C.keyOf G s π) ∧ ∀ x ∈ C.asked u.2, ((u.1, x), C.edge G u.1 x) ∈ m) (by
      intro x u m h r hr
      rw [← fixed_note] at hr
      rcases x with (x | x) | x | (a | g) | p
      iterate 2
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨h.1, fun y hy => by simp [h.2 y hy]⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨h.1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ List.mem_cons_self) fun e => .tail _ (h.2 y e)⟩
      · exact a.elim
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
      · exact p.elim) _ (s := ((s, C.keyOf G s π), [])) (t := []) ⟨rfl, by simp [asked]⟩ r hr
  obtain ⟨t, ht, j, inj, mem, cyc⟩ := exists_cycle (C.edge G (s, C.keyOf G s π)) (C.asked l') new j
  have sub : C.asked l' <:+ C.asked r.1.2.2 := sf.filterMap _
  refine ⟨t, Finset.mem_range.2 (by have := sub.length_le; omega), fun i => (((s, C.keyOf G s π), j i), _),
    fun i => inv.1 ▸ inv.2 _ ((List.mem_cons.1 (mem i)).elim (fun e => e ▸ old) fun e => sub.subset e),
    fun a b e => inj (congrArg Prod.snd e), cyc⟩

/-- The geometric sum over the lengths of cycles. -/
theorem cycles_sum {m : ℝ} (m0 : 0 ≤ m) (hm : 2 * m * (C.N + 2) < C.N ^ 2) (k : ℕ) :
    ∑ t ∈ Finset.range k, ENNReal.ofReal (m ^ (t + 1)) * .ofReal ((2 * (C.N + 2) / C.N ^ 2) ^ (t + 1) / 2) ≤
      .ofReal (C.cycles m) := by
  have N0 : 0 < C.N := by exact_mod_cast Fintype.card_pos
  have x0 : 0 ≤ 2 * m * (C.N + 2) / C.N ^ 2 := by positivity
  have x1 : 2 * m * (C.N + 2) / C.N ^ 2 < 1 := (div_lt_one (by positivity)).2 hm
  have e (t : ℕ) : m ^ (t + 1) * ((2 * (C.N + 2) / C.N ^ 2) ^ (t + 1) / 2) =
      (2 * m * (C.N + 2) / C.N ^ 2) / 2 * (2 * m * (C.N + 2) / C.N ^ 2) ^ t := by
    rw [← mul_div_assoc, ← mul_pow, pow_succ]; ring
  simp only [← ENNReal.ofReal_mul (pow_nonneg m0 _), e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [cycles, ← div_div, div_eq_mul_inv _ (1 - _), ← tsum_geometric_of_lt_one x0 x1]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one x0 x1).sum_le_tsum _ fun t _ => pow_nonneg x0 t) (by positivity)
def real (D : C.Below α) : Prog C.Call C.Ans α :=
  sample (unif C.K) >>= fun k => D.via fun | .inl y => call y | .inr x => C.aes k x
def ideal (D : C.Below α) : Prog C.Call C.Ans α :=
  sample (unif (Equiv.Perm C.X)) >>= fun π => D.via fun | .inl y => call y | .inr x => pure (π x)
theorem prp_eq (D : C.Below Prop) : prp C.world C.aes D =
    C.world.Pr (real D) -
    C.world.Pr (ideal D) := by
  unfold prp real ideal
  congr 3 <;> funext k <;> congr 1 <;> funext x <;> cases x <;> rfl
theorem fixed_real (D : C.Below α) :
    fixed G (real D) =
      (unif C.K).bind fun k => fixed (both G (C.cipher G k) : (x : C.Call ⊕ C.X) → C.Boxed x) D :=
  congrArg _ (funext fun k => fixed_via (by rintro (y | x); exacts [rfl, C.fixed_aes G k x]) D)
theorem fixed_ideal (D : C.Below α) :
    fixed G (ideal D) =
      (unif (Equiv.Perm C.X)).bind fun π => fixed (both G π : (x : C.Call ⊕ C.X) → C.Boxed x) D :=
  congrArg _ (funext fun π => fixed_via (by rintro (y | x) <;> rfl) D)
theorem lists_le (A : C.Sys.Player C.Word) : C.Sys.chance C.world C.lists A ≤ C.world.Pr
    (real (C.lister.run A ())) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_true, ← add_zero (mean (C.world.law (real _)) _)]
  refine transfer_one _ _ _ _ _ _ _ _ fun ω g => ?_
  rw [fixed_lists, fixed_real, add_zero]
  simp only [fixed_lister, mean_bind, mean_map, mean_unif_prod]
  exact mean_mono _ fun k _ => mean_mono _ fun s _ => mean_mono _ fun u _ => ind_mono (Or.imp_left fun h => ⟨k, h, rfl⟩)
theorem ideal_le {A : C.Sys.Player C.Word} {h n g g'} (B : C.Budget A h n g g')
    (hm : 2 * (h + n + 1 : ℝ) * (C.N + 2) < C.N ^ 2) : C.world.law
    (ideal (C.lister.run A ())) True ≤
    .ofReal (C.cycles (h + n + 1)) + (rho C.X (2 * (n + 1) + 2) * ((g + g' : ℕ) * (Fintype.card C.X : ℝ≥0∞)⁻¹) +
      Fintype.card C.K * ((Fintype.card C.X).descFactorial 2 : ℝ≥0∞)⁻¹) := by
  have c₁ (pk) : Law.Calls C.hashes (whole A pk) h := Hop.calls_add (m := 0) (B.hash pk) fun _ => calls_map (finish_calls _ _).1 _
  have c₂ (pk) : Law.Calls C.requests (whole A pk) (n + 1) :=
    Hop.calls_add (B.ask pk) fun _ => calls_map (finish_calls _ _).2.1 _
  have c₃ (pk) : Law.Calls C.guesses (whole A pk) (g + g') :=
    calls_bind_leaves (B.guess pk) (B.list pk) fun _ l => calls_map (calls_mono (finish_calls _ _).2.2 l) _
  rw [← mean_ind_true]
  refine (transfer _ _ _ (Finset.range (n + 1 + 1)) _ _ _ (fun _ => noted (whole A))
    (fun t r => ind (Picks (Cycle (t := t) r.1.2.2 (r.1.2.2 + C.one)) r.2.2)) _ fun ω g => ?_).trans (add_le_add_left ?_ _)
  · generalize both (C.tab ω) g = G
    simp only [fixed_ideal, fixed_lister, noted, Hop.fixed_bind, fixed_start, Hop.fixed_map, mean_bind, mean_map, mean_pure,
      ← mean_sum]
    rw [mean_comm, mean_comm (unif (Equiv.Perm C.X)), ← mean_add_const]
    refine mean_mono _ fun s _ => ?_
    have a := guess_perm (G := G) s (p := fun pk => (whole A pk).via (strip G)) (fun pk => calls_strip (c₂ pk))
      fun pk => calls_strip (c₃ pk)
    refine le_trans ?_ (add_le_add_right (add_le_add a (fits_le (G := G) s)) _)
    rw [← mean_add, ← mean_add]
    refine mean_mono _ fun π _ => ?_
    rw [mean_sum, ← add_assoc]
    refine le_trans ?_ (add_le_add_left (add_le_add_left (spanned_le c₂ π s) _) _)
    refine (mean_ind_or_le _ _ _).trans ((add_comm _ _).le.trans (add_le_add ((hit_le A s π).trans ?_)
      (mean_le _ fun u _ => ind_mono fun ⟨k, _, e⟩ => ⟨k, e⟩)))
    exact (mean_mono _ fun u _ => ind_mono fun e => (Classical.em _).imp_right fun k => ⟨e, k⟩).trans (mean_ind_or_le _ _ _)
  · refine le_trans (Finset.sum_le_sum fun t _ => ?_) (cycles_sum (by positivity) hm _)
    refine (picks_le (fun b : Equiv.Perm C.X × C.Seed × C.X => Cycle (t := t) b.2.2 (b.2.2 + C.one)) _ start
      (walked_calls c₁ c₂) fun b => cycle_rare _ _ t).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast]; push_cast; rw [add_assoc]
end Setting
open Setting

theorem listing : Listing := by
  intro C A h n g g' B hn hm
  have N2 : (4 : ℝ) ≤ C.N := by exact_mod_cast (show 4 ≤ Fintype.card C.X by omega)
  have d0 : 0 < (Fintype.card C.X).descFactorial (2 * n + 4) := Nat.descFactorial_pos.2 hn
  have c0 : 0 ≤ C.cycles (h + n + 1) := by
    have : 2 * (h + n + 1 : ℝ) * (C.N + 2) / C.N ^ 2 < 1 := (div_lt_one (by positivity)).2 hm
    exact div_nonneg (by positivity) (by linarith)
  have d2 : ((Fintype.card C.X).descFactorial 2 : ℝ) = C.N * (C.N - 1) := by
    rw [Nat.cast_descFactorial_two]
  have r0 : 0 ≤ C.ratio (2 * n + 4) := by unfold ratio; positivity
  have k0 : 0 < C.N * (C.N - 1) := mul_pos (by linarith) (by linarith)
  have i := (ideal_le B hm).trans (le_of_eq (show _ = ENNReal.ofReal (C.cycles (h + n + 1) +
      (C.ratio (2 * n + 4) * (g + g') / C.N + Fintype.card C.K / (C.N * (C.N - 1)))) by
    rw [ENNReal.ofReal_add c0 (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ← d2,
      ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_div_of_pos (by rwa [d2]), ENNReal.ofReal_mul r0, ratio,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast d0), ENNReal.ofReal_pow (by linarith), ← Nat.cast_add g]
    simp only [ENNReal.ofReal_natCast, rho, div_eq_mul_inv, mul_assoc]; rfl))
  have := Env.pr_le_ofReal _ (by positivity) i
  have := lists_le A
  rw [prp_eq]; linarith
end Vrf.Symmetric.AesSum
