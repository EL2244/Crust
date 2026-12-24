import Vrf.Math.Late.Proof.Planted
/-! # Planting by slots -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_call fixed_sample)
attribute [-instance] instDecidableEqSum
variable {G Z St P K A α : Type} {RG : G → Type} {V : Z → Type}

namespace Slots
variable (Γ : Slots V St P K)
/-- A note keeps the record of the right game and the writes of the left. -/
abbrev Note (V : Z → Type) (P K : Type) := Out V P K × Over V
def blank : Note V P K := (⟨none, none, fun _ => none, False⟩, fun _ => none)
def note (k : K) (w : Γ.W) (r : Option P × Over V × Over V) : Note V P K := (⟨r.1, some k, r.2.2, Γ.stuck w⟩, r.2.1)
def leftOf (y : Note V P K) : Out V P K := ⟨y.1.reply, y.1.key, y.2, False⟩
def Used (l : Notes St (Note V P K)) (k : K) : Prop := ∃ e ∈ l, k ∈ e.2.1.key
def tapeR (g : Table V) (s : St) (l : Notes St (Note V P K)) : Prog (K ⊕ K) Γ.Cell (Note V P K) :=
  sample (Γ.pick g s) >>= fun y => y.elim (pure blank) fun y =>
    take Γ.cells (Used l y.1) (.inl y.1) >>= fun w => Γ.note y.1 w <$> sample (Γ.both y.1 y.2 s w g)
def Fits (g : Table V) (l : Notes St (Note V P K)) (T : Over Γ.Cell) : Prop :=
  (∀ k, T (.inr k) = none) ∧ (∀ k, ¬ Used l k → T (.inl k) = none) ∧ ∀ y ∈ l, y.2 = blank ∨ ∃ k r w x,
    some (k, r) ∈ (Γ.pick g y.1).support ∧ w ∈ (Γ.cell k).support ∧ x ∈ (Γ.both k r y.1 w g).support ∧ y.2 = Γ.note k w x ∧
      (¬ Bad (read Prod.fst l) → T (.inl k) = some w)
theorem spoilt {l : Notes St (Note V P K)} (y) (b : Bad (read Prod.fst l)) : Bad (read Prod.fst (y :: l)) := bad_cons.2 (.inl b)
theorem twice {l : Notes St (Note V P K)} {k} (u : Used l k) (s w x) : Bad (read Prod.fst ((s, Γ.note k w x) :: l)) :=
  let ⟨_, he, h⟩ := u; bad_cons.2 (.inr (.inr ⟨k, rfl, _, List.mem_map_of_mem he, h⟩))

theorem fits_keeps (g s l T) (i : Γ.Fits g l T) :
    ∀ r ∈ (lawWith (rand Γ.cells) (Γ.tapeR g s l) T).support, Γ.Fits g ((s, r.1) :: l) r.2 := fun r hr => by
  rw [tapeR, lawWith_sample_seq] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have old {e} (k) (hk : ¬ Used (e :: l) k) : T (.inl k) = none := i.2.1 k fun ⟨e, he, h⟩ => hk ⟨e, List.mem_cons_of_mem _ he, h⟩
  cases y with
  | none =>
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨i.1, old, List.forall_mem_cons.2 ⟨.inl rfl, fun y hy => (i.2.2 y hy).imp_right ?_⟩⟩
    exact fun ⟨k, r, w, x, a, b, c, d, e⟩ => ⟨k, r, w, x, a, b, c, d, fun n => e fun m => n (spoilt _ m)⟩
  | some y =>
    rw [Option.elim_some, take_law _ (i.2.1 _)] at hr
    obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨hv, e⟩ := mem_lawWith_sample.1 hv
    simp only [e]
    refine ⟨fun k => ?_, fun k hk => ?_, List.forall_mem_cons.2 ⟨.inr ⟨y.1, y.2, w, v.1, hy, hw, hv, rfl, fun n => ?_⟩,
      fun e he => (i.2.2 e he).imp_right ?_⟩⟩
    · split_ifs
      exacts [i.1 k, (update_of_ne (by simp) ..).trans (i.1 k)]
    · have ne : k ≠ y.1 := fun e => hk ⟨_, List.mem_cons_self, by simp [e, note]⟩
      split_ifs
      exacts [old k hk, (update_of_ne (by simpa using ne) ..).trans (old k hk)]
    · rw [if_neg fun u => n (Γ.twice u ..), update_self]
    · refine fun ⟨k, r, w', x, a, b, c, d, f⟩ => ⟨k, r, w', x, a, b, c, d, fun n => ?_⟩
      have u : ¬ Used l y.1 := fun u => n (Γ.twice u ..)
      rw [if_neg u, update_of_ne (by simpa using fun h : k = y.1 => u ⟨e, he, by simp [d, note, h]⟩)]
      exact f fun m => n (spoilt _ m)
theorem tapeR_law (g s l T) (i : Γ.Fits g l T) (ψ : Out V P K → ℝ≥0∞) :
    mean (lawWith (rand Γ.cells) (Γ.tapeR g s l) T) (fun r => ψ r.1.1) = mean (Γ.serveR g s) ψ := by
  simp only [tapeR, serveR, mean_lawWith_sample_seq, mean_bind]
  refine congrArg _ (funext fun y => ?_)
  cases y with
  | none => simp [lawWith_ret, blank]
  | some y =>
    simp only [Option.elim_some, take_law _ (i.2.1 _), mean_bind, mean_lawWith_map, mean_lawWith_sample, mean_map]
    rfl

variable {Γ} {τ good ε} (ok : Γ.Ok τ good ε) [Fintype K]
include ok
theorem rare {g} (hg : good g) (z l T) (i : Γ.Fits g l T) (n : ¬ Bad (read Prod.fst l)) :
    mean (pi Γ.cells) (fun c => ind (view (read leftOf l) (Γ.planted (fill T c) g) z ≠ view (read Prod.fst l) g z)) ≤ .ofReal ε := by
  simp only [view_read]
  cases e : Γ.slot z with
  | none =>
    rw [findSome_congr (f' := fun y => y.2.1.writes z) fun y hy => ?_]
    · simp [plantedOn, e, ind]
    · rcases i.2.2 y hy with h | ⟨k, r, w, x, -, -, c, d, -⟩
      · rw [h]; rfl
      · rw [d]; exact (ok.own _ _ _ _ _ x c z).1 e
  | some k =>
    have off (y) (hy : y ∈ l) (h : k ∉ y.2.1.key) : (leftOf y.2).writes z = none ∧ y.2.1.writes z = none := by
      rcases i.2.2 y hy with h | ⟨k', r, w, x, -, -, c, d, -⟩
      · rw [h]; exact ⟨rfl, rfl⟩
      · rw [d] at h ⊢; exact (ok.own _ _ _ _ _ x c z).2 k e fun e => h (by simp [note, e])
    simp only [plantedOn, e, Option.elim_some, if_true, sown, fill, i.1, Option.getD_none]
    by_cases u : Used l k
    · obtain ⟨y, hy, h⟩ := u
      have one (y') (hy' : y' ∈ l) := (Classical.em (k ∈ y'.2.1.key)).imp (fun h' => one_key Prod.fst n hy' hy h' h) (off y' hy')
      rw [findSome_one hy fun x hx => (one x hx).imp_right (·.1), findSome_one hy fun x hx => (one x hx).imp_right (·.2)]
      rcases i.2.2 y hy with h' | ⟨k', r, w, x, a, b, c, d, f⟩
      · simp [h', blank] at h
      obtain rfl : k' = k := by simpa [d, note] using h
      rw [f n, Tape.pi_update Γ.cells (.inr k')]
      simp only [update_self, Option.getD_some, mean_const, d]
      exact ok.after g _ _ r a w b (fun s => n (.inr ⟨_, List.mem_map_of_mem hy, by simpa [d, note] using s⟩)) hg x c z e
    · have no (y) (hy : y ∈ l) := off y hy fun h => u ⟨y, hy, h⟩
      rw [List.findSome?_eq_none_iff.2 fun y hy => (no y hy).1, List.findSome?_eq_none_iff.2 fun y hy => (no y hy).2, i.2.1 k u,
        pi_two Γ.cells (.inl k) (.inr k)]
      simpa [cells] using ok.before k g z hg e
theorem step_below {c} (hc : c ∈ (pi Γ.cells).support) (g s l) (ψ : Out V P K → ℝ≥0∞) :
    mean (fixed c (Γ.tapeR g s l)) (fun y => ψ (leftOf y) * ind (¬ Bad (read Prod.fst ((s, y) :: l)))) ≤
      mean (fixed (fun k => (Γ.sown c g k).1) (Γ.tapeL (Γ.planted c g) s (read leftOf l))) ψ := by
  simp only [tapeR, tapeL, fixed_seq, fixed_sample, mean_bind]
  rw [ok.pick (Γ.planted c g) g fun z e => by simp [plantedOn, e]]
  refine mean_mono _ fun y hy => ?_
  cases y with
  | none => simp only [Option.elim_none, fixed_pure, mean_pure]; exact mul_le_of_le_one_right' (ind_le_one _)
  | some y =>
    simp only [Option.elim_some, fixed_seq, mean_bind, Math.fixed_map, fixed_sample, mean_map]
    by_cases u : Used l y.1
    · exact (mean_le _ fun w _ => mean_le _ fun x _ => by rw [ind_neg (not_not.2 (Γ.twice u ..)), mul_zero]).trans zero_le
    have u' : ¬ ∃ e ∈ read leftOf l, y.1 ∈ e.2.key := fun ⟨_, he, h⟩ => by
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 he; exact u ⟨e, he', h⟩
    simp only [take, if_neg u, if_neg u', fixed_call, mean_pure]
    by_cases st : Γ.stuck (c (.inl y.1))
    · exact (mean_le _ fun x _ => by
        rw [ind_neg, mul_zero]; exact not_not.2 (.inr ⟨_, List.mem_cons_self, st⟩)).trans zero_le
    rw [ok.near _ _ _ _ _ _ (near_sown ok c g y.1), sown,
      ok.agree g s _ _ hy _ (mem_pi hc (.inl y.1)) _ (mem_pi hc (.inr y.1)) st, mean_map]
    exact mean_mono _ fun x _ => mul_le_of_le_one_right' (ind_le_one _)
end Slots

theorem plantsCost [Fintype K] (side : Table RG) (once τ good) (Γ : Slots V St P K) (p : Asker RG V St Unit P Prop) {j q d h : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (ok : Γ.Ok τ good ε) (cnt : Plays j q d h p) : |won (play side once τ Γ.serveL p) - won (play side once τ Γ.serveR p)| ≤
      cost j q d h ε + lost (play side once τ Γ.serveR p) + (mean τ fun g => ind (¬ good g)).toReal := by
  have := gap_le (play side once τ Γ.serveL p) (play side once τ Γ.serveR p) (e := .ofReal (cost j q d h ε) +
    mean (play side once τ Γ.serveR p) (fun r => ind (Bad r.2)) + mean τ fun g => ind (¬ good g))
    (by simp [mean_ind_ne_top]) fun out => ?_
  · rwa [ENNReal.toReal_add (by simp [mean_ind_ne_top]) (mean_ind_ne_top _ _),
      ENNReal.toReal_add (by simp) (mean_ind_ne_top _ _), ENNReal.toReal_ofReal (cost_nonneg hε)] at this
  simp only [play, mean_bind, ← Γ.tapeL_eq side once _ p fun r => ind (out r.1)]
  rw [← Slots.law_all ok fun x g => mean (lawWith (counter side once (·.reply) (view · g) fun s l => fixed x (Γ.tapeL g s l)) p [])
    fun r => ind (out r.1), ← add_assoc, ← add_assoc, ← mean_add_const, ← mean_add]
  refine mean_le_add_bad _ (fun _ => mean_ind_le_one _ _) fun g _ hg => ?_
  refine (mean_le_add_bad (g' := fun r : Prop × Book V St P K => ind (out r.1 ∧ ¬ Bad r.2)) _ (fun _ => ind_le_one _)
    fun r _ n => ind_mono fun o => ⟨o, n⟩).trans (add_le_add ?_ le_rfl)
  rw [desk_eq, ← clerk_fresh (rep := (·.1.reply)) (look := fun l => view (read Prod.fst l) g) Prod.fst Γ.cells (fun _ => rfl)
    (fun _ => rfl) (Inv := Γ.Fits g) (by simp [Slots.Fits]) (fun s l T _ => Γ.fits_keeps g s l T) fun s l T _ => Γ.tapeR_law g s l T]
  refine (clerk_late Γ.cells (fun l c => view (read Slots.leftOf l) (Γ.planted c g)) (bad := fun l => Bad (read Prod.fst l)) hε
    (Inv := Γ.Fits g) (by simp [Slots.Fits]) (fun s l T _ => Γ.fits_keeps g s l T) (fun y l => Slots.spoilt y)
    (Slots.rare ok (not_not.1 hg)) p cnt out).trans (add_le_add (mean_mono _ fun c hc => ?_) le_rfl)
  exact le_trans (by exact le_rfl) <| counter_below (sv := fun s l => fixed c (Γ.tapeR g s l)) (bad := fun l => Bad (read Prod.fst l))
    (sv' := fun s l => fixed (fun k => (Γ.sown c g k).1) (Γ.tapeL (Γ.planted c g) s l)) Slots.leftOf (fun _ => rfl) (fun _ => rfl) (fun y l => Slots.spoilt y)
    (fun s l _ => Slots.step_below ok hc g s l) p out
theorem Proof.plants : Plants := fun _ _ _ _ _ _ _ _ side once τ good Γ p _ _ _ _ _ hε ok cnt =>
  (plantsCost side once τ good Γ p hε ok cnt).trans (add_le_add (add_le_add cost_le le_rfl) le_rfl)
end Vrf.Late
