import Vrf.Vole.AesHide.Proof.Quantum.Veil
import Vrf.Vole.AesHide.Proof.Quantum.Throng
import Vrf.Vole.AesHide.Proof.Quantum.Api
import Vrf.Vole.AesHide.Proof.Tests
import Vrf.Vole.AesHide.Proof.World
/-! # The simulator is the last desk until more than ν keys or tags are equal -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α β : Type} {RG : G → Type} {side : Qrom.Table RG} {wit : Wits (S := P.S) P.R RG} {ν : ℕ}

def Shelf.Full (ν : ℕ) (l : Shelf P) : Prop := (∃ k, ν < l.keyed k) ∨ ∃ t, ν < l.tagged t
theorem noDraw_of_reads {Q : Type} {R : Q → Type} {a o : Q → Bool} {p : Prog Q R β} {j : ℕ} (h : Qrom.Reads a o p j) : NoDraw p := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask x f ih => exact fun r => ih r (h.2.2 r)
theorem fixed_twice {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : Qrom.Table R'')
    (f : (x : Q') → Prog Q'' R'' (R' x)) (k : (x : Q) → Prog Q' R' (R x)) (g' : Qrom.Table R)
    (e : ∀ x, fixed g ((k x).via f) = .pure (g' x)) (p : Prog Q R β) : fixed g ((p.via k).via f) = fixed g' p := by
  induction p with
  | ret => rfl
  | draw ω c ih => exact congrArg _ (funext ih)
  | ask x c ih => erw [via_bind, fixed_bind, e, PMF.pure_bind, ih]; simp only [fixed]
theorem fixed_mapped {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : Qrom.Table R') (f : (x : Q) → Prog Q' R' (R x)) (k : α → β)
    (p : Prog Q R α) : fixed g ((k <$> p).via f) = (fixed g (p.via f)).map k := by
  erw [via_bind, fixed_bind]; rfl
theorem noDraw_replies (hw : ∀ s, NoDraw (wit s)) (c) : NoDraw (replies wit c) := by
  have l (s) : NoDraw (Core.left (wit s) : World RG (V P) _) := noDraw_via (fun _ => noDraw_call _) (hw s)
  rcases c with (c | c | c | c) | c
  exacts [noDraw_call _, noDraw_call _, noDraw_map _ (l _), noDraw_map _ (l _), noDraw_map _ (l _)]
theorem fixed_answer (hw : ∀ s, NoDraw (wit s)) (hν : 0 < ν) (g : Ω P) {l : Shelf P} (ok : l.Ok side wit) (few : ¬ l.Full ν) (z) :
    fixed (Math.join side (tab g)) ((answer ν l z).via (replies wit)) = .pure (tab (view side wit g l) z) := by
  rw [fixed_eq_val _ (noDraw_via (noDraw_replies hw) (noDraw_of_reads (reads_plain hν l z)))]
  refine congrArg _ (ev_answer g l ok ν z ?_)
  rcases z with z | z | z; exacts [Nat.zero_le _, not_lt.1 fun h => few (.inl ⟨_, h⟩), not_lt.1 fun h => few (.inr ⟨_, h⟩)]
theorem tab_cover (D : Links) (B u : Ω P) (z) : tab (cover D.five (patch D.places B u)) z =
    ((D.at z).or (if D.Starts z then some (tab B z) else none)).getD (tab u z) := by
  rcases z with z | z | z
  · cases z <;> simp [tab, cover, patch, Links.five, Links.at, Links.places, Links.Starts, region] <;> split <;> simp [*]
  · simp [tab, cover, patch, Links.at, Links.places, Links.Starts, region]
  · simp only [tab, cover, patch, Links.at, Links.places, Links.Starts, region]
    by_cases a : z.1 = D.1 ∨ z.1 = D.2.2.2 <;> simp [a]
variable [Fintype (Pt P)]
theorem fixed_keep (hw : ∀ s, NoDraw (wit s)) (hν : 0 < ν) (g : Ω P) {l : Shelf P} (ok : l.Ok side wit) (few : ¬ l.Full ν) (s σ) :
    fixed (Math.join side (tab g)) ((keep ν l s σ).via (replies wit)) =
      (lots σ).bind fun t => (unif (Open P × P.S.Draws)).map fun x => keptOn s t x (view side wit g l) := by
  simp only [keep, via_bind, via_sample, fixed_bind, Math.fixed_sample]
  refine congrArg _ (funext fun t => congrArg _ (funext fun x => ?_))
  simp only [keptOn, comp]
  generalize (faker P).found t.plan = f
  rcases f with _ | y
  · rfl
  simp only [Option.elim_some, Option.map_some]
  generalize hp : rest s 0 (t.plan, x) y.1 y.2 = p
  have nd : NoDraw p := hp ▸ noDraw_rest s 0 (t.plan, x) y.1 y.2
  have vr (ω : Ω P) : made ω s 0 (t.plan, x) y.1 y.2 = val (tab ω) p := hp ▸ (val_rest ω s 0 (t.plan, x) y.1 y.2).symm
  rw [vr]
  clear vr hp
  refine (fixed_mapped ..).trans ?_
  rw [fixed_twice _ _ _ (tab (cover t.D.five (patch t.D.places t.B (view side wit g l)))), fixed_eq_val _ (noDraw_record nd _),
    val_record, List.append_nil, PMF.pure_map]
  intro z
  rw [tab_cover]
  rcases Option.or _ _ with _ | v; exacts [fixed_answer hw hν g ok few z, rfl]
variable (side wit) in
/-- The last desk, with all that the simulator keeps. -/
def lastDesk (s : P.St) (u : Ω P) : PMF ((Dg × Option (Kept P)) × Ω P) :=
  (witOf side wit s).elim ((unif Dg).map fun σ => ((σ, none), setSalt s σ u)) (final s · u)
def shownOf (a : Dg × Option (Kept P)) : Option (Proof (ops P)) := a.2.map (·.m.π)
theorem mem_lastDesk {s u r} (h : r ∈ (lastDesk side wit s u).support) :
    r.2 = after s ((witOf side wit s).getD 0) r.1.1 r.1.2 u ∧ ∀ y ∈ r.1.2, y.m.s = s ∧ (witOf side wit s).isSome := by
  unfold lastDesk at h
  cases e : witOf side wit s <;> rw [e] at h
  · obtain ⟨σ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨rfl, nofun⟩
  · obtain ⟨σ, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨t, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    refine ⟨rfl, fun y hy => ⟨?_, rfl⟩⟩
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hy; rfl
theorem sim_until (hw : ∀ s, NoDraw (wit s)) (hν : 0 < ν) (g : Ω P) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) (out : Prop → Prop) :
    mean (fixed (Math.join side (tab g)) ((simulate ν p).via (replies wit))) (fun a => ind (out a)) ≤
      mean (lawWith (stand side tab shownOf (lastDesk side wit)) p ([], g)) (fun r => ind (out r.1)) +
        mean (lawWith (stand side tab shownOf (lastDesk side wit)) p ([], g)) fun r => ind (Shelf.Full ν r.2.1) := by
  have e : fixed (Math.join side (tab g)) ((simulate ν p).via (replies wit)) =
      (lawWith (fun x l => fixed (Math.join side (tab g)) ((simHost ν x l).via (replies wit))) p []).map Prod.fst := Moves.fixed_served ..
  rw [e, mean_map]
  refine (Late.Proof.until' _ _ _ _ _ _ (stand side tab shownOf (lastDesk side wit)) Prod.fst
    (fun t => t.2 = view side wit g t.1 ∧ Shelf.Ok side wit t.1) (fun t => Shelf.Full ν t.1) p (fun r => ind (out r.1)) ([], g)
    ⟨rfl, by simp [Shelf.Ok]⟩ (fun x t i r hr => ?_) (fun x t i few => ?_) fun _ => ind_le_one _).2.trans
    (add_le_add (mean_mono _ fun _ _ => mul_le_of_le_one_right' (ind_le_one _)) le_rfl)
  · cases x with
    | prove s _ =>
      simp only [stand] at hr
      rcases e : t.1.find? _ with _ | y <;> rw [e] at hr
      · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨h1, h2⟩ := mem_lastDesk ha
        refine ⟨⟨by rw [h1, i.1]; rfl, List.forall_mem_cons.2 ⟨h2, i.2⟩⟩, ?_⟩
        rintro (⟨k, h⟩ | ⟨k, h⟩)
        exacts [.inl ⟨k, h.trans_le (List.countP_cons.ge.trans' (Nat.le_add_right ..))⟩,
          .inr ⟨k, h.trans_le (List.countP_cons.ge.trans' (Nat.le_add_right ..))⟩]
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, id⟩
    | _ => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, id⟩
  · obtain ⟨l, u⟩ := t
    obtain ⟨rfl, ok⟩ : u = view side wit g l ∧ _ := i
    cases x with
    | other x => exact PMF.pure_map ..
    | hash z =>
      simp only [stand, simHost, PMF.pure_map]
      erw [via_bind, fixed_bind, fixed_answer hw hν g ok few, PMF.pure_bind]; rfl
    | prove s _ =>
      simp only [stand, simHost]
      rcases l.find? _ with _ | y
      swap; · exact PMF.pure_map ..
      have said : fixed (Math.join side (tab g)) (replies wit (.inl (.said s))) = .pure ((val side (wit s)).map (·.2)) := by
        rw [fixed_eq_val _ (noDraw_replies hw _)]; simp only [replies, Wits.answer, val_map, val_side]
      simp only [via_bind, via_sample, via_call, fixed_bind, Math.fixed_sample, said, PMF.pure_bind, Option.elim_none, lastDesk, witOf]
      refine ext_mean fun φ => ?_
      cases val side (wit s) with
      | none => simp only [Option.map_none, Option.elim_none, mean_bind, mean_map, via_pure, Math.fixed_pure, mean_pure, shownOf, Prod.map, id]
      | some x =>
        simp only [Option.map_some, Option.elim_some, final, mean_bind, mean_map, fixed_keep hw hν g ok few,
          via_pure, Math.fixed_pure, mean_pure, shownOf, Prod.map, id]
theorem lastDesk_eq : (fun s u => (lastDesk side wit s u).map fun r => (shownOf r.1, r.2)) = serving (witOf side wit) final₀ :=
  funext₂ fun s u => by
    unfold lastDesk serving
    cases witOf side wit s; exacts [PMF.map_comp .., rfl]
theorem lastDesk_le {ε : ℝ≥0∞} {S : Kept P → Prop} (s : P.St) (u : Ω P)
    (h : ∀ σ x, mean (lots σ) (fun t => ind (∃ y ∈ keptOn s t x u, S y)) ≤ ε) :
    mean (lastDesk side wit s u) (fun r => ind (∃ y ∈ r.1.2, S y)) ≤ ε := by
  unfold lastDesk
  cases witOf side wit s with
  | none => simp [mean_map]
  | some w =>
    simp only [Option.elim_some, final, mean_bind, mean_map]
    exact mean_le _ fun σ _ => (mean_comm ..).trans_le (mean_le _ fun x _ => h σ x)
theorem key_rare (s u k) : mean (lastDesk side wit s u) (fun r => ind (∃ y ∈ r.1.2, ∃ j, y.m.key j = k)) ≤ keys P / 2 ^ 128 := by
  refine lastDesk_le s u fun σ x => ?_
  simp only [lots, mean_bind, mean_map]
  refine mean_le _ fun D _ => le_trans (mean_mono _ (g' := fun B : Ω P => ind (∃ j, B.2.2 σ (num (addr P j)) = k)) fun B _ =>
    mean_le _ fun r _ => mean_le _ fun a _ => ind_mono ?_) ?_
  · rintro ⟨y, hy, j, e⟩
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    refine ⟨j, .trans ?_ ((made_key ..).symm.trans e)⟩
    simp [cover, patch, Links.five, Links.places, region]
  · rw [← card_Slot, div_eq_mul_inv]
    refine mean_exists_le _ _ fun j => ?_
    have := key_le (P := P) (D := []) (σ := σ) nofun (num (addr P j)) k
    simpa only [upon_nil, mean_const, mul_one, μ] using this
theorem tag_rare (s u k) : mean (lastDesk side wit s u) (fun r => ind (∃ y ∈ r.1.2, y.tag = k)) ≤ 1 / 2 ^ 128 := by
  refine lastDesk_le s u fun σ x => ?_
  simp only [lots, mean_bind, mean_map]
  refine mean_le _ fun D _ => mean_le _ fun B _ => mean_le _ fun r _ => le_trans (mean_mono _ (g' := fun a : Blk × Blk => ind (a.1 = k)) fun a _ =>
    ind_mono ?_) (mean_shift _ (fun t => Equiv.addRight (t, 0)) (fun _ _ => rfl) k)
  rintro ⟨y, hy, e⟩
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hy; exact e
end Vrf.Vole.Cipher
