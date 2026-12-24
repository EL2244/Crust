import Vrf.Ring.Quantum.Proof.SoundSim
import Vrf.Vole.Quantum.Main
/-! # Soundness beside simulated proofs -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk Vrf.Nizk.Digests Symmetric.Keys
open Quantum (Tabled)
open scoped ENNReal
variable {Q Q' G α : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type}
theorem reads_via {o : Q → Bool} {o' : Q' → Bool} {f : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Reads Qrom.all o' (f x) (o x).toNat)
    {p : Prog Q R α} {k} (c : Reads Qrom.all o p k) : Reads Qrom.all o' (p.via f) k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact c.elim
  | ask x p ih => exact ((h x).bind fun v => ih v (c.2.2 v)).mono (by have := c.2.1; omega)
theorem lawCalls_via {o : Q → Bool} {o' : Q' → Bool} {f : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Law.Calls o' (f x) (o x).toNat)
    {p : Prog Q R α} {k} (c : Law.Calls o p k) : Law.Calls o' (p.via f) k := by
  induction p generalizing k with
  | ret => trivial
  | draw p f ih => exact fun b hb => ih b (c b hb)
  | ask x p ih => exact lawCalls_mono (lawCalls_bind (h x) fun v => ih v (c.2 v)) (by have := c.1; omega)
theorem reads_own {p : Prog Q R α} {k} (c : Reads Qrom.all Qrom.all p k) : Reads Qrom.all Sum.isRight (own (RG := RG) p) k :=
  reads_via (f := fun z => call (R := Two RG R) (.inr z)) (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) c
theorem lawCalls_own {p : Prog Q R α} {k} (c : Law.Calls Qrom.all p k) : Law.Calls Sum.isRight (own (RG := RG) p) k :=
  lawCalls_via (f := fun z => call (R := Two RG R) (.inr z)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) c
theorem lawCalls_up (p : Prog Q R α) : Law.Calls Sum.isRight (up (R' := RG) p) 0 :=
  lawCalls_via (o := fun _ => false) (f := fun z => call (R := Two R RG) (.inl z)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0).law
namespace Scheme
variable {W : Ideal.World} {K X M V : Type} {S : Scheme W K X M V} (T : S.Told)
theorem Told.ask_reads (l : T.Lifts) (u z) : Reads Qrom.all Qrom.all (T.ask (fun _ => none) u z) 1 :=
  reads_via (fun | .inl _ => ⟨rfl, le_rfl, fun _ => trivial⟩ | .inr _ => trivial) (l u z).2
/-- The attacker and the simulator are one counted program. -/
theorem Told.bare_counted [∀ z, Nonempty (S.RZ z)] (l : T.Lifts) {k} (hk : ∀ x u, Law.Calls Qrom.all (T.simulate x u) k) (E : Env G RG)
    {B : S.Wants RG Unit α} {q d h n} (f : B.Fits S q d h n) : Counted Qrom.all Sum.isRight 1 q d (h + n * k) (B.serve T.bare (T.start, [])) := by
  have ne : ∀ c : Nizk.Ask (W.Z ⊕ G) S.Z S.St Unit, Nonempty (c.Reply (Two W.R RG) S.RZ S.Pf) := fun
    | .other (.inl z) => ⟨W.g W.μ.support_nonempty.some z⟩
    | .other (.inr g) => ⟨(E.answer g E.start.support_nonempty.some).support_nonempty.some.1⟩
    | .hash _ => inferInstance | .prove .. => ⟨none⟩
  have : Nonempty (α × T.τ × List S.St) := ⟨(val (fun _ => Classical.arbitrary _) B, T.start, [])⟩
  have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 B f.1
  have := playing.2.1 Unit Unit _ _ α _ _ _ _ ⟨_, fun _ => pure ((), T.start, []), T.bare (RG := RG), fun a s => pure (a, s)⟩ _ _ Qrom.all Sum.isRight
    1 q d h 1 0 (k * n) 0 played (fun
      | .other g, s, _ => ⟨call (R := Two (Two W.R RG) S.RZ) (.inl g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨_, reads_own (T.ask_reads l s.1 z), rfl⟩)
    (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, u, _ => (Nat.zero_add k) ▸ lawCalls_bind (lawCalls_map _ (lawCalls_up _)) fun x => lawCalls_map _ (lawCalls_own (hk x u.1))
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) f.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + k * n + 0 + 1 * h = h + n * k by ring] at this
  exact this.same (.of_eq (bind_pure _).symm)
variable {r : (z : S.Z) → Prog Q R (S.RZ z)}
theorem Told.lies_down (n : ∀ s, NoDraw (S.inst s).prog) {E₀ : Env S.Z S.RZ} {N : Env Q R} (m : Made E₀ N r) (E : Env G RG) (B) {b : ℝ}
    (b0 : 0 ≤ b) (h : ∀ ω, (Core.beside N E).Pr ((B.serve T.bare (T.start, [])).via (S.down r ω) >>= fun x =>
      let s := (x.1.1, (S.inst x.1.1).val ω); Core.left ((fun ok => ok = true ∧ x.1.1 ∉ x.2.2 ∧ ¬ ∃ w, S.rel s w) <$>
        (S.Γ.verify s x.1.2).via fun z => (T.ask (fun _ => none) x.2.1 z).via r)) ≤ b) : T.lies E E₀ B ≤ b := by
  refine wide_le m E _ b0 fun ω => le_trans (le_of_eq (congrArg _ ?_)) (h ω)
  simp only [via_bind, full_down _ _ _ n, pure_bind, own_down, left_map, via_pure, via_via]
  rfl
/-- What holds of the simulator's state after each request holds at the end. -/
theorem Told.bare_keeps (n : ∀ s, NoDraw (S.inst s).prog) (hr : ∀ z, NoDraw (r z)) (ω) (g : Table (Two R RG)) {I : T.τ × List S.St → Prop}
    (i : I (T.start, [])) (k : ∀ s u, I u → ∀ y ∈ (fixed (fun z => val (fun x => g (.inl x)) (r z)) (T.simulate (s, (S.inst s).val ω) u.1)).support,
      I (y.2, s :: u.2)) (B : S.Wants RG Unit α) : ∀ x ∈ (fixed g ((B.serve T.bare (T.start, [])).via (S.down r ω))).support, I x.2 := by
  rw [via_serve]
  refine serve_keeps g (fun c u a y hy => ?_) B i
  cases c with
  | prove s _ =>
    simp only [Told.bare, via_bind, full_down _ _ _ n, pure_bind, Common.via_map, own_down, Vole.fixed_map, Math.fixed_left] at hy
    rw [Math.fixed_via _ r _ fun z => fixed_eq_val _ (hr z)] at hy
    obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact k s u a y' hy'
  | _ =>
    simp only [Told.bare, Common.via_map, Vole.fixed_map] at hy
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact a
end Scheme

namespace Setup
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} {u : S.Outputs ℓ X M} [Fintype X] {W₀ : Ideal.World} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)]
  {run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y)} {Z : Suite u} {r : (z : Q) → Prog _ Z.Ans (R z)} {E₀ : Env Q R}
  (query : S.Book X M → (z : Q) → Prog _ (via W₀ run).Probe (R z))
abbrev toldBy : (via W₀ run).Told := ⟨S.Book X M, [], query, Book.add run⟩
theorem told_le (h : S.Sized) (m : Made E₀ Z.env r) (e : ∀ y, Z.run y = (run y).via r) {a b} (c : Cost run a b) (hr : ∀ z, Reads Qrom.all Qrom.all (r z) 1)
    (l : (toldBy query).Lifts) (pt : ∀ l g, Patched (Book.holds l) (fun y => val g (Z.run y))
      fun y => val g ((run y).via fun z => ((toldBy query).ask (fun _ => none) l z).via r))
    {E : Env G RG} (tb : Tabled E Qrom.all) {B q d k n} (f : Scheme.Wants.Fits _ B q d k n) {bd : ℝ} (b0 : 0 ≤ bd)
    (H : ∀ pts p, Select.Player Qrom.all Qrom.all q d (k + n * (a * S.nv X M + b * 4)) p → (Z.coin pts).cheatsIdeal Z.μ Z.t (low u) E p ≤ bd) :
    (toldBy query).lies E E₀ B ≤ bd + Core.work q d (k + (n + 3) * (a * S.nv X M + b * 4 : ℕ)) ^ 2 / 2 ^ 256 := by
  have br (z) : Brief (r z) 1 := ⟨(hr z).noDraw, by
    have := hr z
    generalize r z = p, 1 = j at this
    induction p generalizing j with
    | ret => trivial
    | draw => exact this.elim
    | ask x f ih => exact ⟨this.2.1, fun v => ih v _ (this.2.2 v)⟩⟩
  have cZ : Cost Z.run a b := funext e ▸ c.route br
  refine Scheme.Told.lies_down (toldBy query) (inst_plain (ℓ := ℓ)) m E B (by positivity) fun ω => ?_
  have pl := Scheme.player_down (S := via W₀ run) ω hr (Scheme.Told.bare_counted (toldBy query) l (k := a * S.nv X M + b * 4)
    (fun x v => lawCalls_map _ (c.via (keep_all (S.whole X M).small _ _) (keep_big _)).law) E f)
  have inv (g : Table (Two Z.Ans RG)) := Scheme.Told.bare_keeps (toldBy query) (inst_plain (ℓ := ℓ)) (fun z => (br z).1) ω g
    (I := fun v => ∀ p ∈ v.1, ∀ m ∈ p.2, let T := fun y => val (fun x => g (.inl x)) (Z.run y)
      m.x.1.1 ∈ v.2 ∧ Opens T (m.x.1, m.proof) ∧ (trace T (m.x.1, m.proof)).h₃ = m.v.h) (fun _ h => nomatch h) (fun s v i y hy => by
      erw [Vole.fixed_map, via_via, Math.fixed_via _ _ (model fun y => val (fun x => g (.inl x)) (Z.run y)) fun z =>
        (fixed_eq_val _ (noDraw_via c.plain (noDraw_run _ z))).trans (by simp only [model, e, val_via])] at hy
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      intro p hp m hm
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain rfl : o = some m := hm
        obtain ⟨x, o, t⟩ := kept (S := (S.whole X M).S) (S.whole X M).small _ rfl ho
        rw [x]; exact ⟨List.mem_cons_self, o, t⟩
      · exact (i p hp m hm).imp_left (List.mem_cons_of_mem _)) B
  generalize Prog.via _ (Prog.serve _ B _) = p at pl inv ⊢
  let y (x : ((via W₀ run).St × (via W₀ run).Pf) × S.Book X M × List (via W₀ run).St) : Suite.Claim S X M := ((x.1.1, ptsAt (ℓ := ℓ) ω x.1.1), x.1.2.1)
  refine ((steady_beside (Math.steady_of_whole (Core.Proof.whole_beside (Core.Proof.whole_table ..) (Core.Proof.whole_random _)))
    (Math.steady_of_tabled tb)).pr_le_add (e := 0) (q := (fun x => (x.1.1, x.1.2.1)) <$> p >>= fun x => Core.left ((Z.coin (ptsAt (ℓ := ℓ) ω)).verify x) >>=
      fun ok => pure (ok = true ∧ (Z.coin (ptsAt (ℓ := ℓ) ω)).untrue x))
    (r := (fun x => (y x, x.2.1)) <$> p >>= fun x => Core.left (Suite.Meet <$> Z.both x)) le_rfl fun g => ?_).trans ?_
  · simp only [bind_map_left, fixed_bind, ← mean_ind_true, Common.mean_bind, ENNReal.ofReal_zero, add_zero, ← mean_add, Math.fixed_left]
    refine mean_mono _ fun x hx => ?_
    have ask (z) : NoDraw (((toldBy query).ask (fun _ => none) x.2.1 z).via r) := noDraw_via (fun z => (br z).1) ((toldBy query).ask_reads l ..).noDraw
    have cy : NoDraw (check (ℓ := ℓ) (y x)) := noDraw_via (noDraw_run _) (verify_all (S.whole X M).small ..).1
    have cv : check (y x) = (S.coded ℓ X M W₀).Γ.verify (y x).1 (y x).2 := (verify_eq ..).symm
    erw [fixed_eq_val _ (noDraw_map _ (noDraw_via ask (noDraw_via c.plain (noDraw_bind (cv ▸ cy) fun _ =>
      noDraw_bind (noDraw_via (noDraw_run _) (S.ground_brief X M ..).1) fun _ => noDraw_pure _)))), fixed_eq_val _ (cZ.check (y x)).1,
      fixed_eq_val _ (noDraw_map _ (Z.both_brief cZ _).1)]
    simp only [mean_pure, Math.fixed_pure, val_map]
    refine (ind_mono ?_).trans (ind_or_le _ _)
    rintro ⟨acc, new, no⟩
    replace acc : val (fun y => val (fun x => g (.inl x)) ((run y).via fun z => ((toldBy query).ask (fun _ => none) x.2.1 z).via r)) (check (y x)) = true := by
      erw [via_via, val_via, val_bind, verify_eq, val_bind] at acc
      exact (Bool.and_eq_true_iff.1 acc).1
    obtain ⟨o, k⟩ := (pt x.2.1 fun x => g (.inl x)).check acc
    refine or_iff_not_imp_left.2 fun lie => ?_
    obtain ⟨p', hp, m', hm, e'⟩ : Book.holds x.2.1 _ := by_contra fun n => lie ⟨(val_via ..).trans (k n), no⟩
    have rd := Z.read_val h fun x => g (.inl x)
    have t₁ := (rd (y x)).2 o
    have ex : ∃ m, (∃ p ∈ x.2.1, m ∈ p.2) ∧ m.v.h = (trace (fun y => val (fun x => g (.inl x)) (Z.run y)) (y x)).h₃ := ⟨m', ⟨p', hp, hm⟩, e'⟩
    obtain ⟨⟨p₂, hp₂, hm₂⟩, e₂⟩ := ex.choose_spec
    obtain ⟨i₁, i₂, i₃⟩ := inv g x hx p₂ hp₂ _ hm₂
    simp only [Suite.both, val_bind, val_pure, t₁, Suite.other, dif_pos ex]
    rw [if_pos ⟨(rd _).1.2 o, (rd _).1.2 i₂⟩, (rd _).2 i₂]
    exact ⟨_, rfl, e₂.symm.trans i₃.symm, fun s => new ((show x.1.1 = ex.choose.x.1.1 from s) ▸ i₁)⟩
  · rw [add_zero]
    refine add_le_add (H _ _ (Counted.map pl _)) ((Z.meet_le h cZ tb (Counted.map pl _)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (work_nonneg ..) (work_le _ _ ?_) 2) (by positivity)))
    have := c.eight
    norm_cast
    generalize a * S.nv X M = s
    nlinarith
omit [Fintype X] in
theorem blocks_patched {Q' : Type} {R' : Q' → Type} (l : S.Book X M) (g : Table R') {f : (c : _) → Prog Q' R' (Tested u c)}
    (n : ∀ p, val g (f (.inr p)) = none) (y : S.Hash ℓ X M) (k : ∀ h i, y.home = .grind h i → ¬ l.holds h) :
    val g (((S.blocks ℓ X M u).run y).via fun c => (l.query u c).via f) = val g (((S.blocks ℓ X M u).run y).via fun c => f (.inl c)) := by
  rw [val_blocks, val_blocks]
  exact congrArg (fun t => Hash.read y (u.split _ t).1) (funext fun j => query_val g f n l _ k)
end Setup
open Setup
theorem calledSimSound : CalledSimSound := fun S ℓ X M _ W₀ u h G RG E B q d k n tb f => by
  have c : 1 * S.nv X M + 8 * 4 = S.calls X M := by rw [one_mul]; rfl
  have := told_le (Z := hashedSuite u h) (Book.query u) h (hashed_made u h) (fun _ => rfl) (run_cost u) (route_reads u) (toldLifts S ℓ X M W₀ u).1
    (fun l g y ky => (congrArg (fun f => val g (Prog.via f _)) (funext fun _ => via_via ..)).trans
      (blocks_patched l g (by exact fun _ => rfl) y ky)) tb f (soundErr_nonneg (work_nonneg ..) _) fun pts p pl => hashed_cheats u h pts tb pl
  rw [c] at this
  refine this.trans (add_le_add_left (soundErr_mono (work_nonneg ..) (work_le _ _ ?_) _) _)
  norm_cast; unfold Setup.calls; nlinarith
theorem Setup.round_sized (S : Setup) (X M : Type) (h : S.Sized) : roundErr (S.whole X M).S S.z (card S.G.Chal) 0 ≤ 3 / 2 ^ 128 := by
  have d : (0 : ℝ) < S.z.den := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have f : card (S.whole X M).S.K = 2 ^ 128 := h.field
  have e : ∀ I, @card (S.whole X M).S.Chal I = card S.G.Chal := fun _ => by congr!
  have c0 : (0 : ℝ) < card S.G.Chal := by exact_mod_cast card_pos
  have c1 : (card S.G.Chal : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h.field ▸ card_le_of_injective _ h.exact.inj
  have w : (9 : ℝ) * S.z.num * 2 ^ 128 ≤ 3 * card S.G.Chal * S.z.den := by exact_mod_cast h.work
  unfold roundErr
  rw [f, e, show (S.whole X M).S.ln = 4 from rfl, show (S.whole X M).S.dm = 8 from rfl]
  refine max_le (max_le ?_ (by positivity)) (max_le (by norm_num) ?_)
  · calc _ ≤ ((2 : ℝ) ^ 128) ^ 3 / 6 / (2 ^ 128) ^ 4 := by simp only [Nat.cast_pow, Nat.cast_ofNat]; gcongr
      _ ≤ _ := by norm_num
  · rw [max_eq_right (by norm_num), div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith
theorem modelSound : ModelSound := fun S X M _ W₀ h G RG E B q d k tb c => by
  refine Scheme.lies_down (S := S.scheme X M W₀) (r := fun z => .ask z .ret) (fun _ _ _ => trivial) (fun p => by
    congr 2
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask z k ih => exact congrArg _ (funext ih)) E B (soundErr_nonneg (work_nonneg ..) _) fun ω => ?_
  have pl := (Scheme.player_down (S := S.scheme X M W₀) (r := fun z => .ask z .ret) (o := Qrom.all) ω
    (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) c).map fun x => ((x.1, ((S.scheme X M W₀).inst x.1).val ω), x.2)
  have := ((wholeQuantum.1 (S.whole X M) 0 (S.doom X M) h.exact.inj (S.graded X M)).2 (2 ^ 256) (by positivity)
    (.inr (by show _ ≤ (card S.z.Salt : ℝ); rw [h.salt]; norm_num)) (by erw [h.digest]; norm_num)) G RG E _ _ q d k tb pl
  refine le_trans ?_ (this.trans (add_le_add (le_of_eq ?_) ?_))
  · unfold Ops.cheats cheats
    erw [bind_map_left]
    refine pr_bind_mono _ _ fun x s => ?_
    have e : (S.scheme X M W₀).Γ.verify (x.1, ((S.scheme X M W₀).inst x.1).val ω) x.2 = (S.whole X M).ops.verify _ x.2 := if_pos trivial
    have v {β} (p : Prog (S.Point X M) Pt.Ans β) : p.via (fun z => .ask z .ret) = p := by
      induction p with
      | ret a => rfl
      | draw p k ih => exact congrArg _ (funext ih)
      | ask z k ih => exact congrArg _ (funext ih)
    dsimp only
    erw [e, v, left_map]
    rw [lawWith_map, Common.mean_map]
    refine le_trans ?_ (le_of_eq ((congrArg (mean · _) (lawWith_map ..)).trans (Common.mean_map ..)).symm)
    exact mean_mono _ fun y _ => ind_mono fun k => And.intro k.1 (dooms h.basis _ k.2 _ _ trivial)
  · have a : card (S.whole X M).S.Seed = 2 ^ 128 := h.seed
    have b : card (S.whole X M).S.Com = 2 ^ 256 := h.com
    rw [leafErr, a, b, div_eq_mul_one_div (Core.work ..)]
    exact congrArg _ (by norm_num)
  · have := S.round_sized X M h
    have := work_nonneg q d (k + 2 * S.nv X M)
    unfold chainBound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt ‹_›) _) 2) (by positivity)
end Vrf.Ring
