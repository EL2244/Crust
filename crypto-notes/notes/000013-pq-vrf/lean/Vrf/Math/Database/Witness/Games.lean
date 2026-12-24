import Vrf.Math.Database.Main
import Quantum.Textbook.Witness.Examples
/-! # Search and collisions are games of the lemma -/
noncomputable section
namespace Vrf.Database.Witness
open Classical Common Quantum Quantum.Textbook
variable {X Y α : Type} [Fintype Y] [Nonempty Y]

/-- A game with no step and no load. -/
def plain (wins : Entries X Y → Prop) : Game X Y Empty Unit Unit Empty :=
  ⟨.pure (), fun _ _ => .pure (), fun _ _ _ => (), fun _ => wins, fun _ _ _ => 0, 1⟩
def needle (T : X → Set Y) := plain fun D : Entries X Y => ∃ a ∈ D, a.2 ∈ T a.1
def clash := plain fun D : Entries X Y => ∃ a ∈ D, ∃ b ∈ D, a.1 ≠ b.1 ∧ a.2 = b.2
/-- The relay that passes queries on as asks, and hands the output to fin. -/
abbrev hands (fin : α → Prog (Call X Empty) (Call.Reply Y Unit) Bool) := simple (V := fun _ : X => Y) Call.ask (fun _ y => y) fin
def one (x : X) : Prog (Call X Empty) (Call.Reply Y Unit) Bool := .ask (.look x) fun _ => .ret false
def two (x : X × X) : Prog (Call X Empty) (Call.Reply Y Unit) Bool := .ask (.look x.1) fun _ => one x.2
/-- Both games meet Ok, and their chances are those of the textbook problems. -/
def Pinned : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (N : ℕ),
  (∀ (T : X → Set Y) (ε : ℝ), (∀ x, pr (unif Y) (· ∈ T x) ≤ ε) → (needle T).Ok N ε 0 0) ∧
  (clash (X := X) (Y := Y)).Ok N (N / Fintype.card Y) 0 0 ∧
  (∀ T (p : Program X Y X), chance (needle T) (fun _ => (fun _ => ()) <$> (hands one).run (framed fun _ => p)) (needle T).wins = search T p) ∧
  ∀ p : Program X Y (X × X), chance clash (fun _ => (fun _ => ()) <$> (hands two).run (framed fun _ => p)) clash.wins = collision p
/-- What the lemma gives for them. -/
def Applied : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (q d h : ℕ),
  (∀ (T : X → Set Y) (ε : ℝ) (A : Alg Unit X Y X), 0 ≤ ε → (∀ x, pr (unif Y) (· ∈ T x) ≤ ε) → Queries A q d h →
    search T (A.shadow ()) ≤ 10 * (q + h + 1) ^ 2 * ε) ∧
  ∀ A : Alg Unit X Y (X × X), Queries A q d h → collision (A.shadow ()) ≤ 10 * (q + h + 2) ^ 3 / Fintype.card Y
/-- At 2^60 queries, search at the share 2^-128 costs under 2^-4, and a collision of 256 bits under 2^-72. -/
def Sized : Prop := (10 * (2 ^ 60 + 1) ^ 2 * (1 / 2 ^ 128) : ℝ) < 1 / 2 ^ 4 ∧ (10 * (2 ^ 60 + 2) ^ 3 / 2 ^ 256 : ℝ) < 1 / 2 ^ 72
/-- One quantum query and one look win with chance 17/32 at δ = 1/4, above the classical value N δ = 1/2. -/
def Beaten : Prop := ∃ A : Attacker Unit (Frame (Fin 4) (Fin 4)) (Frame.Reply (fun _ => Fin 4) Unit) Bool,
  A.Caps (Frame.mark fun _ => true) 1 1 1 0 ∧
  chance (needle fun _ => {0}) (fun _ => (fun _ => ()) <$> (hands one).run (A.shadow ())) (needle fun _ => {0}).wins = 17 / 32 ∧
  ¬ Resists (Frame.mark fun _ => true) (A.shadow ()) 1 0 2 0 1 (1 / 4) 0 0 (2 * (1 / 4)) 1

theorem plain_ok {wins : Entries X Y → Prop} {N δ} (h0 : ¬ wins ∅) (h1 : ∀ D D', D ⊆ D' → wins D → wins D')
    (h2 : ∀ D x, Fresh N D x → ¬ wins D → pr (unif Y) (fun y => wins (insert (x, y) D)) ≤ δ) : (plain wins).Ok N δ 0 0 :=
  ⟨fun _ _ => ⟨h0, nofun⟩, fun _ D D' _ h => ⟨h1 D D' h, nofun⟩, fun _ D x f w _ => h2 D x f w, nofun, fun _ _ => nofun⟩
theorem pr_mono {β : Type} (p : PMF β) {E E' : β → Prop} (h : ∀ b, E b → E' b) : pr p E ≤ pr p E' := by
  rw [pr_eq, pr_eq]
  refine ENNReal.toReal_mono (avg_ne_top p E') (ENNReal.tsum_le_tsum fun b => mul_le_mul_right ?_ _)
  unfold Textbook.ind; split_ifs with a c
  exacts [le_rfl, (c (h b a)).elim, zero_le, le_rfl]
theorem pr_finset (s : Finset Y) : pr (unif Y) (· ∈ s) = s.card / Fintype.card Y := by
  rw [pr, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 2
  convert Fintype.card_coe s
  rfl
omit [Fintype Y] [Nonempty Y] in
theorem hands_fits {fin : α → Prog (Call X Empty) (Call.Reply Y Unit) Bool} {n} {a c s : Call X Empty → Bool} {p : Program X Y α}
    (ha : ∀ x, a (.ask x) = true ∧ s (.ask x) = false ∧ s (.look x) = false) (h : ∀ y, Law.Calls c (fin y) n) :
    (hands fin).Fits (Frame.mark fun _ => true) a c (framed fun _ => p) 1 n ∧ Law.Calls s ((hands fin).run (framed fun _ => p)) 0 := by
  refine ⟨simple_fits _ _ _ (fun x => (ha x).1) h p, ?_⟩
  generalize (hands fin).run (framed fun _ => p) = t
  induction t with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask c k ih => rcases c with _ | _ | ⟨⟨⟩⟩ <;> exact ⟨by simp [ha], fun r => by simpa using ih r⟩
theorem tied {wins : Entries X Y → Prop} (fin : α → Prog (Call X Empty) (Call.Reply Y Unit) Bool) (out : α → Program X Y Prop)
    (h : ∀ g a, avg (fixed g (Prod.snd <$> ((fun _ => ()) <$> fin a).serve (answer (plain wins)) ((), ∅))) (ind fun u => wins u.2) =
      avg (fixed g (out a)) (ind id)) (p : Program X Y α) :
    chance (plain wins) (fun _ => (fun _ => ()) <$> (hands fin).run (framed fun _ => p)) (plain wins).wins = pr (random (p >>= out)) id := by
  rw [chance, pr_eq, pr_eq, random, random, simple_run]
  refine congrArg _ (Wit.avg_eq _ _ _ _ _ fun g => ?_)
  show avg ((PMF.pure ()).bind fun _ => fixed g (Prog.bind (Prog.serve _ _ _) _)) _ = avg (fixed _ (p.bind _)) _
  rw [PMF.pure_bind, Law.map_eq _ (Prog.bind _ _), Law.bind_assoc, fixed_bind', fixed_bind',
    fixed_rename (RG := Call.Reply Y Unit) _ _ g (answer (plain wins)) g ((), ∅) fun _ => rfl, PMF.bind_bind, avg_bind, avg_bind]
  refine tsum_congr fun a => congrArg _ (Eq.trans ?_ (h g a))
  rw [← fixed_bind']; rfl
theorem pinned : Pinned := by
  intro X Y _ _ N
  refine ⟨fun T ε hT => plain_ok (by simp) (fun D D' l ⟨a, h, e⟩ => ⟨a, l h, e⟩) fun D x _ w => (pr_mono _ ?_).trans (hT x),
    plain_ok (by simp) (fun D D' l ⟨a, h, b, h', e⟩ => ⟨a, l h, b, l h', e⟩) fun D x f w =>
      (pr_mono (E' := (· ∈ D.image Prod.snd)) _ ?_).trans ?_, fun T => tied one _ fun g a => ?_, tied two _ fun g a => ?_⟩
  · rintro y ⟨a, h, e⟩
    rcases Finset.mem_insert.1 h with rfl | h
    exacts [e, (w ⟨a, h, e⟩).elim]
  · rintro y ⟨a, h, b, h', ne, e⟩
    rcases Finset.mem_insert.1 h with rfl | h <;> rcases Finset.mem_insert.1 h' with rfl | h'
    exacts [(ne rfl).elim, Finset.mem_image.2 ⟨b, h', e.symm⟩, Finset.mem_image.2 ⟨a, h, e⟩, (w ⟨a, h, b, h', ne, e⟩).elim]
  · rw [pr_finset]
    gcongr
    exact Finset.card_image_le.trans f.2.1.le
  · refine (avg_pure ((), insert (a, g a) ∅) _).trans (Eq.trans ?_ (avg_pure (g a ∈ T a) _).symm)
    simp [Textbook.ind]
  · refine (avg_pure ((), insert (a.2, g a.2) (insert (a.1, g a.1) ∅)) _).trans
      (Eq.trans ?_ (avg_pure (a.1 ≠ a.2 ∧ g a.1 = g a.2) _).symm)
    refine congrArg (Textbook.ind id) (propext ⟨?_, fun h => ⟨(a.1, g a.1), by simp, (a.2, g a.2), by simp, h⟩⟩)
    rintro ⟨x, h, y, h', ne, e⟩
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [(ne rfl).elim, ⟨Ne.symm ne, e.symm⟩, ⟨ne, e⟩, (ne rfl).elim]
theorem applied : Applied := by
  intro X Y _ _ q d h
  refine ⟨fun T ε A hε hT c => ?_, fun A c => ?_⟩
  · have := (claim.2 _ _ _ A.framed _ q d h 1 0 0 1 ε 0 0 (framed_caps c).1 hε le_rfl le_rfl one_pos _ _ _ _ _ _ (needle T)
      (fun _ => hands one) ((pinned X Y _).1 T ε hT) (by simp) rfl
      fun _ => by rw [(framed_caps c).2]; exact hands_fits (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩).1
    rw [(framed_caps c).2, (pinned X Y 0).2.2.1] at this
    refine this.trans (le_of_eq ?_)
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero, mul_pow, Real.sq_sqrt (show 0 ≤ 10 * ε by positivity)]
    push_cast; ring
  · have := (claim.2 _ _ _ A.framed _ q d h 2 0 0 1 _ 0 0 (framed_caps c).1 (by positivity) le_rfl le_rfl one_pos _ _ _ _ _ _ clash
      (fun _ => hands two) (pinned X Y _).2.1 (by simp) rfl
      fun _ => by rw [(framed_caps c).2]; exact hands_fits (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨by simp, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).1
    rw [(framed_caps c).2, (pinned X Y 0).2.2.2] at this
    refine this.trans (le_of_eq ?_)
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    push_cast; ring
theorem beaten : Beaten := by
  obtain ⟨c, share, value, -⟩ := Textbook.Witness.grover_holds
  refine ⟨Textbook.Witness.grover.framed, (framed_caps c).1, by rw [(framed_caps c).2, (pinned _ _ 0).2.2.1, value], fun r => ?_⟩
  have := (r _ _ _ _ _ _ (needle fun _ => {0}) (fun _ => hands one) ((pinned _ _ _).1 _ _ fun _ => share) (by simp) rfl
    fun _ => by rw [(framed_caps c).2]; exact hands_fits (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩).1
  rw [(framed_caps c).2, (pinned _ _ 0).2.2.1, value] at this
  norm_num at this
theorem games : Pinned ∧ Applied ∧ Sized ∧ Beaten := ⟨pinned, applied, by unfold Sized; norm_num, beaten⟩
end Vrf.Database.Witness
