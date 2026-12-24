import Vrf.Vole.AesHide.Proof.Quantum.OffsetShare
import Vrf.Vole.AesHide.Proof.Quantum.OffsetHide
import Vrf.Vole.AesHide.Proof.Quantum.Sim
/-! # The simulator as a player of a game that holds the shelf -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves Qrom
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G U α β : Type} {RG : G → Type} [Fintype (Pt P)]

omit [Fintype (Pt P)] in
theorem via_twice {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (f : (x : Q') → Prog Q'' R'' (R' x))
    (k : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) : (p.via k).via f = p.via fun x => (k x).via f := by
  induction p with
  | ret => rfl
  | draw ω c ih => exact congrArg _ (funext ih)
  | ask x c ih => erw [via_bind]; exact congrArg _ (funext ih)
/-- The simulator's proof, on plain calls. -/
def keep₀ (s : P.St) (σ : Dg) : Prog (Z P) (V P) (Option (Kept P)) := do
  let t ← sample (lots σ); let x ← sample (unif (Open P × P.S.Draws))
  ((faker P).found t.plan).elim (pure none) fun y => (fun r => some ⟨t, r.1, r.2⟩) <$>
    (record (rest s 0 (t.plan, x) y.1 y.2) []).via fun z =>
      ((t.D.at z).or (if t.D.Starts z then some (tab t.B z) else none)).elim (call z) pure
theorem keep_eq (ν l s σ) : keep (P := P) (RG := RG) ν l s σ = (keep₀ s σ).via (answer ν l) := by
  simp only [keep, keep₀, via_bind, via_sample]
  refine congrArg _ (funext fun t => congrArg _ (funext fun x => ?_))
  generalize (faker P).found t.plan = f
  rcases f with _ | y
  · rfl
  simp only [Option.elim_some]
  generalize record (rest s 0 (t.plan, x) y.1 y.2) [] = p
  erw [via_bind, via_twice]
  congr 2; funext z
  rcases Option.or _ _ with _ | v; exacts [(via_call ..).symm, rfl]
omit [Fintype (Pt P)] in
theorem fixed_over (τ : Table (V P)) (o : (z : Z P) → Option (V P z)) {p : Prog (Z P) (V P) β} (nd : NoDraw p) :
    fixed τ ((record p []).via fun z => (o z).elim (call z) pure) = .pure (val (fun z => val τ ((o z).elim (call z) pure)) (record p [])) := by
  rw [fixed_eq_val _ (noDraw_via (noDraw_patch o) (noDraw_record nd _)), val_via]
theorem calls_keep₀ (s : P.St) (σ) : Law.Calls Qrom.all (keep₀ s σ) (2 * nvHide P) := by
  have draw {β : Type} (ω : PMF β) : Law.Calls Qrom.all (sample ω : Prog (Z P) (V P) β) 0 := fun _ _ => trivial
  refine lawCalls_mono (lawCalls_bind (draw _) fun t => lawCalls_bind (b := 1 * (2 * nvHide P)) (draw _) fun x => ?_) (by omega)
  generalize (faker P).found t.plan = f
  rcases f with _ | y
  · trivial
  · refine lawCalls_map _ (calls_record (fun z => ?_) (cost_rest_any ..).2.law _)
    rcases Option.or _ _ with _ | v; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
/-- The blocks are drawn apart from all else. -/
theorem mean_keep₀ (τ : Table (V P)) (s : P.St) (σ) (φ : Option (Kept P) → ℝ≥0∞) : mean (fixed τ (keep₀ s σ)) φ =
    mean (unif (Rest P)) fun r => mean (fixed τ (keep₀ s σ)) fun y => φ (y.map (Kept.fed fun s' => if s' = s then r else 0)) := by
  simp only [keep₀, fixed_bind, Math.fixed_sample, mean_bind, lots, mean_map]
  rw [mean_comm (unif (Rest P))]
  refine mean_congr _ fun D _ => ?_
  rw [mean_comm (unif (Rest P))]
  refine mean_congr _ fun B _ => mean_congr _ fun r _ => .trans (mean_const (unif (Rest P)) _).symm (mean_congr _ fun r' _ =>
    mean_congr _ fun a _ => mean_congr _ fun x _ => ?_)
  have e : Lot.plan (⟨(σ, D), B, r', a.1, a.2⟩ : Lot P) = Lot.plan ⟨(σ, D), B, r, a.1, a.2⟩ := rfl
  rw [e]
  generalize Lot.plan (⟨(σ, D), B, r, a.1, a.2⟩ : Lot P) = pl
  generalize (faker P).found pl = f
  rcases f with _ | y
  · simp only [Option.elim_none, Math.fixed_pure, mean_pure, Option.map_none]
  simp only [Option.elim_some, fixed_map, mean_map, Option.map_some]
  have own (g : Table (V P)) : (val g (rest s 0 (pl, x) y.1 y.2)).s = s := by simp only [rest, val_bind, val_pure]
  have nd := noDraw_rest s 0 (pl, x) y.1 y.2
  generalize rest s 0 (pl, x) y.1 y.2 = p at own nd
  rw [fixed_over τ _ nd, mean_pure, mean_pure, val_record]
  simp only [Kept.fed, own, if_true]
theorem own_keep₀ (τ : Table (V P)) (s : P.St) (σ) : ∀ y ∈ (fixed τ (keep₀ s σ)).support, ∀ k ∈ y, k.m.s = s := by
  intro y hy k hk
  simp only [keep₀, fixed_bind, Math.fixed_sample, PMF.mem_support_bind_iff] at hy
  obtain ⟨t, -, x, -, hy⟩ := hy
  generalize (faker P).found t.plan = f at hy
  rcases f with _ | c
  · rw [(PMF.mem_support_pure_iff ..).1 hy] at hk; cases hk
  have own (g : Table (V P)) : (val g (rest s 0 (t.plan, x) c.1 c.2)).s = s := by simp only [rest, val_bind, val_pure]
  have nd := noDraw_rest s 0 (t.plan, x) c.1 c.2
  simp only [Option.elim_some] at hy
  generalize rest s 0 (t.plan, x) c.1 c.2 = p at own nd hy
  rw [fixed_map, fixed_over τ _ nd, PMF.pure_map, PMF.mem_support_pure_iff, val_record] at hy
  subst hy; cases hk; exact own _

variable (A : Users P U) (side : Table RG) (τ : Shelf P → Table (V P))
abbrev Note (P : Params) := Dg × Option (Kept P)
def newNote (τ : Table (V P)) (s : P.St) : PMF (Note P) :=
  (unif Dg).bind fun σ => (if A.true' s then fixed τ (keep₀ s σ) else .pure none).map (σ, ·)
/-- The simulator's host, where τ gives the answers. -/
def book := stand side τ shownOf fun s l => (newNote A (τ l) s).map fun a => (a, (s, a) :: l)
variable {A side τ}
theorem sim_book {ν} {g : Table (Two RG (V P))} {ρ : (c : Probes P G) → World RG (V P) (Replies P RG c)}
    (h1 : ∀ x, fixed g (ρ (.inl (.other x))) = .pure (side x)) (h2 : ∀ l z, fixed g ((answer ν l z).via ρ) = .pure (τ l z))
    (h3 : ∀ s, fixed g (ρ (.inl (.said s))) = .pure (if A.true' s then some (say s).2 else none))
    (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) (φ : α → ℝ≥0∞) :
    mean (fixed g ((simulate ν p).via ρ)) φ = mean (lawWith (book A side τ) p ([], [])) fun r => φ r.1 := by
  rw [simulate, fixed_served, mean_map]
  refine (Late.through Prod.fst (Inv := fun t => t.1 = t.2) (fun x t i r hr => ?_) (fun x t i ψ => ?_) p (fun r => φ r.1) ([], []) rfl).symm
  · cases x with
    | prove s _ =>
      simp only [book, stand] at hr
      rcases e : t.1.find? _ with _ | y <;> rw [e] at hr
      · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact congrArg _ i
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
    | _ => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
  · obtain ⟨l, _⟩ := t
    obtain rfl : l = _ := i
    cases x with
    | other x => simp only [book, stand, simHost]; rw [fixed_mapped, via_call, h1, PMF.pure_map, mean_pure, mean_pure]
    | hash z => simp only [book, stand, simHost]; rw [fixed_mapped, h2, PMF.pure_map, mean_pure, mean_pure]
    | prove s _ =>
      simp only [book, stand, simHost]
      rcases l.find? _ with _ | y
      swap; · exact (mean_pure ..).trans (mean_pure ..).symm
      simp only [via_bind, via_sample, via_call, fixed_bind, Math.fixed_sample, Option.elim_none, newNote, mean_bind,
        mean_map, via_pure, Math.fixed_pure, mean_pure, shownOf]
      refine mean_congr _ fun σ _ => ?_
      erw [h3 s, mean_pure]
      split
      · simp only [Option.elim_some, keep_eq]; rw [fixed_twice g ρ _ (τ l) (h2 l)]
      · simp only [Option.elim_none, via_pure, Math.fixed_pure]
/-- Blocks drawn ahead, one list for each statement. -/
theorem fed_book [Fintype P.St] (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) (φ : α → ℝ≥0∞) :
    mean (unif (P.St → Rest P)) (fun R => mean (lawWith (book A side fun l => τ (l.fed R)) p ([], [])) fun r => φ r.1) =
      mean (lawWith (book A side τ) p ([], [])) fun r => φ r.1 := by
  let f (s : P.St) (r : Rest P) (l : Shelf P) : PMF (Note P × Shelf P) := (newNote A (τ l) s).map fun a =>
    let a' : Note P := (a.1, a.2.map (Kept.fed fun s' => if s' = s then r else 0)); (a', (s, a') :: l)
  have K : (fun s l => (newNote A (τ l) s).map fun a => (a, (s, a) :: l)) = fun s l => (unif (Rest P)).bind (f s · l) :=
    funext₂ fun s l => ext_mean fun ψ => by
      simp only [f, newNote, mean_bind, mean_map]
      rw [mean_comm]
      refine mean_congr _ fun σ _ => ?_
      split
      · exact mean_keep₀ _ s σ fun y => ψ ((σ, y), (s, σ, y) :: l)
      · simp only [mean_pure, Option.map_none, mean_const]
  rw [book, K, ← stand_ahead]
  refine mean_congr _ fun R _ => mean_rel (fun (t t' : Shelf P × Shelf P) => t'.1 = Shelf.fed R t.1 ∧ t'.2 = Shelf.fed R t.2) ?_ p
    ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  rintro x ⟨n, l⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ ψ ψ' h
  cases x with
  | prove s _ =>
    simp only [book, stand, Shelf.fed, List.find?_map, comp_def]
    rcases n.find? _ with _ | y
    · simp only [Option.map_none, Option.elim_none, f, mean_map]
      refine mean_congr _ fun a ha => ?_
      have e : a.2.map (Kept.fed fun s' => if s' = s then R s else 0) = a.2.map (Kept.fed R) := by
        obtain ⟨σ, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        rcases y with _ | k; · rfl
        split at hy
        · simp only [Option.map_some, Kept.fed, own_keep₀ _ s σ _ hy k rfl, if_true]
        · cases (PMF.mem_support_pure_iff ..).1 hy
      rw [e]
      refine (h _ _ _ ⟨rfl, rfl⟩).trans (congrArg ψ' (Prod.ext ?_ rfl))
      obtain ⟨σ, _ | k⟩ := a <;> rfl
    · simp only [Option.map_some, Option.elim_some, mean_pure]
      refine (h _ _ _ ⟨rfl, rfl⟩).trans (congrArg ψ' (Prod.ext ?_ rfl))
      obtain ⟨s', σ, _ | k⟩ := y <;> rfl
  | _ => exact (mean_pure ..).trans ((h _ _ _ ⟨rfl, rfl⟩).trans (mean_pure ..).symm)

/-! ## The game below -/
abbrev Low (P : Params) (G : Type) := G ⊕ Z P ⊕ P.St × Note P
abbrev LowAns (P : Params) (RG : G → Type) : Low P G → Type := Two RG (Two (V P) fun _ => Unit)
def lowOracle : Low P G → Bool | .inr (.inr _) => false | _ => true
def lowHash : Low P G → Bool | .inr (.inl _) => true | _ => false
def askLow (z : Z P) : Prog (Low P G) (LowAns P RG) (V P z) := call (R := LowAns P RG) (.inr (.inl z))
variable (A) in
def upper : (c : Ask G (Z P) P.St Unit) → Shelf P → Prog (Low P G) (LowAns P RG) (c.Reply RG (V P) (Proof (ops P)) × Shelf P)
  | .other g, n => (·, n) <$> call (R := LowAns P RG) (.inl g)
  | .hash z, n => (·, n) <$> askLow z
  | .prove s _, n => (n.find? fun y => decide (y.1 = s)).elim (do
      let σ ← sample (unif Dg); let y ← (if A.true' s then (keep₀ s σ).via askLow else pure none :)
      let _ ← call (R := LowAns P RG) (.inr (.inr (s, σ, y))); pure (shownOf (σ, y), (s, σ, y) :: n)) fun y => pure (shownOf y.2, n)
variable (side τ) in
def lowAns : (x : Low P G) → Shelf P → LowAns P RG x | .inl g, _ => side g | .inr (.inl z), l => τ l z | .inr (.inr _), _ => ()
variable (side) in
def lowStep : (x : Low P G) → Shelf P → PMF (LowAns P RG x × Shelf P)
  | .inr (.inr e), l => .pure ((), e :: l) | x, l => .pure (lowAns side (fun _ _ => Classical.arbitrary _) x l, l)
omit [Fintype (Pt P)] in
theorem low_read (p : Prog (Z P) (V P) β) (l) :
    lawWith (Late.host lowOracle (lowAns side τ) (lowStep side)) (p.via askLow) l = (fixed (τ l) p).map (·, l) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, l) a).symm
  | draw ω k ih => simp only [fixed, lawWith, Prog.via, PMF.map_bind] at ih ⊢; exact congrArg _ (funext ih)
  | ask z k ih => exact (PMF.pure_bind ..).trans ((ih _).trans (by simp only [fixed]; rfl))
theorem low_book (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) (φ : α → ℝ≥0∞) :
    mean (lawWith (Late.host lowOracle (lowAns side τ) (lowStep side)) (Prod.fst <$> p.serve (upper A) []) []) (fun r => φ r.1) =
      mean (lawWith (book A side τ) p ([], [])) fun r => φ r.1 := by
  rw [lawWith_map, mean_map, mean_lawWith_serve]
  congr 2; funext x t
  cases x with
  | other g => exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)
  | hash z => exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)
  | prove s _ =>
    simp only [Common.under, upper, book, stand]
    rcases t.1.find? _ with _ | y
    swap; · exact PMF.pure_map ..
    refine ext_mean fun ψ => ?_
    simp only [Option.elim_none, newNote, mean_map, mean_bind, lawWith_sample_seq]
    refine mean_congr _ fun σ _ => ?_
    rw [lawWith_seq, mean_bind]
    have e : lawWith (Late.host lowOracle (lowAns side τ) (lowStep side)) (if A.true' s then (keep₀ s σ).via askLow else pure none) t.2 =
        (if A.true' s then fixed (τ t.2) (keep₀ s σ) else .pure none).map (·, t.2) := by
      split; exacts [low_read .., (PMF.pure_map (·, t.2) none).symm]
    rw [e, mean_map]
    exact mean_congr _ fun y _ => (congrArg (mean · _) (PMF.pure_bind ..)).trans (mean_pure ..)
theorem counted_upper [∀ g, Nonempty (RG g)] {p : Asker RG (V P) P.St Unit (Proof (ops P)) α} {j q d h n : ℕ} (hp : Vole.Plays j q d h n p) :
    Counted lowOracle lowHash j q d (h + n * (2 * nvHide P)) (Prod.fst <$> p.serve (upper A) []) := by
  have ne : ∀ c : Ask G (Z P) P.St Unit, Nonempty (c.Reply RG (V P) (Proof (ops P))) := fun c => by cases c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p hp.1
  have req (s l) : Law.Calls lowHash (upper (RG := RG) A (.prove s ()) l) (2 * nvHide P) := by
    simp only [upper]
    rcases l.find? _ with _ | y
    swap; · trivial
    refine lawCalls_mono (lawCalls_bind (a := 0) (fun _ _ => trivial) fun σ => lawCalls_bind (a := 2 * nvHide P) (b := 0) ?_
      fun _ => ⟨le_rfl, fun _ => trivial⟩) (by omega)
    split; exacts [calls_via_one (fun _ => Hop.calls_call _ le_rfl) (calls_keep₀ s σ), trivial]
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), []), upper (RG := RG) A, fun a _ => pure a⟩ _ _ lowOracle lowHash
    j q d h 1 0 (2 * nvHide P * n) 0 played (fun
      | .other g, s, _ => ⟨call (R := LowAns P RG) (.inl g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨askLow z, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩)
    (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => req s l
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + 2 * nvHide P * n + 0 + 1 * h = h + n * (2 * nvHide P) by ring] at this
  exact this
end Vrf.Vole.Cipher
