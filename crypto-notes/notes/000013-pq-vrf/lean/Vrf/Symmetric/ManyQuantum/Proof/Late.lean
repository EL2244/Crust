import Vrf.Symmetric.ManyQuantum.Proof.Ascon
import Vrf.Symmetric.ManyQuantum.Statement.Derived
import Vrf.Symmetric.Crate.Proof.IdealSolve
import Vrf.Symmetric.Crate.Proof.Keyed
import Vrf.Vole.Proof.Quantum.Derived
/-! # Salts that are shown late, and the two games on tables -/
noncomputable section
namespace Vrf.Symmetric.Told
open Classical Function Vrf.Math
open Vrf.Core hiding Played
open Vole (Bits Probe Wits Proof proving Plays notedAfter)
open Qrom (Counted Reads Table)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
variable {G Z Y α : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} {m : ℕ}

abbrev Tell (D : Told RG V) := Ask.Reply (S := D.R.St) (W := Unit) RG V (Proof D.O)
def listed (a : List D.R.St → Table D.Tell) (c : Ask G Z D.R.St Unit) (L : List D.R.St) : PMF (D.Tell c × List D.R.St) := .pure (a L c, notedAfter c L)
/-- The chance of a true result. -/
def wonOn (a : List D.R.St → Table D.Tell) (p : D.Asking Prop) : ℝ≥0∞ := mean (lawWith (listed a) p []) fun r => ind r.1
/-- The provers on tables, where the salts of true statements are shown from the start (True) or from the request on (False). -/
structure Late (X : D.Mimic) (ν : (z : Z) → PMF (V z)) (salted : Z → Option D.R.St) (γ : Table RG) (wit : Wits D.R RG)
    (prover : D.R.St × D.R.Say → Bits D.S.Wit → Prog Z V (Option (Proof D.O))) (q d h n : ℕ) (x e : ℝ) where
  (Ω : Type) (ω : PMF Ω) (ans : Prop → Ω → List D.R.St → Table D.Tell)
  side : ∀ b o L g, ans b o L (.other g) = γ g
  real : ∀ p, fixed γ (aside ν (p.via (proving wit prover))) True = mean ω fun o => wonOn (ans True o) p
  same : ∀ o L c, (¬ ∃ z s, c = .hash z ∧ salted z = some s ∧ (Vole.val γ (wit s)).isSome ∧ s ∉ L) → ans True o L c = ans False o L c
  root : ∀ p, Plays 1 q d h n p → √(mean ω fun o => wonOn (ans False o) p).toReal ≤
    √((fixed γ (aside ν ((X.run p).via wit.answer)) True).toReal + e) + x
def lifts : (c : G ⊕ Z) → D.Asking (Two RG V c) | .inl g => call (Ask.other g) | .inr z => call (Ask.hash z)
namespace Named
variable (N : D.Named) (g₀ : Table (Two RG V)) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) (t : D.Point ⊕ D.Entry m → Y)
abbrev stOf (e : D.Entry m) : D.R.St := D.st (D.F.st g₀ (pk e.1) (k e.1) e.2)
/-- The cell that answers a call of H′, where all values are set if w holds, and else the opened ones. -/
def cell (w : Prop) (L : List (D.Guess m)) : D.Point → D.Point ⊕ D.Entry m :=
  Qrom.Normal.spot (Qrom.Normal.owner (S := N.crowd m) Qrom.Normal.named pk) fun e => if w ∨ ∃ a ∈ L, a.1 = e then some (valueAny g₀ pk k e) else none
def next (L : List (D.Guess m)) : N.Call Y m → List (D.Guess m) | .inr (.act (.prove i x _)) => ((i, x), valueAny g₀ pk k (i, x)) :: L | _ => L
/-- The game on outputs, from any source of oracles and proofs. -/
def outer {Q : Type} {A : Q → Type} (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (prove : D.Entry m → Prog Q A (Option (D.F.Val × N.P) × Unit)) (w : Prop)
    (L : List (D.Guess m)) : (c : N.Call Y m) → Prog Q A (N.Said Y m c)
  | .inl (.inl c) => up c
  | .inl (.inr z) => pure (t (N.cell g₀ pk k w L z))
  | .inr (.output e) => pure (some (t (.inr e)))
  | .inr (.act (.prove i x _)) => prove (i, x)
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek p) => p.elim
def around {Q : Type} {A : Q → Type} (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (prove : D.Entry m → Prog Q A (Option (D.F.Val × N.P) × Unit))
    (w : Prop) (p : Prog _ (N.Said Y m) α) : Prog Q A α :=
  Prod.fst <$> p.serve (fun c L => (·, N.next g₀ pk k L c) <$> N.outer g₀ pk k t up prove w L c) []
theorem opened_any {l : List ((N.crowd m).Act × Bool)} (h : ∀ i, (.corrupt i, true) ∉ l) (e : D.Entry m) :
    System.Opened (S := N.crowd m) l e ↔ (.prove e.1 e.2 (), true) ∈ l := by
  constructor
  · rintro ⟨l', s, ⟨l'', c, -⟩ | ⟨x', a, u, rfl | f⟩⟩
    exacts [(h _ ((c.trans s).subset (.head _))).elim, s.subset u, f.elim]
  · exact fun u => ⟨l, List.suffix_refl _, .inr ⟨e.2, (), u, .inl rfl⟩⟩
def valued : Qrom.Normal.Valued (N.crowd m) := Qrom.Normal.scheme.valued N.scheme (N.users m) fun _ _ _ => Hop.noDraw_map _
  (Hop.noDraw_via (Hop.noDraw_map _ (D.F.plain.2.1 ..)) fun _ => Hop.noDraw_call _)
variable {g₀} {g : Table (Two RG V)} (κ : Fin m → D.C)
abbrev held (i : Fin m) := (pk i, D.join (k i) (κ i))
abbrev proved (e : D.Entry m) := D.F.owners N.Γ D.gen D.key N.prove (held pk k κ) (.inr (.act (.prove e.1 e.2 ())))
theorem play_eq (ok : D.Ok) (hv : valueAny g pk k = valueAny g₀ pk k) (w) (p : Prog _ (N.Said Y m) Prop) :
    fixed t (Prod.fst <$> Qrom.Normal.play N.valued id Qrom.Normal.named g w (fun _ => p) (pk, fun i => ((held pk k κ i).2, (held pk k κ i).2))) =
      fixed g (N.around g₀ pk k t call (N.proved pk k κ) w p) := by
  let s i := ((held pk k κ i).2, (held pk k κ i).2)
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine Qrom.Normal.run_eq (fun (u : Qrom.Normal.St (N.crowd m)) L => u.1 = s ∧ (∀ i, (.corrupt i, true) ∉ u.2.1) ∧
    ∀ e : D.Entry m, (.prove e.1 e.2 (), true) ∈ u.2.1 ↔ ∃ a ∈ L, a.1 = e) ?_ (fun _ _ _ _ => rfl) _ ⟨rfl, by simp, by simp⟩
  rintro c ⟨_, l, b⟩ L ⟨rfl, i₁, i₂⟩ φ φ' H
  have wo (e) : Qrom.Normal.worth N.valued g pk e s = some (valueAny g₀ pk k e) := by
    rw [← hv, valueAny, ← ok.key (k e.1) (κ e.1)]; exact Hop.eval_map ..
  rcases c with (c | z) | e | (⟨i, x, _⟩ | i) | p
  · exact (PMF.pure_bind ..).trans ((H _ (s, l, b) _ ⟨rfl, i₁, i₂⟩).trans (PMF.pure_bind ..).symm)
  · have : Qrom.Normal.point N.valued id Qrom.Normal.named g pk w (s, l, b) z = N.cell g₀ pk k w L z := by
      simp only [Qrom.Normal.point, cell, id, N.opened_any i₁, i₂, wo]
    exact (PMF.pure_bind ..).trans ((congrArg (fun y => φ (t y, _)) this).trans ((H _ (s, l, b ∨ _) _ ⟨rfl, i₁, i₂⟩).trans (PMF.pure_bind ..).symm))
  · have : Qrom.Normal.given (S := N.crowd m) g pk e s = some (valueAny g₀ pk k e) := wo e
    simp only [Qrom.Normal.canon, id, this, Option.isSome_some, if_true]
    exact (PMF.pure_bind ..).trans ((H _ (s, l, b) _ ⟨rfl, i₁, i₂⟩).trans (PMF.pure_bind ..).symm)
  · have : (N.crowd m).act pk (.prove i x ()) s = (·, s) <$> N.proved pk k κ (i, x) := by
      simp only [Frame.owners, Frame.owner, Functor.map_map, _root_.map_bind, map_pure, bind_pure_comp]
      rw [show update s i _ = s from update_eq_self i _]
    rw [Qrom.Normal.canon, this]
    simp only [outer, fixed_map, fixed_sample, PMF.bind_map]
    refine congrArg _ (funext fun r => H _ (s, _, b) _ ⟨rfl, fun j u => ?_, fun e => ?_⟩)
    · rcases List.mem_cons.1 u with u | u; exacts [(nomatch congrArg Prod.fst u), i₁ j u]
    · simp only [next, List.mem_cons, exists_eq_or_imp, ← i₂]
      refine or_congr_left ⟨fun a => ?_, fun a => ?_⟩
      · have := UserAct.prove.inj (congrArg (·.1) a); exact Prod.ext this.1.symm this.2.1.symm
      · subst a; exact Prod.ext rfl (Bool.or_true _).symm
  · refine ((congrArg (PMF.bind · φ) ((fixed_map ..).trans ((congrArg _ (fixed_sample ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_bind ..)).trans
      ((H _ (s, (.corrupt i, false) :: l, b) _ ⟨rfl, fun j u => ?_, fun e => .trans ?_ (i₂ e)⟩).trans (PMF.pure_bind ..).symm)
    · rcases List.mem_cons.1 u with u | u; exacts [(nomatch congrArg Prod.snd u), i₁ j u]
    · exact List.mem_cons.trans (or_iff_right fun u => nomatch congrArg Prod.snd u)
  · exact p.elim
variable [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (g₀)
/-- The oracles behind the swap, and requests for proofs of true statements. -/
abbrev swapped (c : G ⊕ Z) : D.Asking (Two RG V c) := (N.worldAny pk (datas g₀ pk) c).via lifts
abbrev asked (e : D.Entry m) : D.Asking (Option (D.F.Val × N.P) × Unit) :=
  (fun π => (π.map fun π => (valueAny g₀ pk k e, N.rc π), ())) <$> call (R := D.Tell) (.prove (stOf g₀ pk k e) ())
variable {g₀ pk k} {ν : (z : Z) → PMF (V z)} {c : ℕ} {γ : Table RG} {t₀ : Table V}
theorem lifts_via {Q : Type} {A : Q → Type} {f : (c : Ask G Z D.R.St Unit) → Prog Q A (D.Tell c)} {u : (c : G ⊕ Z) → Prog Q A (Two RG V c)}
    (h₁ : ∀ g, f (.other g) = u (.inl g)) (h₂ : ∀ z, f (.hash z) = u (.inr z)) (p : World RG V α) : (p.via lifts).via f = p.via u := by
  rw [via_via]; congr 1; funext c; cases c; exacts [(via_call ..).trans (h₁ _), (via_call ..).trans (h₂ _)]
omit [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] in
theorem st_apart (ok : D.Ok) (t t' : Table V) (p y x) : D.F.st (Math.join γ t) p y x = D.F.st (Math.join γ t') p y x := by
  have a := datas_apart ok γ t t' fun _ : Fin 1 => p
  have b := value_apart γ t t' (fun _ : Fin 1 => p) fun _ => y
  rw [Frame.st, Frame.st, show D.F.data _ p = _ from congrFun a 0, show D.F.v _ p y x = _ from congrFun b (0, x)]; rfl
/-- The witnesses of the owners' own statements. -/
def truths (γ : Table RG) (t₀ : Table V) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) : Wits D.R RG := fun s =>
  if ∃ e, stOf (Math.join γ t₀) pk k e = s then witsAny γ pk k s else pure none
omit [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] in
theorem truths_valid : (truths γ t₀ pk k).Valid := fun s => by
  unfold truths; split; exacts [validAny γ pk k s, ⟨trivial, nofun⟩]
omit [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] in
theorem truths_st (ok : D.Ok) (t i x) : truths γ t₀ pk k (D.st (D.F.st (Math.join γ t) (pk i) (k i) x)) =
    witsAny γ pk k (D.st (D.F.st (Math.join γ t) (pk i) (k i) x)) := if_pos ⟨(i, x), congrArg _ (st_apart ok ..)⟩
/-- The game, as a player against the provers. -/
theorem game_asks (ok : D.Ok) (u : N.Ok ν c) (sound : ∀ t, Sound (Math.join γ t) pk k) (κ : Option (Fin m) → D.C) (w) (p : Prog _ (N.Said Y m) Prop) :
    let g₀ := Math.join γ t₀
    fixed γ (aside ν (N.around g₀ pk k t call (N.proved pk k fun i => κ (some i)) w p)) = fixed γ (aside ν ((N.around g₀ pk k t (N.swapped g₀ pk)
      (N.asked g₀ pk k) w p).via (proving (truths γ t₀ pk k) fun x => D.prover (κ (whose pk x.1)) x))) := by
  intro g₀
  have e := ((looseWorlds G RG (.fixed γ) (tabled_fixed γ)).1 Z _ V N.J ν u.law).2 _ _ (pure ()) (fun _ => swap pk (datas g₀ pk))
    (fun _ => N.around g₀ pk k t call (N.proved pk k fun i => κ (some i)) w p) trivial (fun _ => noDraw_swap _ _) fun _ g => by
      rw [val_swap]; exact flip_flip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [pure_bind, pure_bind, Nizk.rom_law, Nizk.rom_law, Env.law_fixed, Env.law_fixed] at e
  refine e.trans (aside_eq γ ν fun t₁ => ?_)
  simp only [around, via_map, via_serve]
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine Qrom.Normal.run_eq Eq (fun c L _ e φ φ' H => e ▸ ?_) (fun _ _ _ _ => rfl) _ rfl
  rw [fixed_map, fixed_map, show φ = φ' from funext fun r => H r.1 r.2 r.2 rfl]
  refine congrArg (fun y => PMF.bind (PMF.map _ y) _) ?_
  rcases c with (c | z) | e | (⟨i, x, _⟩ | i) | p
  · simp only [outer, via_call]; rw [lifts_via (u := call) (fun _ => rfl) fun _ => rfl, via_self]
  iterate 2 rfl
  · have a := N.owners_world ok u (Math.join γ t₁) pk k (fun i => κ (some i)) (.inr (.act (.prove i x ())))
    have e (t w) : fixed (Math.join γ t₁) (own (D.prove (D.join (k i) (κ (some i))) t w)) = fixed (Math.join γ t₁) (own (D.prover (κ (some i)) (D.st t, D.say) w)) :=
      ((ok.prove _ _ t w).via _).fixed_eq _
    simp only [outer, asked, g₀, datas_apart ok γ t₀ t₁, value_apart γ t₀ t₁, stOf, st_apart ok t₀ t₁]
    refine a.trans ?_
    simp only [relays, renamerAny, Functor.map_map, via_map, right, via_call, Frame.owners, Frame.owner, fixed_map, fixed_seq, ok.key, Frame.fixed_value,
      PMF.pure_bind, fixed_stmt, Frame.fixed_wt, e, proving, stOf, st_apart ok t₀ t₁, truths_st ok, witsAny_st (γ := γ) rfl ok (sound t₁), PMF.map_comp]
    simp only [left, via_pure, fixed_pure, PMF.pure_bind, Option.elim_some, whose_st ok (sound t₁)]
    exact congrArg (PMF.map · _) (funext fun π => by cases π <;> rfl)
  · rfl
  · exact p.elim
end Named
end Vrf.Symmetric.Told
