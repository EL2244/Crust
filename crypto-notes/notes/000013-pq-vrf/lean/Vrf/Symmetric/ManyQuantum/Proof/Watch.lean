import Vrf.Symmetric.ManyQuantum.Proof.Late
/-! # The watched run, beside proofs whose salts are shown late -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Told.Named
open Classical Function Vrf.Math
open Vrf.Core hiding Played
open Vole (Bits Probe Wits Proof proving Plays notedAfter)
open Qrom (Counted Reads Table)
open Common hiding right
open Quantum (Code Tabled Attacker)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
variable {G Z Y α : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} {m : ℕ} (N : D.Named) (salted : Z → Option D.R.St)
  [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (g₀ : Table (Two RG V)) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) (t : D.Point ⊕ D.Entry m → Y)

abbrev Foe (Y : Type) (m : ℕ) := Attacker (Fin m → D.F.PK) (N.Call Y m) (N.Said Y m) Prop
def spied (A : N.Foe Y m) : Prog _ (N.Inner m) (List (D.Guess m)) :=
  (watching (N.front pk t) (N.guess salted pk) (fun g => call (R := N.Inner m) (.inr (.inr g))) (A.tree pk) []).shadow
    (Quantum.Unrolled.beside Vole.Cipher.unflag 0 A.start)
def desk : (c : _) → List (D.Entry m) → D.Asking (N.Inner m c × List (D.Entry m))
  | .inl c, L => (·, L) <$> N.swapped g₀ pk c
  | .inr (.inl e), L => (fun π => ((valueAny g₀ pk k e, π.map N.rc), e :: L)) <$> call (R := D.Tell) (.prove (stOf g₀ pk k e) ())
  | .inr (.inr g), L => pure (decide (valueAny g₀ pk k g.1 = g.2), L)
def Wins (n : ℕ) (l : List (D.Guess m)) (L : List (D.Entry m)) : Prop := ∃ g ∈ l.take n, g.1 ∉ L ∧ valueAny g₀ pk k g.1 = g.2
def finder (n : ℕ) (A : N.Foe Y m) : D.Asking Prop := (fun r => Wins g₀ pk k n r.1 r.2) <$> (N.spied salted pk t A).serve (N.desk g₀ pk k) []
abbrev stated (L : List (D.Guess m)) : List D.R.St := L.map fun a => stOf g₀ pk k a.1
def ansAt (a : List D.R.St → Table D.Tell) (w : Prop) (L : List (D.Guess m)) (c : N.Call Y m) : N.Said Y m c :=
  Vole.val (a (stated g₀ pk k L)) (N.outer g₀ pk k t (N.swapped g₀ pk) (N.asked g₀ pk k) w L c)
variable {ν : (z : Z) → PMF (V z)} {c : ℕ} (u : N.Ok ν c) (a : List D.R.St → Table D.Tell)
theorem law_lifts {p : World RG V α} (h : NoDraw p) (L) : lawWith (listed a) (p.via lifts) L = .pure (Vole.val (a L) (p.via lifts), L) := by
  induction p with
  | ret => rfl
  | draw => exact h.elim
  | ask x f ih => cases x <;> exact (PMF.pure_bind ..).trans (ih _ (h _))
include u
theorem law_swapped' (c L) : lawWith (listed a) (N.swapped g₀ pk c) L = .pure (Vole.val (a L) (N.swapped g₀ pk c), L) :=
  law_lifts a (Reads.of_plain (m := Qrom.all) (N.plain_worldAny u ..) fun _ _ => rfl).noDraw L
theorem wonOn_around (w) (p : Prog _ (N.Said Y m) Prop) : wonOn a (N.around g₀ pk k t (N.swapped g₀ pk) (N.asked g₀ pk k) w p) =
    mean (lawWith (fun c L => PMF.pure (N.ansAt g₀ pk k t a w L c, N.next g₀ pk k L c)) p []) fun r => ind r.1 := by
  rw [wonOn, around, lawWith_map, mean_map, lawWith_serve, mean_map]
  refine Vole.Cipher.mean_rel (fun (τ : _ × List D.R.St) L => τ = (L, stated g₀ pk k L)) ?_ p rfl fun _ _ _ _ => rfl
  rintro c _ L rfl φ φ' H
  rw [mean_map, lawWith_map, mean_map, mean_pure]
  rcases c with (c | z) | e | (⟨i, x, _⟩ | i) | p
  · rw [outer, N.law_swapped' g₀ pk u, mean_pure]; exact H _ _ _ rfl
  iterate 2 exact (mean_pure ..).trans (H _ _ _ rfl)
  · rw [outer, lawWith_map, lawWith_call, listed, PMF.pure_map, mean_pure]; exact H _ _ _ rfl
  · exact (mean_pure ..).trans (H _ _ _ rfl)
  · exact p.elim
omit u
abbrev Good (g : D.Guess m) : Prop := valueAny g₀ pk k g.1 = g.2
abbrev Hit := Right (N.guess (Y := Y) salted pk) (Good g₀ pk k)
variable {pk} (inj : Injective pk)
include inj
theorem owner_iff {j : D.F.PK × D.F.In} {e : D.Entry m} : Qrom.Normal.owner (S := N.crowd m) Qrom.Normal.named pk j = some e ↔ (pk e.1, e.2) = j :=
  ⟨Qrom.Normal.name_owner _, fun h => h ▸ Qrom.Normal.owner_name (S := N.crowd m) Qrom.Normal.named
    (fun _ _ e => Prod.ext (inj (congrArg (·.1) e)) (congrArg (·.2) e)) e⟩
theorem aims {L : List (D.Guess m)} {e : D.Entry m} (h : ∀ a ∈ L, a.1 ≠ e) (y : D.F.Val) :
    ((holder pk (pk e.1)).bind fun i => if ∀ a ∈ L, a.1 ≠ (i, e.2) then some ((i, e.2), y) else none) = some (e, y) := by
  rw [holder_self inj, Option.bind_some, if_pos h]
theorem cell_off (w L z) (h : ¬ N.Hit salted g₀ pk k (Y := Y) L (.inl (.inr z))) : N.cell g₀ pk k w L z = N.cell g₀ pk k False L z := by
  unfold cell Qrom.Normal.spot
  cases o : Qrom.Normal.owner (S := N.crowd m) Qrom.Normal.named pk z.1 with
  | none => rfl
  | some e =>
    by_cases b : ∃ a ∈ L, a.1 = e
    · simp only [Option.elim_some, b, or_true]
    have n : valueAny g₀ pk k e ≠ z.2 := fun v => h ⟨(e, z.2), by
      obtain ⟨j, y⟩ := z
      obtain rfl := (N.owner_iff inj).1 o
      exact aims inj (fun a ha v => b ⟨a, ha, v⟩) _, v⟩
    by_cases hw : w <;> simp [hw, b, n]
theorem cell_found {L : List (D.Guess m)} (fit : ∀ a ∈ L, Good g₀ pk k a) (z) :
    (L.find? fun e => decide (((pk e.1.1, e.1.2), e.2) = z)).elim (.inl z) (.inr ·.1) = N.cell g₀ pk k False L z := by
  unfold cell Qrom.Normal.spot
  rcases f : L.find? _ with _ | a
  · cases o : Qrom.Normal.owner (S := N.crowd m) Qrom.Normal.named pk z.1 with
    | none => rfl
    | some e =>
      refine (if_neg fun v => ?_).symm
      dsimp only at v
      split at v
      · next b =>
        obtain ⟨a, ha, rfl⟩ := b.resolve_left id
        exact List.find?_eq_none.1 f a ha (decide_eq_true (Prod.ext ((N.owner_iff inj).1 o) ((fit a ha).symm.trans (Option.some.inj v))))
      · cases v
  · have ha := List.mem_of_find?_eq_some f
    obtain rfl : _ = z := by simpa using List.find?_some f
    rw [(N.owner_iff inj).2 rfl, Option.elim_some, Option.elim_some]
    exact (if_pos ((if_pos (.inr ⟨a, ha, rfl⟩)).trans (congrArg _ (fit a ha)))).symm
omit inj
/-- The salt of a statement sits at a point that holds it. -/
def Salts : Prop := ∀ z a a' s, N.J.get z = some a → salted (N.J.put z a') = some s → s = D.st a' ∧ salted z = some (D.st a)
variable {γ : Table RG} {t₀ : Table V} {X : D.Mimic} {prover q d h n x e}
  (W : Late X ν salted γ (truths γ t₀ pk k) prover q d h n x e)
theorem val_swapped (T : Table D.Tell) (hT : ∀ g, T (.other g) = γ g) (z) : Vole.val T (N.swapped g₀ pk (.inr z)) =
    (N.J.get z).elim (T (.hash z)) fun a => let s := Vole.val γ (swap pk (datas g₀ pk) a); N.J.back z s (T (.hash (N.J.put z s))) := by
  simp only [swapped, worldAny, Subjects.world, Subjects.relay]
  cases N.J.get z with
  | none => rfl
  | some a =>
    have e : Vole.val T ((swap pk (datas g₀ pk) a).via fun x => call (Ask.other x)) = Vole.val γ (swap pk (datas g₀ pk) a) :=
      (Vole.val_via ..).trans (congrArg (Vole.val · _) (funext hT))
    simp only [Option.elim_some, via_bind, Vole.val_bind, left, via_via, via_call, via_map, Vole.val_map, lifts, Vole.val_call]
    exact congrArg (fun s => N.J.back z s (T (.hash (N.J.put z s)))) e
include inj in
theorem ans_off (ok : D.Ok) (sa : N.Salts salted) (o w L c) (h : ¬ N.Hit salted (Math.join γ t₀) pk k L c) :
    N.ansAt (Math.join γ t₀) pk k t (W.ans True o) w L c = N.ansAt (Math.join γ t₀) pk k t (W.ans False o) False L c := by
  have same (z' : Z) (hz : ∀ e, salted z' = some (stOf (Math.join γ t₀) pk k e) → (∀ a ∈ L, a.1 ≠ e) → False) :
      W.ans True o (stated (Math.join γ t₀) pk k L) (.hash z') = W.ans False o (stated (Math.join γ t₀) pk k L) (.hash z') :=
    W.same _ _ _ fun ⟨_, s, a, b, c, d⟩ => by
      cases a
      unfold truths at c
      split at c
      · next y => obtain ⟨e, rfl⟩ := y; exact hz e b fun a ha v => d (List.mem_map.2 ⟨a, ha, by rw [v]⟩)
      · cases c
  rcases c with ((g | z) | z) | e | (⟨i, x, _⟩ | i) | p
  · exact (W.side ..).trans (W.side ..).symm
  · simp only [ansAt, outer, N.val_swapped _ _ (W.side _ _ _)]
    cases j : N.J.get z with
    | none => exact same z fun e b f => h ⟨(e, valueAny (Math.join γ t₀) pk k e), by simp only [guess, b, Option.bind_some, ok.back]; exact aims inj f _, rfl⟩
    | some a =>
      refine congrArg _ (same _ fun e b f => h ⟨(e, valueAny (Math.join γ t₀) pk k e), ?_, rfl⟩)
      obtain ⟨b₁, b₂⟩ := sa _ _ _ _ j b
      have := (ok.back _).symm.trans ((congrArg D.back b₁).trans (ok.back _))
      have nm : (a.pk, a.x, a.y) = (pk e.1, e.2, valueAny (Math.join γ t₀) pk k e) := by
        refine .trans ?_ (congrArg (fun s : D.F.St => (s.pk, s.x, s.y)) this.symm)
        rw [congrFun (val_swap ..) a, flip]; split_ifs <;> rfl
      simp only [Prod.mk.injEq] at nm
      simp only [guess, b₂, Option.bind_some, ok.back, nm.1, nm.2.1, nm.2.2]
      exact aims inj f _
  · exact congrArg t (N.cell_off salted _ k inj w L z h)
  · rfl
  · exact congrArg (fun π : Option _ => (π.map _, ())) (W.same _ _ _ fun ⟨_, _, a, _⟩ => nomatch a)
  · rfl
  · exact p.elim
abbrev below (c) (τ : List (D.Entry m) × List D.R.St) := (lawWith (listed a) (N.desk g₀ pk k c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2)
include inj u in
theorem acts : Acts Sum.isLeft (N.front pk t) (fun g => call (R := N.Inner m) (.inr (.inr g))) (N.below (pk := pk) g₀ k a)
    (fun L => (L.map (·.1), stated g₀ pk k L)) (∀ a ∈ ·, Good g₀ pk k a) (N.ansAt g₀ pk k t a False) (N.next g₀ pk k) (Good g₀ pk k) where
  keeps c L i := by unfold next; split; exacts [List.forall_mem_cons.2 ⟨rfl, i⟩, i]
  still c L h := by rcases c with c | c; exacts [rfl, nomatch h]
  check g L := (lawWith_call ..).trans (PMF.pure_map ..)
  host c L i := by
    rcases c with (c | z) | e | (⟨j, x, _⟩ | j) | p
    · rw [front, lawWith_map, lawWith_call, below, desk, lawWith_map, N.law_swapped' g₀ pk u]; simp only [PMF.pure_map]; rfl
    · rw [front, N.cell_found g₀ k inj i]; rfl
    · rfl
    · rw [front, lawWith_map, lawWith_call, below, desk, lawWith_map, lawWith_call, listed]
      simp only [PMF.pure_map, Option.map_map]; rfl
    · rfl
    · exact p.elim
include inj u in
theorem pure_le (ok : D.Ok) (sa : N.Salts salted) {A : N.Foe Y m} {q' d' h'} (hA : A.Caps Sum.isLeft 1 q' d' h') (o w w') :
    let g₀ := Math.join γ t₀; let f w := wonOn (W.ans True o) (N.around g₀ pk k t (N.swapped g₀ pk) (N.asked g₀ pk k) w (A.shadow pk))
    (f w).toReal - (f w').toReal ≤ √((4 * d' + 1) * (wonOn (W.ans False o) (N.finder salted g₀ pk k t (q' + 1) A)).toReal) := by
  intro g₀ f
  have ac := N.acts g₀ k t u (W.ans False o) inj
  have a := three_hosts A pk hA [] _ _ _ ac.still _ (N.ans_off salted k t inj W ok sa o w) (N.ans_off salted k t inj W ok sa o w')
  have b := ac.finds (guess := N.guess salted pk) (n := q' + 1) (win := fun l τ => Wins g₀ pk k (q' + 1) l τ.1) (by omega)
    (fun L c g l _ hg ok len m => ⟨g, by rwa [List.take_of_length_le len], ?_, ok⟩) _ (hA.2 pk) (by omega) [] A.start (by simp)
  · simp only [f, N.wonOn_around g₀ pk k t u]
    refine (le_of_abs_le a).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (mean_ind_ne_top _ _) (b.trans_eq ?_)) (by positivity)))
    rw [finder, wonOn, lawWith_map, mean_map, lawWith_serve, mean_map]; rfl
  · have aim (z : D.Point) (h : g ∈ (holder pk z.1.1).bind fun i => if ∀ e ∈ L, e.1 ≠ (i, z.1.2) then some ((i, z.1.2), z.2) else none) :
        g.1 ∉ L.map (·.1) := by
      obtain ⟨i, -, h⟩ := Option.mem_bind_iff.1 h
      split at h <;> cases h
      next y => exact fun u => let ⟨a, ha, v⟩ := List.mem_map.1 u; y a ha v
    rcases c with ((_ | z) | z) | c
    exacts [(nomatch hg), let ⟨_, _, h⟩ := Option.mem_bind_iff.1 hg; aim _ h, aim z hg, nomatch hg]
end Vrf.Symmetric.Told.Named
