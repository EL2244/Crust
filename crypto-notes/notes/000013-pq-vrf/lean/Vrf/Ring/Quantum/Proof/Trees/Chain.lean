import Vrf.Ring.Quantum.Statement.Extract
import Vrf.Ring.Quantum.Proof.Tables
/-! # Extraction: an accepted proof with no extracted witness opens an ambiguous leaf or has a lucky challenge -/
noncomputable section
namespace Vrf.Ring.Opened
open Classical Common Vrf.Qrom Vrf.Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Nizk Vrf.Ring.Owned
open Quantum (Tabled)
open scoped ENNReal
section Any
variable {Z G K Y α β : Type} {V : Z → Type} {RG : G → Type}
theorem left_bind (p : Prog Z V α) (f : α → Prog Z V β) : Core.left (R' := RG) (p >>= f) = Core.left p >>= fun a => Core.left (f a) := via_bind ..
/-- `Chained` (Vole/Quantum/Proof/Chained.lean), for a last test that may read the marked points. -/
theorem chained_read [∀ z, Fintype (V z)] {ν} {E : Env G RG} {J : ℕ} {D : Fin J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (C : Select.Chain V K D) [∀ k, Fintype (C.Cell k)] {o m} {win cand : Table V → Y → Prop} (script : Table V → Y → (Fin J → Z) × K)
    {B : Prog (G ⊕ Z) (Two RG V) α} {P : α → Prop} {look : α → Prog Z V Y} {fin : α → Prog Z V Prop} {q d h n r₀ : ℕ} {ε ε₀ M : ℝ}
    (h0 : 0 ≤ ε) (h0' : 0 ≤ ε₀) (hM : 0 < M) (card : ∀ i, M ≤ card (D i)) (t : Tabled E Qrom.all) (ok : C.Ok ν o ε) (ap : C.Apart)
    (pt : Planted ν m win ε₀ (r₀ * ε₀)) (apart : ∀ z, m z → ¬ o (C.cell z))
    (near : ∀ g g' y, (∀ z, m z → g' z = g z) → script g' y = script g y ∧ (win g' y ↔ win g y) ∧ (cand g' y ↔ cand g y))
    (c : Counted Qrom.all Sum.isRight 1 q d h B) (sh : Leaves P B) (pl : ∀ x, NoDraw (look x)) (pf : ∀ x, NoDraw (fin x))
    (calls : ∀ x, P x → Law.Calls Qrom.all (look x) n)
    (a : ∀ g x, P x → val g (fin x) → win g (val g (look x)) ∨ cand g (val g (look x)))
    (b : ∀ g x, let y := val g (look x); cand g y → C.Hit g (script g y).1 (script g y).2) :
    (Core.beside E (.random ν)).Pr (B >>= fun x => own (fin x)) ≤
      Core.work q d (h + n + r₀) * ε₀ + chainBound (Core.work q d (h + n + 1)) ε M J := by
  let g₀ : Table V := fun z => (ν z).support_nonempty.some
  let l := pt.1.toFinset.toList
  have hl (z) : z ∈ l ↔ m z := by simp [l]
  let p₁ := B.via swap >>= fun x => Core.left (R' := RG) (look x)
  let p' := p₁ >>= fun y => Core.left (R' := RG) ((y, ·) <$> readAll l g₀)
  let chk (t : Y × Table V → Prop) (x : α) : Prog Z V Prop := t <$> (look x >>= fun y => (y, ·) <$> readAll l g₀)
  have same (g) (y : Y) := near g (val g (readAll l g₀)) y fun z hz => readAll_val g g₀ ((hl z).2 hz)
  have e (t) : (Core.beside E (.random ν)).Pr (B >>= fun x => own (chk t x)) = (Select.passes ν E p' t).toReal := by
    rw [Env.Pr, law_swap, via_bind, Select.passes]
    simp only [own_swap, chk, p', p₁, left_map, left_bind, _root_.map_bind, LawfulMonad.bind_assoc]
  have pl₁ : Select.Player Qrom.all Qrom.all q d (h + n) p₁ := by
    have c' := counted_via c (f := swap) (a' := Sum.elim Qrom.all Qrom.all) (o' := Sum.elim Qrom.all fun _ => false) (k := 1)
      (fun | .inl _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) fun | .inl _, u | .inr _, u => ⟨u, le_rfl, fun _ => trivial⟩
    rw [one_mul, one_mul] at c'
    obtain ⟨x₀, -⟩ := ((Core.beside E (.random ν)).law B).support_nonempty
    have : Inhabited Y := ⟨val g₀ (look x₀)⟩
    exact counted_leaves c' (Normal.leaves_via sh _) fun x hx => calls_left (calls x hx)
  have w0 := mul_nonneg (work_nonneg q d (h + n + r₀)) h0'
  have b0 : 0 ≤ chainBound (Core.work q d (h + n + 1)) ε M J := by
    have := work_nonneg q d (h + n + 1); unfold Select.chainBound; positivity
  have pc (t x) : NoDraw (chk t x) := noDraw_map _ (noDraw_bind (pl x) fun _ => noDraw_map _ (readAll_plain l g₀))
  refine (Normal.pr_le_of (Normal.tabled_beside t ν) (p' := B >>= fun x => own (chk (fun r => win r.2 r.1) x))
    (p'' := B >>= fun x => own (chk (fun r => cand r.2 r.1) x)) fun g => ?_).trans (add_le_add ?_ ?_)
  · simp only [Math.fixed_seq, ← mean_ind_true, mean_bind, ← mean_add, fixed_eq_val g (plain_own (pc ..)), fixed_eq_val g (plain_own (pf _)),
      mean_pure, val_own]
    refine mean_mono _ fun x hx => le_trans (ind_mono fun k => ?_) (ind_or_le _ _)
    simp only [chk, val_map, val_bind, (same _ _).2]
    exact a _ x (Math.fixed_leaves _ sh x hx) k
  · rw [e]
    refine ENNReal.toReal_le_of_le_ofReal w0 ((serve_after (fun _ => readAll_plain l g₀) (win := win) (ε' := r₀ * ε₀) h0' (by positivity) t pl₁
      (fun g y u => (same g y).2.1.1 u) l fun l' => ?_).trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨P₀, s₀⟩ := pt.on l'
      exact ⟨P₀, m, fun _ _ => rfl, s₀⟩
    · exact (root_le_work h0' le_rfl ..).trans_eq (by push_cast; rfl)
  · rw [e]
    have pl'' : Select.Player Qrom.all (o ∘ C.cell) q d (h + n) p' := Counted.bind (n := 0) (player_mark (fun _ _ => rfl) pl₁)
      fun y => calls_left (lawCalls_map _ (readAll_calls (fun z hz => apart z ((hl z).1 hz)) g₀))
    have imp : Implies ν E p' (fun y => cand y.2 y.1) fun g y => False ∨ C.Hit g (script y.2 y.1).1 (script y.2 y.1).2 := fun g hg y hy u => by
      rw [law_then E g _ fun y => noDraw_map _ (readAll_plain l g₀), law_then E g _ pl] at hy
      obtain ⟨_, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      simp only [val_map] at u ⊢
      rw [(same g _).1]
      exact .inr (b g x ((same g _).2.2.1 u))
    have key := Select.digests q d (h + n) Z G K _ V RG J D C ν E Qrom.all o p' _ _ ∅ (fun _ => False) ε M 0 h0 hM le_rfl (by simp) card ok
      (fun _ => ap) t pl'' imp
    refine ENNReal.toReal_le_of_le_ofReal b0 ?_
    simpa using key
theorem calls_each {o : Z → Bool} {f : α → Prog Z V β} {a} (h : ∀ x, Law.Calls o (f x) a) (l : List α) :
    Law.Calls o (forEach l f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact lawCalls_mono (lawCalls_bind (h x) fun _ => lawCalls_map _ ih) (by simp [Nat.succ_mul, Nat.add_comm])
theorem seen_each {g u : Table V} {f : α → Prog Z V β} {l : List α} (h : Vole.Seen g u (forEach l f)) : ∀ x ∈ l, Vole.Seen g u (f x) := by
  induction l with
  | nil => nofun
  | cons x l ih =>
    obtain ⟨a, b⟩ := seen_bind.1 h
    exact List.forall_mem_cons.2 ⟨a, ih (seen_bind.1 b).1⟩
end Any

section Reads
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St Wt Ky : Type} {V : Z → Type} (O : Ops R Z V) {ε : ℝ} {D : R.Doom ε} {U : Outer R St Wt Ky}
/-- The tables, with the answers to inverse calls. -/
def inverted (g : Table V) : Table (Two V fun _ : Inverse O => S.Seed) := fun | .inl z => g z | .inr c => val g (invertCom O c)
theorem val_invert (g : Table V) (σ) (F : S.First) (i j) : val g (invertCom O (σ, ⟨i, j⟩, F.1 i j)) = chosen O g σ F i j := by
  simp only [invertCom, val_map, val_all]; rfl
/-- With no lucky challenge the extractor reads a witness. -/
theorem extracts (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean) (r : U.Reads D) {g : Table V} {s π}
    (fits : U.fits s π.later.m1) (acc : val g (O.verify (U.st s) π) = true) : let x := (U.st s, π); let σ := O.saltOf g x; let y := O.firstOf g x
    let P := Set.range fun c => (c, tagsOf O g σ y.1 c (chosen O g σ y.1))
    (π.later.c, y.2) ∈ P → ¬ O.C.Lucky g (U.st s) σ y.1 y.2 π.later P D → ∃ w ∈ val (inverted O g) (extractBy O U s π), U.rel s w := by
  intro x σ y P hP no
  obtain ⟨a, b, -⟩ := O.accepted g x acc
  obtain ⟨⟨u, v, line, eu⟩, ⟨p, ⟨⟨c, rfl⟩, hp⟩, p', ⟨⟨c', rfl⟩, hp'⟩, ne⟩, hq, hh, nf⟩ :=
    (unlucky S R _ _ _ _ O.C g _ σ y.1 y.2 π.later ε D P inj gr hP ((O.C.val_accepts ..).1 b).1).1 no
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
  have str := slopeIsString S (chosen O g σ y.1) (fun i j => val g (O.leaf σ i j (chosen O g σ y.1 i j))) y.1.2.1 c c' _ _ u v inj
    (by rintro _ (rfl | rfl); exacts [line _ ⟨⟨c, rfl⟩, hp⟩, line _ ⟨⟨c', rfl⟩, hp'⟩]) (eu ▸ bo _ _ _ _ hq hh) k hk
  obtain ⟨w, hw, rel⟩ := r s _ _ _ π.later.msgs _ _ fits (str ▸ eu ▸ nf)
  have e1 : val g (O.salt (U.st s) π.sent) = σ := rfl
  have e2 : val g (O.recover σ π) = some y := a
  simp only [extractBy, val_bind, val_up, inverted, e1, e2, Option.elim, val_allD, val_call, val_invert, val_pure]
  have (l : List Wt) (m : w ∈ l) : ∃ w ∈ l.find? fun w => decide (U.rel s w), U.rel s w := by
    obtain ⟨w', e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun w => decide (U.rel s w))).2 ⟨w, m, decide_eq_true rel⟩)
    exact ⟨w', e, by simpa using List.find?_some e⟩
  exact this _ (List.mem_filterMap.2 ⟨⟨k.1.1, k.2⟩, Finset.mem_toList.2 (Finset.mem_univ _), hw⟩)
end Reads
end Vrf.Ring.Opened
