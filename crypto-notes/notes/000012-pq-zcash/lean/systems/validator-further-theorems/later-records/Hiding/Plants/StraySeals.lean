import Hiding.Plants.WitnessPrinter
/-! Stray and Seals bite; holes. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H press parse frame two sheaf tn mean
variable {W : Warden} {B : Prover W.Files}
abbrev Om (X : Scene W) := (Coin × (Fin X.R → Lot × Luck)) × Tape X.T × (Fin X.N → Tape X.T)
/-- A mint, then a form that shows the name of the planted word. -/
def sS : List Str := [b0 (zero 64), fb (fm 1 (le 32 1) [(out (le 32 1) 0 9).cm c0, (out (le 32 1) 1 0).cm c0] [name (H (frame 26 0 [])), dum 1])]
def FS : Prop := ∃ ch ∈ parse c0 sS, Small c0 ch ∧ (∃ z ∈ ch.txs, name (H (frame 26 0 [])) ∈ z.1.nf) ∧
  Clean (npubs c0 ch ⟨[], [], [], [], []⟩ ++ [frame 26 0 [], two 12 0 (H (frame 26 0 [])) []])
theorem npub_mem {c ch N s} (h : Small c ch) (p : Claims.Pub c N ch s) : s ∈ npubs c ch N := by
  rw [npubs, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  cases p with
  | chain p => exact p.imp (pub_mem h) fun y => .inr (.inr (.inr y))
  | signed m i => exact .inr (.inl (List.mem_flatMap.mpr ⟨_, m, i⟩))
  | plan m i => exact .inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, m, i⟩)))
  | acct m p d i => exact .inr (.inr (.inr (.inl <| List.mem_flatMap.mpr ⟨_, m, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr p, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr d, i⟩⟩⟩)))
/-- FAIL, given FS: lax takes a form with no proof. -/
theorem stray (fl) (f : FS) (mu : Mute B.V) (v : ∀ r g, B.lax c0 fl r g sS ≠ none) : ¬ Hides B := fun h => by
  let X : Scene W := ⟨.plant [] (.out (c0, fl, fun _ => .out (sS, [], []))), 2, 0, 8⟩
  obtain ⟨-, -, -, -, a⟩ := h.2.2.2 X (Nat.succ_pos 7)
  obtain ⟨ch, p, sm, ⟨z, z1, z2⟩, cl⟩ := f
  let m : Mark := ⟨2, [], frame 26 0 [], two 12 0 (H (frame 26 0 [])) [], [], none⟩
  let P := fun r => Play.mk (V := B.V) r (nofun : Fin 0 → Str) (.ask [] none fun _ => .ask [] (some m) fun _ => .done ⟨c0, fl, sS, ⟨[], [], [], [], []⟩⟩)
  have l : ∀ ω : Tape 2, List.ofFn ω = [ω 0, ω 1] := fun ω => by simp [List.ofFn_succ]
  have d : ∀ r (ω : Tape 2), ((P r).t.go (.ofFn ω) fun _ => none) = .done ⟨c0, fl, sS, ⟨[], [], [], [], []⟩⟩ := fun r ω => by rw [l]; rfl
  have k : ∀ r (ω : Tape 2) n, (P r).Marks ω n ↔ n = m := fun r ω n => ⟨fun ⟨j, b, e⟩ => by
    rw [l] at e; interval_cases j; exacts [(by cases e), (Option.some.inj e).symm], fun e => ⟨1, one_lt_two, by rw [l, e]; rfl⟩⟩
  have kn : ∀ r (ω : Tape 2) s, (P r).Known ω s → s ∈ npubs c0 ch ⟨[], [], [], [], []⟩ ++ [frame 26 0 [], two 12 0 (H (frame 26 0 [])) []] := by
    rintro r ω s ⟨o, R, x, y⟩
    cases (d r ω).symm.trans x.1
    rcases y with ⟨_, i, y⟩ | ⟨n, i, y⟩ | y
    · exact List.mem_append_left _ (npub_mem sm (Option.mem_unique i p ▸ y))
    · cases (k r ω n).1 i; exact List.mem_append_right _ (by simpa using y)
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨z, i, -⟩ := y a i
      rw [mu _ _ _ _ _ R x.2] at i; cases i
  have np : ∀ S : Str → Prop, (∀ s, S s → ∃ r ω, (P r).Known (T := 2) ω s) → ¬ Pair nmf S := fun S w ⟨_, _, a, b, d, e⟩ =>
    let ⟨_, _, a⟩ := w _ a; let ⟨_, _, b⟩ := w _ b
    d (List.inj_on_of_nodup_map cl (List.mem_eraseDups.mpr (kn _ _ _ a)) (List.mem_eraseDups.mpr (kn _ _ _ b)) (congrArg val e))
  have s1 : X.pr B 4 Play.Stray = 1 := Pr_one (Ω := Om X) fun x => by
    obtain ⟨R, e⟩ := Option.ne_none_iff_exists'.mp (v x.1.1 ((P x.1.1).G ((P x.1.1).eff' x.2.1) 2))
    exact ⟨_, R, ⟨d _ _, e⟩, fun _ i => Option.mem_unique p i ▸ ⟨⟨nofun, nofun, nofun, nofun⟩, z, z1, fun n i => (k _ _ n).1 i ▸ nofun, m, (k ..).2 rfl, rfl, .inl (List.mem_append_left _ z2)⟩⟩
  have s2 : X.pr B 4 Play.Short = 0 := Pr_zero (Ω := Om X) fun x => np _ fun s y => ⟨_, _, y⟩
  have s3 : (X.mean B 4 fun P ω τ => if P.Wide' ω τ then 1 else 0) = 0 := Pr_zero (Ω := Om X) fun x ⟨s, t, a, b, n, q⟩ => np (fun s => (P x.1.1).Seen' _ x.2.2 s ∨ Spelled 0 ((P x.1.1).Row' _ x.2.2) s) (by
    rintro s (⟨_, -, y⟩ | y)
    · exact ⟨_, _, y⟩
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨_, _, o, _, _, _, _, _, _, u, _⟩ := y a i
      exact (no_good mu _ _ _ o u).elim) ⟨s, t, a, b, n, nmf_cut q⟩
  rw [s1, s2, s3] at a
  norm_num [X] at a
/-- FAIL, no premise on H: check passes all (a mute prover), owed passes, lax does not take the sealed block. -/
theorem mute {c fl bs x} (ck : ∀ y, B.check fl x y = .out true) (nr : ¬ x.g < x.R) (ow : ∀ r g, B.owed false c fl r g bs = some ([], [x]))
    (no : ∀ r g s, B.lax c fl r g (B.wrap bs s) = none) : ¬ Seals B := fun h => by
  let X : Scene W := ⟨.out (c, fl, fun _ => .out (bs, [], [(x, [], [])])), 2 ^ 54 + 1, 0, 0⟩
  have a := h X 0 false
  have s : B.shut c fl (bs, [], [(x, [], [])]) = flag 4 ((B.close c fl (bs, [], [(x, [], [])])).play (·.u.elim0) (.done ∘ B.wrap bs)) := by
    simp only [Prover.shut, allQ, List.flatMap_cons, List.flatMap_nil, if_neg nr, ck]; rfl
  refine absurd ((Pr_one (Ω := Om X) fun y => ?_).ge.trans a) (by norm_num [X])
  dsimp only
  generalize Play.eff' _ _ = ω
  have n : (List.ofFn ω).length = 2 ^ 54 + 1 := List.length_ofFn
  refine ⟨1, c, fl, (bs, [], [(x, [], [])]), ⟨by norm_num [X], ⟨4, [], [], [], [], none⟩, ?_, rfl⟩, ?_, ow _ _, fun ⟨o, R, e, _⟩ => ?_⟩
  iterate 2
    generalize List.ofFn ω = l at n
    obtain _ | ⟨a, l⟩ := l
    · cases n
    · first | (cases l <;> rfl) | (simp only [X, Play.next, Hg.play, Q.bind, List.take_succ_cons, List.take_zero, Q.go, s]; rfl)
  obtain ⟨s, rfl⟩ := Lv.out (E := fun o => ∃ s, o = Out.mk (V := B.V) c fl (B.wrap bs s) ⟨[], [], [], [], []⟩) (.ask fun _ => by
    simp only [X, Hg.play, Q.bind, s]
    generalize B.close _ _ _ = t
    refine .ask fun _ => ?_
    induction t with
    | out s => exact .done ⟨s, rfl⟩
    | ask _ _ ih => exact .ask ih
    | press q => exact q.u.elim0) e.1
  cases (no _ _ s).symm.trans e.2
/-- A limit of the statement: if ok refuses all files, no request is answered, so all modes are the same game, whatever the prover. -/
theorem ok_false (o : ∀ fl l, B.ok fl l = false) {α β} (n m σ) (e : α → ℕ → Q β) : ∀ (t : Hg W.Files α) j, t.play B n σ e j = t.play B m σ e j := fun t => by
  have f : ∀ c fl J, ¬ Formed B c fl J := by
    rintro c fl (_ | ⟨y, J⟩) ⟨_, i, -, h⟩
    · cases i
    · simpa [o] using h (y, 0) (.head _)
  have k : ∀ x : Option (Lot × Luck), (x.filter fun _ => false) = none := fun x => by cases x <;> rfl
  induction t <;> intro j <;> simp only [Hg.play, *, false_and, and_false, Bool.false_eq_true, decide_false, Option.elim]
/-- Why the simulator must be concrete, efficient code. A prover could print everything that the statement and ports determine, and a simulator
defined by choice (or by search) would still match it exactly. The statement does not model time, so the code of sim has to be read. -/
theorem search (c fl) (G : Grp → Prop) (u : ∀ y y', G y → G y' → y.x = y'.x → y.po = y'.po → B.core c fl y = B.core c fl y') :
    ∃ sim, ∀ {α} L y (e : _ → Q α), G y → release {B with sim := sim} 3 c fl L [y] e = release B 2 c fl L [y] e := by
  refine ⟨fun f x po co => if h : ∃ y, G y ∧ y.x = x ∧ y.po = po then B.core c fl h.choose else B.sim f x po co, fun L y e g => ?_⟩
  have x : ∃ z, G z ∧ z.x = y.x ∧ z.po = y.po := ⟨_, g, rfl, rfl⟩
  simp only [release, Nat.reduceLT, if_true, if_false, false_or, Nat.lt_irrefl, List.zipIdx_singleton, List.map_cons, List.map_nil, dif_pos x,
    u _ _ x.choose_spec.1 g x.choose_spec.2.1 x.choose_spec.2.2]
/-- FACT: in mode 3 a release reads neither witness nor net, and in mode 5 a press does not read aux. -/
theorem blind {α} (c c' fl L) (J : List Grp) (w s z) (e : _ → Q α) : release B 3 c fl L J e = release B 3 c' fl L (J.map ({· with w := w, s := s, z := z})) e := by
  simp only [release, Nat.reduceLT, if_false, Nat.lt_irrefl, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id]
theorem blindA {α} (D h L) (q : Req 1) (k a) (e : _ → Q α) : press D 5 h [] [] [1] L {q with k := k} e = press D 5 h [] [] [1] L {q with k := k, aux := a} e := by
  simp only [press, Nat.reduceEqDiff, if_false]
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.stray
#print axioms ByteValidator.PlantedCases.mute
#print axioms ByteValidator.PlantedCases.ok_false
#print axioms ByteValidator.PlantedCases.search
